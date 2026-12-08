import LeanProject.AlgebraicProof.DominoData
import LeanProject.QuarticProof.BodyTraceLinear
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

noncomputable section
open scoped BigOperators
namespace LeanProject.Algebraic
open LeanProject.Quartic

variable {n m N : ℕ} {P : Patch n m}

def prefixSum (f : Fin (N+1) → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin (N+1), if j.val ≤ i.val then f j else 0

def chainPrefix (C : DominoChain P N) (i : Fin N) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j : Fin (N+1), if j.val ≤ i.val then LinearMap.proj (C.order j) else 0

/-- Prefix-sum superposition of the normalized adjacent-cell moment transfers. -/
def chainRepair (C : DominoChain P N) : (Fin n → ℝ) →ₗ[ℝ] Field n :=
  ∑ i : Fin N, (chainPrefix C i).smulRight (C.transfer i).field

theorem chainPrefix_apply (C : DominoChain P N) (i : Fin N) (z : Fin n → ℝ) :
    chainPrefix C i z = prefixSum (fun j => z (C.order j)) i := by
  simp [chainPrefix, prefixSum]
  exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> rfl)

theorem chainRepair_apply (C : DominoChain P N) (z : Fin n → ℝ) :
    chainRepair C z = ∑ i : Fin N, chainPrefix C i z • (C.transfer i).field := by
  simp only [chainRepair, LinearMap.sum_apply, LinearMap.smulRight_apply]

theorem chainRepair_admissible (C : DominoChain P N) (z : Fin n → ℝ) :
    IsAdmissiblePolynomialField P 5 (chainRepair C z) :=
  (chainRepair_apply C z).symm ▸
    (admissiblePolynomialSubmodule P 5).sum_mem (fun i _ =>
      (admissiblePolynomialSubmodule P 5).smul_mem _ (C.transfer i).admissible)

theorem chainRepair_edges (C : DominoChain P N) (z : Fin n → ℝ) :
    HasZeroAllEdgeTraces P (chainRepair C z) :=
  (chainRepair_apply C z).symm ▸
    (allEdgeZeroSubmodule P).sum_mem (fun i _ =>
      (allEdgeZeroSubmodule P).smul_mem _ (C.transfer i).edges)

def preliminarySupportSubmodule (P : Patch n m) : Submodule ℝ (Field n) where
  carrier := SupportedOnPreliminaryPatch P
  zero_mem' := fun _ _ => rfl
  add_mem' hv hw K hK := (congrArg₂ (· + ·) (hv K hK) (hw K hK)).trans (add_zero 0)
  smul_mem' r _v hv K hK := (congrArg (r • ·) (hv K hK)).trans (smul_zero r)

theorem chainTransfer_supported (C : DominoChain P N) (i : Fin N) :
    SupportedOnPreliminaryPatch P (C.transfer i).field :=
  fun K hK => (C.transfer i).outside K
    (fun heq => hK ((C.covers K).mpr ⟨i.castSucc, heq.symm⟩))
    (fun heq => hK ((C.covers K).mpr ⟨i.succ, heq.symm⟩))

theorem chainRepair_supported (C : DominoChain P N) (z : Fin n → ℝ) :
    SupportedOnPreliminaryPatch P (chainRepair C z) :=
  (chainRepair_apply C z).symm ▸
    (preliminarySupportSubmodule P).sum_mem (fun i _ =>
      (preliminarySupportSubmodule P).smul_mem _ (chainTransfer_supported C i))

theorem prefixSum_castSucc (f : Fin (N+2) → ℝ) (i : Fin N) :
    prefixSum f i.castSucc = prefixSum (fun j : Fin (N+1) => f j.castSucc) i := by
  change (∑ j : Fin (N+2), if j.val ≤ i.val then f j else 0) = _
  rw [Fin.sum_univ_castSucc]
  simp only [prefixSum, Fin.val_castSucc, Fin.val_last,
    if_neg (Nat.not_le.mpr (Nat.lt_succ_of_lt i.isLt)), add_zero]
  rfl

theorem prefixSum_last (f : Fin (N+2) → ℝ) :
    prefixSum f (Fin.last N) = ∑ j : Fin (N+1), f j.castSucc := by
  change (∑ j : Fin (N+2), if j.val ≤ N then f j else 0) = _
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, if_neg (Nat.not_succ_le_self N), add_zero]
  exact Finset.sum_congr rfl (fun (j : Fin (N+1)) _ => if_pos (Nat.le_of_lt_succ j.isLt))

theorem chain_sum_eq_total (C : DominoChain P N) (z : Fin n → ℝ)
    (hz : ∀ K, K ∉ P.preliminaryCells → z K = 0) :
    (∑ j : Fin (N+1), z (C.order j)) = ∑ K : Fin n, z K :=
  Fintype.sum_of_injective C.order C.order.injective _ z
    (fun K hK => hz K (fun hmem => hK ((C.covers K).mp hmem))) (fun _ => rfl)

theorem chain_basis_reconstruct (C : DominoChain P N) (z : Fin n → ℝ)
    (hz : ∀ K, K ∉ P.preliminaryCells → z K = 0) :
    (∑ j : Fin (N+1), z (C.order j) • Pi.single (C.order j) 1) = z :=
  (Fintype.sum_of_injective C.order C.order.injective _
    (fun K : Fin n => z K • Pi.single K 1)
    (fun K hK =>
      (congrArg (fun r : ℝ => r • (Pi.single K 1 : Fin n → ℝ))
        (hz K (fun hmem => hK ((C.covers K).mp hmem)))).trans (zero_smul ℝ _))
    (fun _ => rfl)).trans (pi_eq_sum_univ' z).symm

theorem chainRepair_moments_eq_prefix (C : DominoChain P N) (z : Fin n → ℝ) :
    moments P (chainRepair C z) =
      ∑ i : Fin N, prefixSum (fun j => z (C.order j)) i •
        (Pi.single (C.order i.castSucc) 1 - Pi.single (C.order i.succ) 1) :=
  (congrArg (moments P) (chainRepair_apply C z)).trans
    ((map_sum (momentsLinearMap P)
      (fun i : Fin N => chainPrefix C i z • (C.transfer i).field) Finset.univ).trans
      (Finset.sum_congr rfl (fun i _ =>
        ((momentsLinearMap P).map_smul _ _).trans
          (congrArg₂ (fun (r : ℝ) (v : Fin n → ℝ) => r • v)
            (chainPrefix_apply C i z) (C.transfer i).moment))))

theorem prefix_summationByParts {V : Type*} [AddCommGroup V] [Module ℝ V]
    (N : ℕ) (f : Fin (N+1) → ℝ) (v : Fin (N+1) → V) :
    (∑ i : Fin N, prefixSum f i • (v i.castSucc - v i.succ)) =
      (∑ j : Fin (N+1), f j • v j) - (∑ j : Fin (N+1), f j) • v (Fin.last N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [prefixSum_castSucc, Fin.succ_castSucc]
    rw [ih (fun j => f j.castSucc) (fun j => v j.castSucc)]
    rw [prefixSum_last, Fin.succ_last]
    rw [Fin.sum_univ_castSucc (fun j : Fin (N+2) => f j • v j),
      Fin.sum_univ_castSucc (fun j : Fin (N+2) => f j)]
    rw [smul_sub, add_smul]
    abel

theorem chainRepair_moments (C : DominoChain P N) (z : Fin n → ℝ)
    (hzOutside : ∀ K, K ∉ P.preliminaryCells → z K = 0)
    (hzSum : (∑ K : Fin n, z K) = 0) : moments P (chainRepair C z) = z :=
  (chainRepair_moments_eq_prefix C z).trans
    ((prefix_summationByParts (V := Fin n → ℝ) N (fun j => z (C.order j))
      (fun j => Pi.single (C.order j) 1)).trans
      ((congrArg₂ (· - ·) (chain_basis_reconstruct C z hzOutside)
        ((congrArg (fun r : ℝ => r • (Pi.single (C.order (Fin.last N)) 1 : Fin n → ℝ))
          ((chain_sum_eq_total C z hzOutside).trans hzSum)).trans (zero_smul ℝ _))).trans
        (sub_zero z)))

theorem chainRepair_empty (C : DominoChain P 0) : chainRepair C = 0 := by
  simp [chainRepair]

theorem chainRepair_spec (C : DominoChain P N) (z : Fin n → ℝ)
    (hzOutside : ∀ K, K ∉ P.preliminaryCells → z K = 0)
    (hzSum : (∑ K : Fin n, z K) = 0) :
    IsAdmissiblePolynomialField P 5 (chainRepair C z) ∧
    SupportedOnPreliminaryPatch P (chainRepair C z) ∧
    HasZeroAllEdgeTraces P (chainRepair C z) ∧ moments P (chainRepair C z) = z :=
  ⟨chainRepair_admissible C z, chainRepair_supported C z,
    chainRepair_edges C z, chainRepair_moments C z hzOutside hzSum⟩

#print axioms prefix_summationByParts
#print axioms chainRepair_empty
#print axioms chainRepair_moments
#print axioms chainRepair_spec
#print axioms chainRepair_admissible
#print axioms chainRepair_edges
#print axioms chainRepair_supported
end LeanProject.Algebraic









