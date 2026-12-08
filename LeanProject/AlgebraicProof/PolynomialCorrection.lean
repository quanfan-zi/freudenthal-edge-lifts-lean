import LeanProject.AlgebraicProof.PolynomialOperators
import LeanProject.AlgebraicProof.QuarticConsequences

noncomputable section
namespace LeanProject.Algebraic
open LeanProject.Quartic

variable {n m : ℕ} {P : Patch n m} {S : Submodule ℝ (Fin m → ℝ)}
variable {L R : EdgeData S →ₗ[ℝ] Field n}

/-- All algebraic conclusions of the reference edge-operator theorem. -/
def IsPolynomialEdgeLift (P : Patch n m) (S : Submodule ℝ (Fin m → ℝ)) (k : ℕ)
    (U : AdmissiblePolynomials k S →ₗ[ℝ] Field n) : Prop :=
  ∀ u, IsAdmissiblePolynomialField P k (U u) ∧
    (∀ i t, t ∈ Set.Icc (0 : ℝ) 1 →
      divergenceValue (U u) (P.targetCells i) (segmentPoint P.A P.B t) =
        ((coefficientEval S t (u : ℕ →₀ S) : S) : Fin m → ℝ) i) ∧
    HasZeroOtherEdgeTraces P (U u) ∧ moments P (U u) = 0

/-- The quintic moment repair retains the preliminary support and all edge traces. -/
def IsPolynomialMomentRepair (P : Patch n m) (S : Submodule ℝ (Fin m → ℝ)) (k : ℕ)
    (Lraw Rraw : AdmissiblePolynomials k S →ₗ[ℝ] Field n) : Prop :=
  ∀ u, IsAdmissiblePolynomialField P 5 (Rraw u) ∧
    SupportedOnPreliminaryPatch P (Rraw u) ∧
    HasZeroAllEdgeTraces P (Rraw u) ∧ moments P (Rraw u) = moments P (Lraw u)

theorem all_edges_target_zero (W : ReferenceWeightData P S L)
    {v : Field n} (hv : HasZeroAllEdgeTraces P v)
    (i : Fin m) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    divergenceValue v (P.targetCells i) (segmentPoint P.A P.B t) = 0 :=
  match W.target_vertices i with
  | ⟨a,b,hab,ha,hb⟩ =>
    (congrArg (divergenceValue v (P.targetCells i))
      (congrArg₂ (fun x y : Point => segmentPoint x y t) ha hb)).symm.trans
        (hv (P.targetCells i) a b hab t ht)

theorem correctedPolynomialLift_spec (W : ReferenceWeightData P S L)
    {k : ℕ} (hk : 5 ≤ k)
    {Lraw Rraw : AdmissiblePolynomials k S →ₗ[ℝ] Field n}
    (hL : IsPolynomialPreliminaryLift P S k Lraw)
    (hR : IsPolynomialMomentRepair P S k Lraw Rraw) :
    IsPolynomialEdgeLift P S k (Lraw - Rraw) :=
  fun u =>
    ⟨(admissiblePolynomialSubmodule P k).sub_mem (hL u).1
        (admissible_mono P (hR u).1 hk),
      (fun i t ht => ((divergenceValueLinearMap (P.targetCells i)
        (segmentPoint P.A P.B t)).map_sub (Lraw u) (Rraw u)).trans
          ((congrArg₂ (· - ·) ((hL u).2.2.1 i t ht)
            (all_edges_target_zero W (hR u).2.2.1 i t ht)).trans (sub_zero _))),
      (otherEdgeZeroSubmodule P).sub_mem (hL u).2.2.2.1
        (fun K i j hij _ t ht => (hR u).2.2.1 K i j hij t ht),
      ((momentsLinearMap P).map_sub (Lraw u) (Rraw u)).trans
        ((congrArg (fun z => moments P (Lraw u) - z) (hR u).2.2.2).trans (sub_self _))⟩

/-- Quartic correction on the full input polynomial space, with no assumed decomposition. -/
theorem correctedQuarticPolynomialLift_spec (W : ReferenceWeightData P S L)
    (hL : IsQuarticLift P S L) (hR : IsQuarticRepair P S L R) :
    IsPolynomialEdgeLift P S 4 (polynomialQuarticLift (correctedLift L R)) :=
  fun u =>
    let g := projQuartic 4 S (edgePolynomialDecomposition 4 S (le_refl 4) u)
    let h := corrected_quartic_properties W hL hR g
    ⟨h.1, (fun i t ht => (h.2.1 i t ht).trans (quartic_prescribed_eq_eval S u i t)),
      h.2.2.1, h.2.2.2⟩

#print axioms correctedPolynomialLift_spec
#print axioms correctedQuarticPolynomialLift_spec
end LeanProject.Algebraic
