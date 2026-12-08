import LeanProject.QuarticProof.FieldBoundary
import LeanProject.QuarticProof.PolynomialTransform
import LeanProject.QuarticProof.Integrals

noncomputable section
open scoped BigOperators
namespace LeanProject.Algebraic
open LeanProject.Quartic

variable {n m : ℕ}

def HasDegreeAtMost (k : ℕ) (v : Field n) : Prop :=
  ∀ K j, (v K j).totalDegree ≤ k

def IsAdmissiblePolynomialField (P : Patch n m) (k : ℕ) (v : Field n) : Prop :=
  HasDegreeAtMost k v ∧ AgreesOnIntersections P v ∧ VanishesOnOuterBoundary P v

def VanishesVectorOnEdges (P : Patch n m) (v : Field n) : Prop :=
  ∀ K i j, i ≠ j → ∀ t, t ∈ Set.Icc (0 : ℝ) 1 →
    value v K (segmentPoint (P.vertices K i) (P.vertices K j) t) = 0

def SupportedOnTargetStar (P : Patch n m) (v : Field n) : Prop :=
  ∀ K, K ∉ Set.range P.targetCells → v K = 0

def mulField (q : Fin n → Poly) (v : Field n) : Field n :=
  fun K j => q K * v K j

def mulFieldMap (q : Fin n → Poly) : Field n →ₗ[ℝ] Field n where
  toFun := mulField q
  map_add' v w := funext fun K => funext fun j => mul_add _ _ _
  map_smul' c v := by
    ext K j
    simp [mulField, Algebra.smul_def, mul_left_comm]

theorem mulField_value (q : Fin n → Poly) (v : Field n) (K : Fin n) (x : Point) :
    value (mulField q v) K x = MvPolynomial.eval x (q K) • value v K x :=
  funext fun _ => map_mul (MvPolynomial.eval x) _ _

theorem mulField_degree {a b : ℕ} (q : Fin n → Poly) (v : Field n)
    (hq : ∀ K, (q K).totalDegree ≤ a) (hv : HasDegreeAtMost b v) :
    HasDegreeAtMost (a+b) (mulField q v) :=
  fun K j => (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hq K) (hv K j))

theorem mulField_agrees (P : Patch n m) (q : Fin n → Poly) (v : Field n)
    (hq : ∀ K L x, x ∈ cell P K → x ∈ cell P L →
      MvPolynomial.eval x (q K) = MvPolynomial.eval x (q L))
    (hv : AgreesOnIntersections P v) : AgreesOnIntersections P (mulField q v) :=
  fun K L x hx hy => (mulField_value q v K x).trans
    ((congrArg₂ (fun r : ℝ => fun w : Point => r • w) (hq K L x hx hy)
      (hv K L x hx hy)).trans (mulField_value q v L x).symm)

theorem mulField_outer_zero (P : Patch n m) (q : Fin n → Poly) (v : Field n)
    (hv : VanishesOnOuterBoundary P v) : VanishesOnOuterBoundary P (mulField q v) :=
  fun K x hx hf => (mulField_value q v K x).trans
    ((congrArg (fun w : Point => MvPolynomial.eval x (q K) • w) (hv K x hx hf)).trans
      (smul_zero _))

theorem admissible_quartic (P : Patch n m) {v : Field n}
    (h : IsAdmissibleQuarticField P v) : IsAdmissiblePolynomialField P 4 v := h

theorem admissible_mono (P : Patch n m) {k l : ℕ} {v : Field n}
    (h : IsAdmissiblePolynomialField P k v) (hkl : k ≤ l) :
    IsAdmissiblePolynomialField P l v :=
  ⟨fun K j => (h.1 K j).trans hkl, h.2⟩

def admissiblePolynomialSubmodule (P : Patch n m) (k : ℕ) : Submodule ℝ (Field n) where
  carrier := {v | IsAdmissiblePolynomialField P k v}
  zero_mem' := ⟨fun _ _ => by simp, (Boundary.admissible_zero P).2⟩
  add_mem' hv hw := ⟨fun K j => Boundary.degree_add_le (hv.1 K j) (hw.1 K j),
    Boundary.agrees_add P hv.2.1 hw.2.1, Boundary.outer_zero_add P hv.2.2 hw.2.2⟩
  smul_mem' c _ hv := ⟨fun K j => (MvPolynomial.totalDegree_smul_le c _).trans (hv.1 K j),
    Boundary.agrees_smul P hv.2.1 c, Boundary.outer_zero_smul P hv.2.2 c⟩

def targetStarSubmodule (P : Patch n m) : Submodule ℝ (Field n) where
  carrier := {v | SupportedOnTargetStar P v}
  zero_mem' := fun _ _ => rfl
  add_mem' hv hw := fun K hK => by simp [Pi.add_apply, hv K hK, hw K hK]
  smul_mem' c _ hv := fun K hK => by simp [Pi.smul_apply, hv K hK]

theorem targetStar_preliminary (P : Patch n m) (v : Field n)
    (hpre : ∀ i, P.targetCells i ∈ P.preliminaryCells)
    (hv : SupportedOnTargetStar P v) : SupportedOnPreliminaryPatch P v :=
  fun K hK => hv K (fun ⟨i, hi⟩ => hK (hi ▸ hpre i))

#print axioms mulField_agrees
#print axioms admissiblePolynomialSubmodule
end LeanProject.Algebraic
