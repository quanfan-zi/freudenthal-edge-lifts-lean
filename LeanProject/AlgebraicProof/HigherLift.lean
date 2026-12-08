import LeanProject.AlgebraicProof.FieldsProduct
import LeanProject.AlgebraicProof.EdgeData
import LeanProject.AlgebraicProof.ReferenceWeightData

noncomputable section
open scoped BigOperators
namespace LeanProject.Algebraic
open LeanProject.Quartic

variable {n m : ℕ} {P : Patch n m} {S : Submodule ℝ (Fin m → ℝ)}
variable {L : EdgeData S →ₗ[ℝ] Field n}

def aMode (L : EdgeData S →ₗ[ℝ] Field n) : S →ₗ[ℝ] Field n :=
  L.comp (LinearMap.inl ℝ S S)

def weightedMode (W : ReferenceWeightData P S L) (d : ℕ) : S →ₗ[ℝ] Field n :=
  (mulFieldMap (fun K => W.b K ^ (d+1))).comp (aMode L)

def higherModeMap (W : ReferenceWeightData P S L) : (ℕ →₀ S) →ₗ[ℝ] Field n :=
  Finsupp.lsum ℝ (weightedMode W)

def higherLift (W : ReferenceWeightData P S L) (k : ℕ) :
    RemainderSpace k S →ₗ[ℝ] Field n :=
  (higherModeMap W).comp (RemainderSpace k S).subtype

theorem higherLift_apply (W : ReferenceWeightData P S L) (k : ℕ)
    (r : RemainderSpace k S) :
    higherLift W k r = ∑ d ∈ (r : ℕ →₀ S).support, weightedMode W d ((r : ℕ →₀ S) d) := rfl

theorem target_value_zero (W : ReferenceWeightData P S L) (g : EdgeData S)
    (i : Fin m) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    value (L g) (P.targetCells i) (segmentPoint P.A P.B t) = 0 :=
  match W.target_vertices i with
  | ⟨a,b,hab,ha,hb⟩ =>
    (congrArg (value (L g) (P.targetCells i))
      (congrArg₂ (fun x y : Point => segmentPoint x y t) ha hb)).symm.trans
        (W.edges g (P.targetCells i) a b hab t ht)

theorem weightedMode_target (W : ReferenceWeightData P S L) (hL : IsQuarticLift P S L)
    (d : ℕ) (a : S) (i : Fin m) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    divergenceValue (weightedMode W d a) (P.targetCells i) (segmentPoint P.A P.B t) =
      beta t * t ^ d * (a : Fin m → ℝ) i := by
  calc
    _ = MvPolynomial.eval (segmentPoint P.A P.B t) (W.b (P.targetCells i) ^ (d+1)) *
        divergenceValue (L (a, 0)) (P.targetCells i) (segmentPoint P.A P.B t) :=
      divergenceValue_mulField_of_value_zero _ _ _ _ (target_value_zero W (a,0) i t ht)
    _ = t ^ (d+1) * prescribedTrace (a, (0:S)) i t :=
      congrArg₂ (· * ·) ((map_pow (MvPolynomial.eval _) _ _).trans
        (congrArg (· ^ (d+1)) (W.target i t ht))) ((hL (a,0)).2.2.1 i t ht)
    _ = _ := by simp [prescribedTrace, beta, pow_succ, mul_comm, mul_left_comm, mul_assoc]

theorem weightedMode_other (W : ReferenceWeightData P S L) (hL : IsQuarticLift P S L)
    (d : ℕ) (a : S) : HasZeroOtherEdgeTraces P (weightedMode W d a) :=
  mulField_other_edges P _ (L (a,0)) (W.edges (a,0)) (hL (a,0)).2.2.2

theorem remainder_support_bound (k : ℕ) (r : RemainderSpace k S) {d : ℕ}
    (hd : d ∈ (r : ℕ →₀ S).support) : d < k-4 := r.property hd

theorem remainder_degree_arithmetic {d k : ℕ} (h : d < k-4) : d+1+4 ≤ k := by omega

theorem higherLift_admissible (W : ReferenceWeightData P S L) (hL : IsQuarticLift P S L)
    (k : ℕ) (r : RemainderSpace k S) :
    IsAdmissiblePolynomialField P k (higherLift W k r) :=
  (higherLift_apply W k r).symm ▸
    (admissiblePolynomialSubmodule P k).sum_mem (fun d hd =>
      admissible_mono P
        (mulPower_admissible P W.b W.degree W.agrees (d+1)
          (L ((r : ℕ →₀ S) d, 0)) (hL _).1)
        (remainder_degree_arithmetic (remainder_support_bound k r hd)))

theorem higherLift_support (W : ReferenceWeightData P S L)
    (k : ℕ) (r : RemainderSpace k S) : SupportedOnTargetStar P (higherLift W k r) :=
  (higherLift_apply W k r).symm ▸
    (targetStarSubmodule P).sum_mem (fun d _ => W.support (d+1) (Nat.succ_pos d) _)

theorem higherLift_other (W : ReferenceWeightData P S L) (hL : IsQuarticLift P S L)
    (k : ℕ) (r : RemainderSpace k S) : HasZeroOtherEdgeTraces P (higherLift W k r) :=
  (higherLift_apply W k r).symm ▸
    (otherEdgeZeroSubmodule P).sum_mem (fun d _ => weightedMode_other W hL d _)

theorem coefficientEval_component (r : ℕ →₀ S) (i : Fin m) (t : ℝ) :
    ((coefficientEval S t r : S) : Fin m → ℝ) i =
      ∑ d ∈ r.support, t ^ d * ((r d : S) : Fin m → ℝ) i := by
  change ((∑ d ∈ r.support, t ^ d • r d : S) : Fin m → ℝ) i = _
  simp [Submodule.coe_sum, Finset.sum_apply]

theorem higherLift_target (W : ReferenceWeightData P S L) (hL : IsQuarticLift P S L)
    (k : ℕ) (r : RemainderSpace k S) (i : Fin m) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    divergenceValue (higherLift W k r) (P.targetCells i) (segmentPoint P.A P.B t) =
      beta t * ((coefficientEval S t (r : ℕ →₀ S) : S) : Fin m → ℝ) i := by
  calc
    _ = ∑ d ∈ (r : ℕ →₀ S).support,
        divergenceValue (weightedMode W d ((r : ℕ →₀ S) d))
          (P.targetCells i) (segmentPoint P.A P.B t) :=
      (congrArg (fun v => divergenceValue v (P.targetCells i) (segmentPoint P.A P.B t))
        (higherLift_apply W k r)).trans (body_trace_sum _ _ _ _)
    _ = ∑ d ∈ (r : ℕ →₀ S).support,
        beta t * t ^ d * (((r : ℕ →₀ S) d : S) : Fin m → ℝ) i :=
      Finset.sum_congr rfl (fun d _ => weightedMode_target W hL d _ i t ht)
    _ = beta t * ∑ d ∈ (r : ℕ →₀ S).support,
        t ^ d * (((r : ℕ →₀ S) d : S) : Fin m → ℝ) i := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = _ := congrArg (beta t * ·) (coefficientEval_component (r : ℕ →₀ S) i t).symm

def IsHigherLift (P : Patch n m) (S : Submodule ℝ (Fin m → ℝ)) (k : ℕ)
    (H : RemainderSpace k S →ₗ[ℝ] Field n) : Prop :=
  ∀ r, IsAdmissiblePolynomialField P k (H r) ∧ SupportedOnTargetStar P (H r) ∧
    (∀ i t, t ∈ Set.Icc (0 : ℝ) 1 →
      divergenceValue (H r) (P.targetCells i) (segmentPoint P.A P.B t) =
        beta t * ((coefficientEval S t (r : ℕ →₀ S) : S) : Fin m → ℝ) i) ∧
    HasZeroOtherEdgeTraces P (H r)

theorem higherLift_spec (W : ReferenceWeightData P S L) (hL : IsQuarticLift P S L)
    (k : ℕ) : IsHigherLift P S k (higherLift W k) :=
  fun r => ⟨higherLift_admissible W hL k r, higherLift_support W k r,
    higherLift_target W hL k r, higherLift_other W hL k r⟩

#print axioms weightedMode_target
#print axioms higherLift_spec
end LeanProject.Algebraic
