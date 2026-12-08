import LeanProject.AlgebraicProof.HigherLift
import LeanProject.AlgebraicProof.MomentControl

noncomputable section
open scoped BigOperators
namespace LeanProject.Algebraic
open LeanProject.Quartic

variable {n m : ℕ} {P : Patch n m} {S : Submodule ℝ (Fin m → ℝ)}
variable {L : EdgeData S →ₗ[ℝ] Field n}

def preliminaryLift (W : ReferenceWeightData P S L) (k : ℕ) :
    EdgePolynomialData k S →ₗ[ℝ] Field n :=
  L.comp (projQuartic k S) + (higherLift W k).comp (LinearMap.snd ℝ _ _)

theorem preliminaryLift_apply (W : ReferenceWeightData P S L) (k : ℕ)
    (g : EdgePolynomialData k S) : preliminaryLift W k g = L g.1 + higherLift W k g.2 := rfl

theorem preliminaryLift_admissible (W : ReferenceWeightData P S L)
    (hL : IsQuarticLift P S L) (k : ℕ) (hk : 4 ≤ k) (g : EdgePolynomialData k S) :
    IsAdmissiblePolynomialField P k (preliminaryLift W k g) :=
  (admissiblePolynomialSubmodule P k).add_mem
    (admissible_mono P (admissible_quartic P (hL g.1).1) hk)
    (higherLift_admissible W hL k g.2)

theorem preliminaryLift_supported (W : ReferenceWeightData P S L)
    (hL : IsQuarticLift P S L) (k : ℕ) (g : EdgePolynomialData k S) :
    SupportedOnPreliminaryPatch P (preliminaryLift W k g) := by
  intro K hK
  have hH := targetStar_preliminary P (higherLift W k g.2) W.hpre (higherLift_support W k g.2) K hK
  ext j
  simp [preliminaryLift_apply, (hL g.1).2.1 K hK, hH]

theorem edgeTraceComponent_decompose (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (g : EdgePolynomialData k S) (i : Fin m) (t : ℝ) :
    edgeTraceComponent k S i t g = prescribedTrace g.1 i t +
      beta t * ((coefficientEval S t (g.2 : ℕ →₀ S) : S) : Fin m → ℝ) i := by
  simp [edgeTraceComponent, edgeTrace, endpointA, endpointB, remainderEval,
    remainderCoefficients, projQuartic, prescribedTrace, mul_comm, mul_assoc, add_assoc]

theorem preliminaryLift_target (W : ReferenceWeightData P S L)
    (hL : IsQuarticLift P S L) (k : ℕ) (g : EdgePolynomialData k S)
    (i : Fin m) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    divergenceValue (preliminaryLift W k g) (P.targetCells i) (segmentPoint P.A P.B t) =
      edgeTraceComponent k S i t g :=
  ((divergenceValueLinearMap (P.targetCells i) (segmentPoint P.A P.B t)).map_add _ _).trans
    ((congrArg₂ (· + ·) ((hL g.1).2.2.1 i t ht) (higherLift_target W hL k g.2 i t ht)).trans
      (edgeTraceComponent_decompose k S g i t).symm)

theorem preliminaryLift_other (W : ReferenceWeightData P S L)
    (hL : IsQuarticLift P S L) (k : ℕ) (g : EdgePolynomialData k S) :
    HasZeroOtherEdgeTraces P (preliminaryLift W k g) :=
  (otherEdgeZeroSubmodule P).add_mem (hL g.1).2.2.2 (higherLift_other W hL k g.2)

theorem higherLift_moments_zero (W : ReferenceWeightData P S L)
    (hM : WeightedMomentsZero P L W.b) (k : ℕ) (r : RemainderSpace k S) :
    totalMoments P (higherLift W k r) = 0 :=
  (congrArg (totalMoments P) (higherLift_apply W k r)).trans
    ((map_sum (totalMoments P) _ _).trans
      (Finset.sum_eq_zero (fun d _ => hM (d+1) ((r : ℕ →₀ S) d,0))))

theorem preliminaryLift_moments_zero (W : ReferenceWeightData P S L)
    (hM : WeightedMomentsZero P L W.b) (k : ℕ) (g : EdgePolynomialData k S) :
    totalMoments P (preliminaryLift W k g) = 0 :=
  ((totalMoments P).map_add (L g.1) (higherLift W k g.2)).trans
    ((congrArg₂ (· + ·) (WeightedMomentsZero.unweighted P hM g.1)
      (higherLift_moments_zero W hM k g.2)).trans (add_zero 0))

def IsPreliminaryLift (P : Patch n m) (S : Submodule ℝ (Fin m → ℝ)) (k : ℕ)
    (Lk : EdgePolynomialData k S →ₗ[ℝ] Field n) : Prop :=
  ∀ g, IsAdmissiblePolynomialField P k (Lk g) ∧ SupportedOnPreliminaryPatch P (Lk g) ∧
    (∀ i t, t ∈ Set.Icc (0 : ℝ) 1 →
      divergenceValue (Lk g) (P.targetCells i) (segmentPoint P.A P.B t) =
        edgeTraceComponent k S i t g) ∧
    HasZeroOtherEdgeTraces P (Lk g) ∧ totalMoments P (Lk g) = 0

theorem preliminaryLift_spec (W : ReferenceWeightData P S L) (hL : IsQuarticLift P S L)
    (hM : WeightedMomentsZero P L W.b) (k : ℕ) (hk : 4 ≤ k) :
    IsPreliminaryLift P S k (preliminaryLift W k) :=
  fun g => ⟨preliminaryLift_admissible W hL k hk g, preliminaryLift_supported W hL k g,
    preliminaryLift_target W hL k g, preliminaryLift_other W hL k g,
    preliminaryLift_moments_zero W hM k g⟩

#print axioms preliminaryLift_spec
end LeanProject.Algebraic
