import LeanProject.AlgebraicProof.HermiteSurjective
import LeanProject.AlgebraicProof.PreliminaryConsequences

noncomputable section
open scoped BigOperators
namespace LeanProject.Algebraic
open LeanProject.Quartic

variable {n m : ℕ} {P : Patch n m} {S : Submodule ℝ (Fin m → ℝ)}
variable {L : EdgeData S →ₗ[ℝ] Field n}

/-- The preliminary field operator on the full endpoint-zero S-polynomial space. -/
def polynomialPreliminaryLift (W : ReferenceWeightData P S L) (k : ℕ) (hk : 4 ≤ k) :
    AdmissiblePolynomials k S →ₗ[ℝ] Field n :=
  (preliminaryLift W k).comp (edgePolynomialDecomposition k S hk)

/-- Actual input-polynomial values, gluing, boundary values and Lebesgue moments. -/
def IsPolynomialPreliminaryLift (P : Patch n m) (S : Submodule ℝ (Fin m → ℝ)) (k : ℕ)
    (Lraw : AdmissiblePolynomials k S →ₗ[ℝ] Field n) : Prop :=
  ∀ u, IsAdmissiblePolynomialField P k (Lraw u) ∧
    SupportedOnPreliminaryPatch P (Lraw u) ∧
    (∀ i t, t ∈ Set.Icc (0 : ℝ) 1 →
      divergenceValue (Lraw u) (P.targetCells i) (segmentPoint P.A P.B t) =
        ((coefficientEval S t (u : ℕ →₀ S) : S) : Fin m → ℝ) i) ∧
    HasZeroOtherEdgeTraces P (Lraw u) ∧
    (∑ K ∈ P.preliminaryCells, moments P (Lraw u) K) = 0

theorem polynomialPreliminaryLift_spec (W : ReferenceWeightData P S L)
    (hL : IsQuarticLift P S L) (hM : WeightedMomentsZero P L W.b)
    (k : ℕ) (hk : 4 ≤ k) :
    IsPolynomialPreliminaryLift P S k (polynomialPreliminaryLift W k hk) :=
  fun u =>
    let g := edgePolynomialDecomposition k S hk u
    ⟨preliminaryLift_admissible W hL k hk g, preliminaryLift_supported W hL k g,
      (fun i t ht => (preliminaryLift_target W hL k g i t ht).trans
        (congrArg (fun s : S => (s : Fin m → ℝ) i) (decompose_eval k S hk u t))),
      preliminaryLift_other W hL k g,
      IsPreliminaryLift.preliminary_moments_zero P S k (preliminaryLift W k)
        (preliminaryLift_spec W hL hM k hk) g⟩

theorem polynomialPreliminaryLift_totalMoments_zero (W : ReferenceWeightData P S L)
    (hM : WeightedMomentsZero P L W.b) (k : ℕ) (hk : 4 ≤ k)
    (u : AdmissiblePolynomials k S) :
    totalMoments P (polynomialPreliminaryLift W k hk u) = 0 :=
  preliminaryLift_moments_zero W hM k (edgePolynomialDecomposition k S hk u)

/-- The quartic lift on genuine cubic endpoint-zero S-polynomials. -/
def polynomialQuarticLift (L : EdgeData S →ₗ[ℝ] Field n) :
    AdmissiblePolynomials 4 S →ₗ[ℝ] Field n :=
  L.comp ((projQuartic 4 S).comp (edgePolynomialDecomposition 4 S (le_refl 4)))

def IsPolynomialQuarticLift (P : Patch n m) (S : Submodule ℝ (Fin m → ℝ))
    (Lraw : AdmissiblePolynomials 4 S →ₗ[ℝ] Field n) : Prop :=
  ∀ u, IsAdmissibleQuarticField P (Lraw u) ∧ SupportedOnPreliminaryPatch P (Lraw u) ∧
    (∀ i t, t ∈ Set.Icc (0 : ℝ) 1 →
      divergenceValue (Lraw u) (P.targetCells i) (segmentPoint P.A P.B t) =
        ((coefficientEval S t (u : ℕ →₀ S) : S) : Fin m → ℝ) i) ∧
    HasZeroOtherEdgeTraces P (Lraw u)

theorem quartic_trace_no_remainder (g : EdgePolynomialData 4 S) (i : Fin m) (t : ℝ) :
    edgeTraceComponent 4 S i t g = prescribedTrace g.1 i t := by
  simp [edgeTraceComponent_decompose, remainder_four_zero S g]

theorem quartic_prescribed_eq_eval (S : Submodule ℝ (Fin m → ℝ))
    (u : AdmissiblePolynomials 4 S) (i : Fin m) (t : ℝ) :
    prescribedTrace (projQuartic 4 S (edgePolynomialDecomposition 4 S (le_refl 4) u)) i t =
      ((coefficientEval S t (u : ℕ →₀ S) : S) : Fin m → ℝ) i :=
  (quartic_trace_no_remainder (edgePolynomialDecomposition 4 S (le_refl 4) u) i t).symm.trans
    (congrArg (fun s : S => (s : Fin m → ℝ) i) (decompose_eval 4 S (le_refl 4) u t))

theorem polynomialQuarticLift_spec (L : EdgeData S →ₗ[ℝ] Field n)
    (hL : IsQuarticLift P S L) : IsPolynomialQuarticLift P S (polynomialQuarticLift L) :=
  fun u =>
    let g := projQuartic 4 S (edgePolynomialDecomposition 4 S (le_refl 4) u)
    ⟨(hL g).1, (hL g).2.1,
      (fun i t ht => ((hL g).2.2.1 i t ht).trans (quartic_prescribed_eq_eval S u i t)),
      (hL g).2.2.2⟩

#print axioms polynomialPreliminaryLift_spec
#print axioms polynomialPreliminaryLift_totalMoments_zero
#print axioms polynomialQuarticLift_spec
end LeanProject.Algebraic
