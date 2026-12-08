import LeanProject.AlgebraicProof.CaseWeights
import LeanProject.AlgebraicProof.HigherLift
import LeanProject.AlgebraicProof.Decomposition

/-!
# Lemma 4.2: higher-order edge modes

For every k >= 5 and every compatible remainder polynomial of degree <= k-5,
the explicit linear lift has degree <= k, matches beta times the given data,
vanishes on every other edge in divergence, and is supported on the exact star.
Matching on cell intersections and zero outer boundary values are included.
-/
namespace LeanProject
open Quartic Algebraic

theorem lemma4_2_explicit (c : ReferenceGeometry) (k : ℕ) (_hk : 5 ≤ k) :
    IsHigherLift (referencePatch c) (referenceCompatibility c) k
      (higherLift (referenceWeight c) k) :=
  higherLift_spec (referenceWeight c) (referenceLift_spec c) k

theorem lemma4_2 (c : ReferenceGeometry) (k : ℕ) (hk : 5 ≤ k) :
    ∃ H : RemainderSpace k (referenceCompatibility c) →ₗ[ℝ] Field (cellCount c),
      IsHigherLift (referencePatch c) (referenceCompatibility c) k H :=
  ⟨higherLift (referenceWeight c) k, lemma4_2_explicit c k hk⟩

/-- The remainder coefficients represent genuine polynomials of degree at most k-5. -/
theorem lemma4_2_input_degree (c : ReferenceGeometry) (k : ℕ) (hk : 5 ≤ k)
    (r : RemainderSpace k (referenceCompatibility c)) (i : Fin (targetCount c)) :
    (coordinatePolynomial (referenceCompatibility c) i
      (r : ℕ →₀ referenceCompatibility c)).natDegree ≤ k-5 :=
  remainderPolynomial_natDegree_le k (referenceCompatibility c) hk (0,r) i

theorem lemma4_2_target (c : ReferenceGeometry) (k : ℕ)
    (r : RemainderSpace k (referenceCompatibility c)) (i : Fin (targetCount c))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    divergenceValue (higherLift (referenceWeight c) k r) ((referencePatch c).targetCells i)
      (segmentPoint (referencePatch c).A (referencePatch c).B t) =
      beta t * (coordinatePolynomial (referenceCompatibility c) i
        (r : ℕ →₀ referenceCompatibility c)).eval t :=
  (higherLift_target (referenceWeight c) (referenceLift_spec c) k r i t ht).trans
    (congrArg (beta t * ·)
      (coordinatePolynomial_eval (referenceCompatibility c) (r : ℕ →₀ referenceCompatibility c) i t).symm)

#print axioms lemma4_2
#print axioms lemma4_2_target
end LeanProject
