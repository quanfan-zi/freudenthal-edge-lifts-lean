import LeanProject.AlgebraicProof.ReferenceCases
import LeanProject.AlgebraicProof.PolynomialOperators

/-!
# Lemma 4.1: quartic preliminary lifts

Algebraic and local-geometric statement, with compatible endpoint coefficients
parametrizing the cubic edge data. Fields are actual Cartesian polynomials;
matching, zero boundary values, support and divergence traces are all included.
-/
namespace LeanProject
open Quartic Algebraic

/-- The explicit lift realizes every compatible quartic-core edge datum in all seven cases. -/
theorem lemma4_1_explicit (c : ReferenceGeometry) :
    IsQuarticLift (referencePatch c) (referenceCompatibility c) (referenceLift c) :=
  referenceLift_spec c

/-- Lemma 4.1, in the agreed polynomial and geometry formulation. -/
theorem lemma4_1_coefficients (c : ReferenceGeometry) :
    ∃ L : EdgeData (referenceCompatibility c) →ₗ[ℝ] Field (cellCount c),
      IsQuarticLift (referencePatch c) (referenceCompatibility c) L :=
  ⟨referenceLift c, lemma4_1_explicit c⟩

/-- Lemma 4.1 on the full space of compatible cubic endpoint-zero polynomials. -/
theorem lemma4_1 (c : ReferenceGeometry) :
    ∃ L : AdmissiblePolynomials 4 (referenceCompatibility c) →ₗ[ℝ] Field (cellCount c),
      IsPolynomialQuarticLift (referencePatch c) (referenceCompatibility c) L :=
  ⟨polynomialQuarticLift (referenceLift c), polynomialQuarticLift_spec _ (referenceLift_spec c)⟩

#print axioms lemma4_1
#print axioms lemma4_1_coefficients
end LeanProject
