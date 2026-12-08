import LeanProject.AlgebraicProof.ReferenceMoments
import LeanProject.AlgebraicProof.PolynomialOperators

/-!
# Theorem 4.3: all-degree preliminary lifts

This is the agreed algebraic and local-geometric version. Its input is an
arbitrary S-valued polynomial of degree < k that vanishes at both endpoints.
The actual linear lift has degree <= k, matching, zero boundary values,
preliminary support, every required edge trace and zero total divergence moment.
No Sobolev membership or norm estimate is assumed or asserted in this version.
-/
namespace LeanProject
open Quartic Algebraic

theorem theorem4_3_explicit (c : ReferenceGeometry) (k : ℕ) (hk : 4 ≤ k) :
    IsPolynomialPreliminaryLift (referencePatch c) (referenceCompatibility c) k
      (polynomialPreliminaryLift (referenceWeight c) k hk) :=
  polynomialPreliminaryLift_spec (referenceWeight c) (referenceLift_spec c)
    (referenceMoments c) k hk

theorem theorem4_3 (c : ReferenceGeometry) (k : ℕ) (hk : 4 ≤ k) :
    ∃ L : AdmissiblePolynomials k (referenceCompatibility c) →ₗ[ℝ] Field (cellCount c),
      IsPolynomialPreliminaryLift (referencePatch c) (referenceCompatibility c) k L :=
  ⟨polynomialPreliminaryLift (referenceWeight c) k hk, theorem4_3_explicit c k hk⟩

/-- The same operator in the equivalent endpoint/remainder coordinates. -/
theorem theorem4_3_modes (c : ReferenceGeometry) (k : ℕ) (hk : 4 ≤ k) :
    IsPreliminaryLift (referencePatch c) (referenceCompatibility c) k
      (preliminaryLift (referenceWeight c) k) :=
  preliminaryLift_spec (referenceWeight c) (referenceLift_spec c) (referenceMoments c) k hk

#print axioms theorem4_3
#print axioms theorem4_3_modes
end LeanProject
