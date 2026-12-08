import LeanProject.AlgebraicProof.ReferenceQuarticEdgeOperator
import LeanProject.Lemma4_5

/-!
# Theorem 4.7: reference local edge operators, without norm estimates

The operators act on the full compatible endpoint-zero polynomial space.
The conclusions concern actual Cartesian polynomials, matching values,
zero outer boundary, all divergence edge traces, and Lebesgue cell moments.
-/
noncomputable section
namespace LeanProject
open Quartic Algebraic

theorem theorem4_7_quartic (c : ReferenceGeometry) :
    ∃ U : AdmissiblePolynomials 4 (referenceCompatibility c) →ₗ[ℝ] Field (cellCount c),
      IsPolynomialEdgeLift (referencePatch c) (referenceCompatibility c) 4 U :=
  ⟨referenceQuarticEdgeLift c, referenceQuarticEdgeLift_spec c⟩

theorem theorem4_7_high_degree (c : ReferenceGeometry) (k : ℕ) (hk : 5 ≤ k) :
    IsPolynomialEdgeLift (referencePatch c) (referenceCompatibility c) k
      (referenceHighEdgeLift c k hk) := referenceHighEdgeLift_spec c k hk

/-- All seven geometries and all degrees k≥4, with every cell moment zero. -/
theorem theorem4_7 (c : ReferenceGeometry) (k : ℕ) (hk : 4 ≤ k) :
    ∃ U : AdmissiblePolynomials k (referenceCompatibility c) →ₗ[ℝ] Field (cellCount c),
      IsPolynomialEdgeLift (referencePatch c) (referenceCompatibility c) k U :=
  (lt_or_eq_of_le hk).elim
    (fun h => ⟨referenceHighEdgeLift c k h, theorem4_7_high_degree c k h⟩)
    (fun h => h ▸ theorem4_7_quartic c)

/-- Quintic repair does not enlarge the preliminary patch. -/
theorem theorem4_7_high_degree_support (c : ReferenceGeometry) (k : ℕ) (hk : 5 ≤ k)
    (u : AdmissiblePolynomials k (referenceCompatibility c)) :
    SupportedOnPreliminaryPatch (referencePatch c) (referenceHighEdgeLift c k hk u) :=
  referenceHighEdgeLift_supported c k hk u

#print axioms theorem4_7
#print axioms theorem4_7_quartic
#print axioms theorem4_7_high_degree
#print axioms theorem4_7_high_degree_support
end LeanProject
