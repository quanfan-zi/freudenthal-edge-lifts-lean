import LeanProject.AlgebraicProof.ReferencePolynomialRepair

/-!
# Lemma 4.5: domino moment repair

A genuine quintic field repairs every cell moment of the preliminary lift.
It preserves the preliminary support and has zero divergence on every edge.
-/
noncomputable section
open scoped BigOperators
namespace LeanProject
open Quartic Algebraic

theorem lemma4_5_explicit (c : ReferenceGeometry) (k : ℕ) (hk : 5 ≤ k) :
    IsPolynomialMomentRepair (referencePatch c) (referenceCompatibility c) k
      (referencePreliminaryEdgeLift c k ((by decide : 4 ≤ 5).trans hk))
      (referencePolynomialRepair c k hk) := referencePolynomialRepair_spec c k hk

theorem lemma4_5 (c : ReferenceGeometry) (k : ℕ) (hk : 5 ≤ k) :
    ∃ R : AdmissiblePolynomials k (referenceCompatibility c) →ₗ[ℝ] Field (cellCount c),
      IsPolynomialMomentRepair (referencePatch c) (referenceCompatibility c) k
        (referencePreliminaryEdgeLift c k ((by decide : 4 ≤ 5).trans hk)) R :=
  ⟨referencePolynomialRepair c k hk, referencePolynomialRepair_spec c k hk⟩

/-- The stronger moment-only right inverse used in the construction. -/
theorem lemma4_5_moment_right_inverse (c : ReferenceGeometry) :
    ∃ D : (Fin (cellCount c) → ℝ) →ₗ[ℝ] Field (cellCount c),
      ∀ z, (∀ K, K ∉ (referencePatch c).preliminaryCells → z K = 0) →
        (∑ K, z K) = 0 →
        IsAdmissiblePolynomialField (referencePatch c) 5 (D z) ∧
        SupportedOnPreliminaryPatch (referencePatch c) (D z) ∧
        HasZeroAllEdgeTraces (referencePatch c) (D z) ∧
        moments (referencePatch c) (D z) = z :=
  ⟨chainRepair (referenceDominoChain c), fun z hz hs =>
    ⟨chainRepair_admissible _ z, chainRepair_supported _ z, chainRepair_edges _ z,
      chainRepair_moments _ z hz hs⟩⟩

#print axioms lemma4_5
#print axioms lemma4_5_explicit
#print axioms lemma4_5_moment_right_inverse
end LeanProject
