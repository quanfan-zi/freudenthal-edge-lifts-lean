import LeanProject.AlgebraicProof.ChainPolynomialRepair
import LeanProject.AlgebraicProof.ReferenceDominoCases
import LeanProject.AlgebraicProof.ReferenceMoments

noncomputable section
namespace LeanProject.Algebraic
open LeanProject.Quartic

def referencePreliminaryEdgeLift (c : ReferenceGeometry) (k : ℕ) (hk : 4 ≤ k) :
    AdmissiblePolynomials k (referenceCompatibility c) →ₗ[ℝ] Field (cellCount c) :=
  polynomialPreliminaryLift (referenceWeight c) k hk

theorem referencePreliminaryEdgeLift_spec (c : ReferenceGeometry) (k : ℕ) (hk : 4 ≤ k) :
    IsPolynomialPreliminaryLift (referencePatch c) (referenceCompatibility c) k
      (referencePreliminaryEdgeLift c k hk) :=
  polynomialPreliminaryLift_spec (referenceWeight c) (referenceLift_spec c)
    (referenceMoments c) k hk

def referencePolynomialRepair (c : ReferenceGeometry) (k : ℕ) (hk : 5 ≤ k) :
    AdmissiblePolynomials k (referenceCompatibility c) →ₗ[ℝ] Field (cellCount c) :=
  chainPolynomialRepair (referenceDominoChain c)
    (referencePreliminaryEdgeLift c k ((by decide : 4 ≤ 5).trans hk))

theorem referencePolynomialRepair_spec (c : ReferenceGeometry) (k : ℕ) (hk : 5 ≤ k) :
    IsPolynomialMomentRepair (referencePatch c) (referenceCompatibility c) k
      (referencePreliminaryEdgeLift c k ((by decide : 4 ≤ 5).trans hk))
      (referencePolynomialRepair c k hk) :=
  chainPolynomialRepair_spec (referenceDominoChain c) _
    (referencePreliminaryEdgeLift_spec c k _)

def referenceHighEdgeLift (c : ReferenceGeometry) (k : ℕ) (hk : 5 ≤ k) :
    AdmissiblePolynomials k (referenceCompatibility c) →ₗ[ℝ] Field (cellCount c) :=
  referencePreliminaryEdgeLift c k ((by decide : 4 ≤ 5).trans hk) -
    referencePolynomialRepair c k hk

theorem referenceHighEdgeLift_spec (c : ReferenceGeometry) (k : ℕ) (hk : 5 ≤ k) :
    IsPolynomialEdgeLift (referencePatch c) (referenceCompatibility c) k
      (referenceHighEdgeLift c k hk) :=
  correctedPolynomialLift_spec (referenceWeight c) hk
    (referencePreliminaryEdgeLift_spec c k _) (referencePolynomialRepair_spec c k hk)

theorem referenceHighEdgeLift_supported (c : ReferenceGeometry) (k : ℕ) (hk : 5 ≤ k)
    (u : AdmissiblePolynomials k (referenceCompatibility c)) :
    SupportedOnPreliminaryPatch (referencePatch c) (referenceHighEdgeLift c k hk u) :=
  (preliminarySupportSubmodule (referencePatch c)).sub_mem
    (referencePreliminaryEdgeLift_spec c k _ u).2.1
    (referencePolynomialRepair_spec c k hk u).2.1

#print axioms referencePolynomialRepair_spec
#print axioms referenceHighEdgeLift_spec
end LeanProject.Algebraic
