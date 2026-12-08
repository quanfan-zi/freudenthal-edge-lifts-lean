import LeanProject.AlgebraicProof.PolynomialCorrection
import LeanProject.AlgebraicProof.CaseWeights

noncomputable section
namespace LeanProject.Algebraic
open LeanProject.Quartic

def referenceQuarticEdgeLift (c : ReferenceGeometry) :
    AdmissiblePolynomials 4 (referenceCompatibility c) →ₗ[ℝ] Field (cellCount c) :=
  polynomialQuarticLift (correctedLift (referenceLift c) (referenceRepair c))

theorem referenceQuarticEdgeLift_spec (c : ReferenceGeometry) :
    IsPolynomialEdgeLift (referencePatch c) (referenceCompatibility c) 4
      (referenceQuarticEdgeLift c) :=
  correctedQuarticPolynomialLift_spec (referenceWeight c)
    (referenceLift_spec c) (referenceRepair_spec c)

#print axioms referenceQuarticEdgeLift_spec
end LeanProject.Algebraic
