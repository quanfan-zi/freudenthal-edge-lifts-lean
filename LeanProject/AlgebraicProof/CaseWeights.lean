import LeanProject.AlgebraicProof.ReferenceCases
import LeanProject.AlgebraicProof.ReferenceWeights
import LeanProject.AlgebraicProof.PiolaWeights

noncomputable section
namespace LeanProject.Algebraic
open LeanProject.Quartic

def referenceWeight (c : ReferenceGeometry) :
    ReferenceWeightData (referencePatch c) (referenceCompatibility c) (referenceLift c) :=
  match c with
  | .bodyDiagonal => bodyReferenceWeight
  | .interiorCoordinate => piolaWeightData interiorCoordinateEquiv bodyReferenceWeight
  | .interiorFaceDiagonal => faceReferenceWeight
  | .singleRidge => singleReferenceWeight
  | .boundaryDiagonal => diagonalReferenceWeight
  | .boundaryCoordinate => coordinateReferenceWeight
  | .doubleRidge => piolaWeightData ridgeRotationEquiv ridgeSourceReferenceWeight

#print axioms referenceWeight
end LeanProject.Algebraic
