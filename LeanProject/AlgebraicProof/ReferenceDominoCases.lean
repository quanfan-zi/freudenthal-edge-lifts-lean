import LeanProject.AlgebraicProof.ReferenceDominoBases
import LeanProject.AlgebraicProof.ReferenceSingleDomino
import LeanProject.AlgebraicProof.DominoPiola

noncomputable section
namespace LeanProject.Algebraic
open LeanProject.Quartic

def referenceChainLength : ReferenceGeometry → ℕ
  | .bodyDiagonal | .interiorCoordinate => 5
  | .interiorFaceDiagonal => 3
  | .singleRidge => 0
  | .boundaryDiagonal => 1
  | .boundaryCoordinate | .doubleRidge => 2

/-- Concrete quintic domino chains on every preliminary reference patch. -/
def referenceDominoChain (c : ReferenceGeometry) :
    DominoChain (referencePatch c) (referenceChainLength c) :=
  match c with
  | .bodyDiagonal => bodyDominoChain
  | .interiorCoordinate => bodyDominoChain.piola interiorCoordinateEquiv
      ((congrArg abs interiorCoordinateEquiv_det).trans abs_one)
  | .interiorFaceDiagonal => faceDominoChain
  | .singleRidge => singleRidgeDominoChain
  | .boundaryDiagonal => diagonalDominoChain
  | .boundaryCoordinate => coordinateDominoChain
  | .doubleRidge => ridgeSourceDominoChain.piola ridgeRotationEquiv
      ((congrArg abs ridgeRotationEquiv_det).trans abs_one)

#print axioms referenceDominoChain
end LeanProject.Algebraic
