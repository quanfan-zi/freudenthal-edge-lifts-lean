import LeanProject.AlgebraicProof.ReferenceDominoCertificates
import LeanProject.AlgebraicProof.ReferenceDominoChainAssembly

noncomputable section
open LeanProject.Quartic
open LeanProject.Quartic.Boundary
open LeanProject.Quartic.InteriorFace

namespace LeanProject.Algebraic

def bodyDominoChain : DominoChain bodyCapPatch 5 :=
  bodyDominoChainOfTransfers bodyDominoCertificate

def faceDominoChain : DominoChain facePatch 3 :=
  faceDominoChainOfTransfers faceDominoCertificate

def diagonalDominoChain : DominoChain boundaryDiagonalPatch 1 :=
  diagonalDominoChainOfTransfers diagonalDominoCertificate

def coordinateDominoChain : DominoChain boundaryCoordinatePatch 2 :=
  coordinateDominoChainOfTransfers coordinateDominoCertificate3 coordinateDominoCertificate4

def ridgeSourceDominoChain : DominoChain ridgeSourcePatch 2 :=
  ridgeSourceDominoChainOfTransfers (ridgeSourceDominoCertificate 3) (ridgeSourceDominoCertificate 2)

#print axioms bodyDominoChain
#print axioms faceDominoChain
#print axioms diagonalDominoChain
#print axioms coordinateDominoChain
#print axioms ridgeSourceDominoChain

end LeanProject.Algebraic
