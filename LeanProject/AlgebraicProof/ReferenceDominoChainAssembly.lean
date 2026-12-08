import LeanProject.AlgebraicProof.ReferenceDominoOrders
import LeanProject.AlgebraicProof.WeightedMomentsBodyGeometry

noncomputable section
open LeanProject.Quartic
open LeanProject.Quartic.Boundary
open LeanProject.Quartic.InteriorFace

namespace LeanProject.Algebraic

def bodyDominoChainOfTransfers
    (D : ∀ i : Fin 6,
      DominoCertificate bodyCapPatch (weightedBodyPlus i) (weightedBodyMinus i)) :
    DominoChain bodyCapPatch 5 where
  order := bodyDominoOrder
  covers := bodyDominoOrder_covers
  transfer := Fin.cases (D 5) (Fin.cases (D 4) (Fin.cases (D 3)
    (Fin.cases (D 2) (Fin.cases (D 1) (fun i => Fin.elim0 i)))))

def faceDominoChainOfTransfers
    (D : ∀ i : Fin 4, DominoCertificate facePatch i (facePrev i)) :
    DominoChain facePatch 3 where
  order := faceDominoOrder
  covers := faceDominoOrder_covers
  transfer := Fin.cases (D 3) (Fin.cases (D 2) (Fin.cases (D 1) (fun i => Fin.elim0 i)))

def diagonalDominoChainOfTransfers (D : DominoCertificate boundaryDiagonalPatch 0 1) :
    DominoChain boundaryDiagonalPatch 1 where
  order := diagonalDominoOrder
  covers := diagonalDominoOrder_covers
  transfer := Fin.cases D (fun i => Fin.elim0 i)

def coordinateDominoChainOfTransfers
    (D : DominoCertificate boundaryCoordinatePatch 0 1)
    (E : DominoCertificate boundaryCoordinatePatch 1 2) :
    DominoChain boundaryCoordinatePatch 2 where
  order := coordinateDominoOrder
  covers := coordinateDominoOrder_covers
  transfer := Fin.cases D (Fin.cases E (fun i => Fin.elim0 i))

def ridgeSourceDominoChainOfTransfers
    (D : DominoCertificate ridgeSourcePatch 3 2)
    (E : DominoCertificate ridgeSourcePatch 2 1) :
    DominoChain ridgeSourcePatch 2 where
  order := ridgeSourceDominoOrder
  covers := ridgeSourceDominoOrder_covers
  transfer := Fin.cases D (Fin.cases E (fun i => Fin.elim0 i))

#print axioms bodyDominoChainOfTransfers
#print axioms faceDominoChainOfTransfers
#print axioms diagonalDominoChainOfTransfers
#print axioms coordinateDominoChainOfTransfers
#print axioms ridgeSourceDominoChainOfTransfers

end LeanProject.Algebraic
