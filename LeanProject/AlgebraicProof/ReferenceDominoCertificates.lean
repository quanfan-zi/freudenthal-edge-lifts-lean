import LeanProject.AlgebraicProof.DominoFields
import LeanProject.AlgebraicProof.ReferenceDominoNodalData
import LeanProject.AlgebraicProof.ReferenceDominoDiagonalData
import LeanProject.AlgebraicProof.ReferenceDominoSlots
import LeanProject.QuarticProof.BoundaryRidgeFields

noncomputable section
open LeanProject.Quartic
open LeanProject.Quartic.Boundary
open LeanProject.Quartic.InteriorFace

namespace LeanProject.Algebraic

def bodyDominoCertificate (i : Fin 6) :
    DominoCertificate bodyCapPatch (weightedBodyPlus i) (weightedBodyMinus i) :=
  (weightedBodyPair i).dominoCertificate (bodyDominoNodalData i)
    (bodyDominoSingleSlot i) (bodyDominoDirection i)
    (bodyDomino_plus_slot_tangent i) (bodyDomino_minus_slot_tangent i)
    (bodyDomino_flux_nonzero i)

def faceDominoCertificate (i : Fin 4) :
    DominoCertificate facePatch i (facePrev i) :=
  (faceWeightedPair i).dominoCertificate (faceDominoNodalData i) 2
    (faceDominoDirection i) (faceDomino_plus_tangent i) (faceDomino_minus_tangent i)
    (faceDomino_flux_nonzero i)

def diagonalDominoCertificate : DominoCertificate boundaryDiagonalPatch 0 1 :=
  diagonalWeightedPair.dominoCertificate diagonalDominoNodalData 2 dirY
    diagonalDomino_plus_tangent diagonalDomino_minus_tangent diagonalDomino_flux_nonzero

def coordinateDominoCertificate3 : DominoCertificate boundaryCoordinatePatch 0 1 :=
  coordinateWeightedPair3.dominoCertificate coordinateDominoNodalData3 1 dirX
    coordinateDomino3_plus_tangent coordinateDomino3_minus_tangent
    coordinateDomino3_flux_nonzero

def coordinateDominoCertificate4 : DominoCertificate boundaryCoordinatePatch 1 2 :=
  coordinateWeightedPair4.dominoCertificate coordinateDominoNodalData4 0 dirX
    coordinateDomino4_plus_tangent coordinateDomino4_minus_tangent
    coordinateDomino4_flux_nonzero

/-- The ridge source has the same actual tetrahedra as the body patch. -/
def ridgeSourceDominoCertificate (i : Fin 6) :
    DominoCertificate ridgeSourcePatch (weightedBodyPlus i) (weightedBodyMinus i) where
  field := (bodyDominoCertificate i).field
  admissible := (bodyDominoCertificate i).admissible
  edges := (bodyDominoCertificate i).edges
  outside := (bodyDominoCertificate i).outside
  moment := (bodyDominoCertificate i).moment

#print axioms bodyDominoCertificate
#print axioms faceDominoCertificate
#print axioms diagonalDominoCertificate
#print axioms coordinateDominoCertificate3
#print axioms coordinateDominoCertificate4
#print axioms ridgeSourceDominoCertificate

end LeanProject.Algebraic
