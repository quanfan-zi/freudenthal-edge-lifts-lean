import LeanProject.QuarticProof.BoundaryRidgeFields
import LeanProject.QuarticProof.BodyMomentData

noncomputable section
namespace LeanProject.Quartic.Boundary

def ridgeMomentField : Fin 4 → Field 8 :=
  ![ridgeSourceVstar, ridgeSourceCommonA, ridgeSourceEndpointB0, ridgeSourceEndpointB1]

def ridgeSourcePullbackData : Fin 4 → Fin 8 → Poly :=
  ![![(0),
      (bodyCxyz (2) 0 0 2 + bodyCxyz (-2) 0 1 1 + bodyCxyz (-2) 1 0 2 + bodyCxyz (2) 1 1 1),
      (bodyCxyz (-1) 0 1 0 + bodyCxyz (2) 0 1 1 + bodyCxyz (1) 1 0 0 + bodyCxyz (-2) 1 0 1 + bodyCxyz (2) 1 1 0 + bodyCxyz (-2) 1 1 1 + bodyCxyz (-2) 2 0 0 + bodyCxyz (2) 2 0 1 + bodyCxyz (-1) 2 1 0 + bodyCxyz (1) 3 0 0),
      (bodyCxyz (-2) 0 1 1 + bodyCxyz (2) 1 0 1 + bodyCxyz (2) 1 1 1 + bodyCxyz (-2) 2 0 1),
      (0),
      (0),
      (0),
      (0)],
    ![(0),
      (bodyCxyz (-1) 0 0 1 + bodyCxyz (2) 0 0 2 + bodyCxyz (1) 0 1 0 + bodyCxyz (-2) 0 1 1 + bodyCxyz (2) 1 0 1 + bodyCxyz (-2) 1 0 2 + bodyCxyz (-2) 1 1 0 + bodyCxyz (2) 1 1 1 + bodyCxyz (-1) 2 0 1 + bodyCxyz (1) 2 1 0),
      (bodyCxyz (-1) 0 1 0 + bodyCxyz (2) 0 1 1 + bodyCxyz (1) 1 0 0 + bodyCxyz (-2) 1 0 1 + bodyCxyz (2) 1 1 0 + bodyCxyz (-2) 1 1 1 + bodyCxyz (-2) 2 0 0 + bodyCxyz (2) 2 0 1 + bodyCxyz (-1) 2 1 0 + bodyCxyz (1) 3 0 0),
      (0),
      (0),
      (0),
      (0),
      (0)],
    ![(0),
      (bodyCxyz (2) 0 0 2 + bodyCxyz (-2) 0 1 1 + bodyCxyz (-2) 1 0 2 + bodyCxyz (2) 1 1 1),
      (bodyCxyz (1) 0 2 0 + bodyCxyz (-2) 1 1 0 + bodyCxyz (-1) 1 2 0 + bodyCxyz (1) 2 0 0 + bodyCxyz (2) 2 1 0 + bodyCxyz (-1) 3 0 0),
      (0),
      (0),
      (0),
      (0),
      (0)],
    ![(0),
      (bodyCxyz (1) 0 0 2 + bodyCxyz (-2) 0 1 1 + bodyCxyz (1) 0 2 0 + bodyCxyz (-1) 1 0 2 + bodyCxyz (2) 1 1 1 + bodyCxyz (-1) 1 2 0),
      (bodyCxyz (2) 0 1 1 + bodyCxyz (-2) 1 0 1 + bodyCxyz (-2) 1 1 1 + bodyCxyz (2) 2 0 1),
      (0),
      (0),
      (0),
      (0),
      (0)]]

def ridgeSourceMomentData : Fin 4 → Fin 8 → ℝ :=
  ![![0,-1,0,1,0,0,0,0], ![0,0,0,0,0,0,0,0],
    ![0,-1,1,0,0,0,0,0], ![0,1,-1,0,0,0,0,0]]

end LeanProject.Quartic.Boundary
