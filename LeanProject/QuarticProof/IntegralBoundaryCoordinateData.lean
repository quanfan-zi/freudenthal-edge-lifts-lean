import LeanProject.QuarticProof.BoundaryCoordinateFields

noncomputable section
open MvPolynomial
namespace LeanProject.Quartic.Boundary

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def coordinateCxyz (r : ℝ) (a b c : ℕ) : Poly :=
  C r * X 0 ^ a * X 1 ^ b * X 2 ^ c

def coordinateEndpointAPullbackData : Fin 3 → Fin 6 → Poly :=
  ![![(coordinateCxyz (-1 : ℝ) 0 2 1 + coordinateCxyz (1 : ℝ) 0 3 0 + coordinateCxyz (2 : ℝ) 1 1 1 + coordinateCxyz (-2 : ℝ) 1 2 0 + coordinateCxyz (-1 : ℝ) 2 0 1 + coordinateCxyz (1 : ℝ) 2 1 0),
      (coordinateCxyz (-2 : ℝ) 0 1 1 + coordinateCxyz (2 : ℝ) 0 2 0 + coordinateCxyz (2 : ℝ) 1 0 1 + coordinateCxyz (-2 : ℝ) 1 1 0 + coordinateCxyz (2 : ℝ) 1 1 1 + coordinateCxyz (-2 : ℝ) 1 2 0 + coordinateCxyz (-2 : ℝ) 2 0 1 + coordinateCxyz (2 : ℝ) 2 1 0),
      0,
      0,
      0,
      0],
    ![(coordinateCxyz (-2 : ℝ) 0 1 2 + coordinateCxyz (2 : ℝ) 0 2 1 + coordinateCxyz (2 : ℝ) 1 0 2 + coordinateCxyz (-2 : ℝ) 1 1 1),
      (coordinateCxyz (-1 : ℝ) 0 0 1 + coordinateCxyz (1 : ℝ) 0 1 0 + coordinateCxyz (2 : ℝ) 1 0 1 + coordinateCxyz (-2 : ℝ) 1 1 0 + coordinateCxyz (-1 : ℝ) 2 0 1 + coordinateCxyz (1 : ℝ) 2 1 0),
      0,
      0,
      0,
      0],
    ![(coordinateCxyz (2 : ℝ) 0 1 2 + coordinateCxyz (-2 : ℝ) 0 2 1 + coordinateCxyz (-2 : ℝ) 1 0 2 + coordinateCxyz (2 : ℝ) 1 1 1),
      (coordinateCxyz (2 : ℝ) 0 0 2 + coordinateCxyz (-2 : ℝ) 0 1 1 + coordinateCxyz (-2 : ℝ) 1 0 2 + coordinateCxyz (2 : ℝ) 1 1 1),
      (coordinateCxyz (-1 : ℝ) 0 0 1 + coordinateCxyz (2 : ℝ) 0 0 2 + coordinateCxyz (1 : ℝ) 0 1 0 + coordinateCxyz (-2 : ℝ) 0 1 1 + coordinateCxyz (2 : ℝ) 1 0 1 + coordinateCxyz (-2 : ℝ) 1 0 2 + coordinateCxyz (-2 : ℝ) 1 1 0 + coordinateCxyz (2 : ℝ) 1 1 1 + coordinateCxyz (-1 : ℝ) 2 0 1 + coordinateCxyz (1 : ℝ) 2 1 0),
      0,
      0,
      0]]

def coordinateEndpointBPullbackData : Fin 3 → Fin 6 → Poly :=
  ![![(coordinateCxyz (-3 : ℝ) 0 1 2 + coordinateCxyz (4 : ℝ) 0 2 1 + coordinateCxyz (-1 : ℝ) 0 3 0 + coordinateCxyz (3 : ℝ) 1 0 2 + coordinateCxyz (-4 : ℝ) 1 1 1 + coordinateCxyz (1 : ℝ) 1 2 0),
      (coordinateCxyz (-2 : ℝ) 0 1 1 + coordinateCxyz (2 : ℝ) 0 2 0 + coordinateCxyz (2 : ℝ) 1 0 1 + coordinateCxyz (-2 : ℝ) 1 1 0 + coordinateCxyz (2 : ℝ) 1 1 1 + coordinateCxyz (-2 : ℝ) 1 2 0 + coordinateCxyz (-2 : ℝ) 2 0 1 + coordinateCxyz (2 : ℝ) 2 1 0),
      (coordinateCxyz (-2 : ℝ) 0 0 2 + coordinateCxyz (2 : ℝ) 0 1 1 + coordinateCxyz (2 : ℝ) 1 0 2 + coordinateCxyz (-2 : ℝ) 1 1 1),
      0,
      0,
      0],
    ![0,
      (coordinateCxyz (1 : ℝ) 0 0 2 + coordinateCxyz (-2 : ℝ) 0 1 1 + coordinateCxyz (1 : ℝ) 0 2 0 + coordinateCxyz (-1 : ℝ) 1 0 2 + coordinateCxyz (2 : ℝ) 1 1 1 + coordinateCxyz (-1 : ℝ) 1 2 0),
      (coordinateCxyz (2 : ℝ) 0 0 2 + coordinateCxyz (-2 : ℝ) 0 1 1 + coordinateCxyz (-2 : ℝ) 1 0 2 + coordinateCxyz (2 : ℝ) 1 1 1),
      0,
      0,
      0],
    ![0,
      (coordinateCxyz (2 : ℝ) 0 0 2 + coordinateCxyz (-2 : ℝ) 0 1 1 + coordinateCxyz (-2 : ℝ) 1 0 2 + coordinateCxyz (2 : ℝ) 1 1 1),
      (coordinateCxyz (1 : ℝ) 0 0 2 + coordinateCxyz (-2 : ℝ) 0 1 1 + coordinateCxyz (1 : ℝ) 0 2 0 + coordinateCxyz (-1 : ℝ) 1 0 2 + coordinateCxyz (2 : ℝ) 1 1 1 + coordinateCxyz (-1 : ℝ) 1 2 0),
      0,
      0,
      0]]

def coordinateYPullbackData : Fin 5 → Fin 6 → Poly :=
  ![![(coordinateCxyz (-4 : ℝ) 0 1 1 + coordinateCxyz (4 : ℝ) 1 0 1 + coordinateCxyz (4 : ℝ) 1 1 1 + coordinateCxyz (-4 : ℝ) 2 0 1),
      (coordinateCxyz (4 : ℝ) 0 1 1 + coordinateCxyz (-4 : ℝ) 1 0 1 + coordinateCxyz (-4 : ℝ) 1 1 1 + coordinateCxyz (4 : ℝ) 2 0 1),
      0,
      (coordinateCxyz (4 : ℝ) 0 1 1 + coordinateCxyz (-4 : ℝ) 0 2 0 + coordinateCxyz (-4 : ℝ) 1 0 1 + coordinateCxyz (4 : ℝ) 1 1 0 + coordinateCxyz (-4 : ℝ) 1 1 1 + coordinateCxyz (4 : ℝ) 1 2 0 + coordinateCxyz (4 : ℝ) 2 0 1 + coordinateCxyz (-4 : ℝ) 2 1 0),
      0,
      (coordinateCxyz (-4 : ℝ) 0 1 1 + coordinateCxyz (4 : ℝ) 0 2 0 + coordinateCxyz (4 : ℝ) 1 0 1 + coordinateCxyz (-4 : ℝ) 1 1 0 + coordinateCxyz (4 : ℝ) 1 1 1 + coordinateCxyz (-4 : ℝ) 1 2 0 + coordinateCxyz (-4 : ℝ) 2 0 1 + coordinateCxyz (4 : ℝ) 2 1 0)],
    ![(coordinateCxyz (-4 : ℝ) 0 1 2 + coordinateCxyz (4 : ℝ) 0 2 1 + coordinateCxyz (4 : ℝ) 1 0 2 + coordinateCxyz (-4 : ℝ) 1 1 1),
      (coordinateCxyz (-4 : ℝ) 0 1 1 + coordinateCxyz (4 : ℝ) 0 2 0 + coordinateCxyz (4 : ℝ) 1 0 1 + coordinateCxyz (-4 : ℝ) 1 1 0 + coordinateCxyz (4 : ℝ) 1 1 1 + coordinateCxyz (-4 : ℝ) 1 2 0 + coordinateCxyz (-4 : ℝ) 2 0 1 + coordinateCxyz (4 : ℝ) 2 1 0),
      0,
      (coordinateCxyz (4 : ℝ) 0 1 2 + coordinateCxyz (-4 : ℝ) 0 2 1 + coordinateCxyz (-4 : ℝ) 1 0 2 + coordinateCxyz (4 : ℝ) 1 1 1),
      0,
      (coordinateCxyz (-4 : ℝ) 0 0 2 + coordinateCxyz (4 : ℝ) 0 1 1 + coordinateCxyz (4 : ℝ) 1 0 2 + coordinateCxyz (-4 : ℝ) 1 1 1)],
    ![(coordinateCxyz (2 : ℝ) 0 0 2 + coordinateCxyz (-2 : ℝ) 0 1 1 + coordinateCxyz (-2 : ℝ) 1 0 2 + coordinateCxyz (2 : ℝ) 1 1 1),
      (coordinateCxyz (2 : ℝ) 0 1 1 + coordinateCxyz (-2 : ℝ) 0 2 0 + coordinateCxyz (-2 : ℝ) 1 0 1 + coordinateCxyz (2 : ℝ) 1 1 0 + coordinateCxyz (-2 : ℝ) 1 1 1 + coordinateCxyz (2 : ℝ) 1 2 0 + coordinateCxyz (2 : ℝ) 2 0 1 + coordinateCxyz (-2 : ℝ) 2 1 0),
      0,
      (coordinateCxyz (2 : ℝ) 0 1 1 + coordinateCxyz (-2 : ℝ) 0 2 0 + coordinateCxyz (-2 : ℝ) 1 0 1 + coordinateCxyz (2 : ℝ) 1 1 0 + coordinateCxyz (-2 : ℝ) 1 1 1 + coordinateCxyz (2 : ℝ) 1 2 0 + coordinateCxyz (2 : ℝ) 2 0 1 + coordinateCxyz (-2 : ℝ) 2 1 0),
      (coordinateCxyz (2 : ℝ) 0 1 1 + coordinateCxyz (-2 : ℝ) 1 0 1 + coordinateCxyz (-2 : ℝ) 1 1 1 + coordinateCxyz (2 : ℝ) 2 0 1),
      0],
    ![0,
      0,
      (coordinateCxyz (2 : ℝ) 0 0 2 + coordinateCxyz (-2 : ℝ) 0 1 1 + coordinateCxyz (-2 : ℝ) 1 0 2 + coordinateCxyz (2 : ℝ) 1 1 1),
      0,
      (coordinateCxyz (-2 : ℝ) 0 1 1 + coordinateCxyz (2 : ℝ) 1 0 1 + coordinateCxyz (2 : ℝ) 1 1 1 + coordinateCxyz (-2 : ℝ) 2 0 1),
      0],
    ![(coordinateCxyz (2 : ℝ) 0 1 2 + coordinateCxyz (-2 : ℝ) 0 2 1 + coordinateCxyz (-2 : ℝ) 1 0 2 + coordinateCxyz (2 : ℝ) 1 1 1),
      (coordinateCxyz (2 : ℝ) 0 0 2 + coordinateCxyz (-2 : ℝ) 0 1 1 + coordinateCxyz (-2 : ℝ) 1 0 2 + coordinateCxyz (2 : ℝ) 1 1 1),
      (coordinateCxyz (2 : ℝ) 0 0 2 + coordinateCxyz (-2 : ℝ) 0 1 1 + coordinateCxyz (-2 : ℝ) 1 0 2 + coordinateCxyz (2 : ℝ) 1 1 1),
      0,
      0,
      (coordinateCxyz (2 : ℝ) 0 1 1 + coordinateCxyz (-2 : ℝ) 0 2 0 + coordinateCxyz (-2 : ℝ) 1 0 1 + coordinateCxyz (2 : ℝ) 1 1 0 + coordinateCxyz (-2 : ℝ) 1 1 1 + coordinateCxyz (2 : ℝ) 1 2 0 + coordinateCxyz (2 : ℝ) 2 0 1 + coordinateCxyz (-2 : ℝ) 2 1 0)]]

end LeanProject.Quartic.Boundary

