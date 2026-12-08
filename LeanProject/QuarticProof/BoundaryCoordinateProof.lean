import LeanProject.QuarticProof.BoundaryCoordinateAssembly
import LeanProject.QuarticProof.BoundaryCoordinateBEdgeTraces

noncomputable section

namespace LeanProject.Quartic.Boundary

theorem boundaryCoordinateLift_other
    (g : EdgeData (⊤ : Submodule ℝ (Fin 3 → ℝ))) :
    HasZeroOtherEdgeTraces boundaryCoordinatePatch (boundaryCoordinateLift g) :=
  boundaryCoordinateLift_other_of coordinateEndpointB_other g

theorem boundaryCoordinate_proved : BoundaryCoordinateStatement :=
  boundaryCoordinate_of_other coordinateEndpointB_other

#print axioms boundaryCoordinate_proved

end LeanProject.Quartic.Boundary
