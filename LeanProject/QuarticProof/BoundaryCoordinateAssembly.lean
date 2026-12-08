import LeanProject.QuarticProof.BoundaryCoordinateOperators
import LeanProject.QuarticProof.BoundaryCoordinateMoments
import LeanProject.QuarticProof.BoundaryCoordinateRepairTraces
import LeanProject.QuarticProof.BoundaryCoordinateLiftTraces
import LeanProject.QuarticProof.BoundaryCoordinateLiftSupport
import LeanProject.QuarticProof.BoundaryCoordinateEdgeTraces

noncomputable section
open scoped BigOperators

namespace LeanProject.Quartic.Boundary

theorem boundaryCoordinateLift_other_of
    (hB : ∀ i, HasZeroOtherEdgeTraces boundaryCoordinatePatch (coordinateEndpointB i))
    (g : EdgeData (⊤ : Submodule ℝ (Fin 3 → ℝ))) :
    HasZeroOtherEdgeTraces boundaryCoordinatePatch (boundaryCoordinateLift g) :=
  (boundaryCoordinateLift_apply g).symm ▸
    (otherEdgeZeroSubmodule boundaryCoordinatePatch).sum_mem (fun i _ =>
      (otherEdgeZeroSubmodule boundaryCoordinatePatch).add_mem
        ((otherEdgeZeroSubmodule boundaryCoordinatePatch).smul_mem (coordinateCoeffA i g)
          (coordinateEndpointA_other i))
        ((otherEdgeZeroSubmodule boundaryCoordinatePatch).smul_mem (coordinateCoeffB i g) (hB i)))

theorem boundaryCoordinate_of_other
    (hB : ∀ i, HasZeroOtherEdgeTraces boundaryCoordinatePatch (coordinateEndpointB i)) :
    BoundaryCoordinateStatement :=
  ⟨boundaryCoordinateLift, boundaryCoordinateRepair,
    (fun g => ⟨boundaryCoordinateLift_admissible g, boundaryCoordinateLift_support g,
      boundaryCoordinateLift_target g, boundaryCoordinateLift_other_of hB g⟩),
    (fun g => ⟨boundaryCoordinateRepair_admissible g,
      boundaryCoordinateRepair_all_edges g, boundaryCoordinateRepair_moments g⟩)⟩

end LeanProject.Quartic.Boundary
