import LeanProject.QuarticProof.BoundaryCoordinateCachedTraces
import LeanProject.QuarticProof.BodyTraceLinear

noncomputable section

namespace LeanProject.Quartic.Boundary

theorem coordinateY_all_edges (a : Fin 5) :
    HasZeroAllEdgeTraces boundaryCoordinatePatch (coordinateY a) :=
  fun K i j _ t _ => coordinateY_edge_zero a K i j t

theorem coordinateCloserA_all_edges :
    HasZeroAllEdgeTraces boundaryCoordinatePatch coordinateCloserA :=
  let Z := allEdgeZeroSubmodule boundaryCoordinatePatch
  Z.add_mem
    (Z.sub_mem
      (Z.sub_mem (Z.smul_mem (1/6) (coordinateY_all_edges 0))
        (Z.smul_mem (1/3) (coordinateY_all_edges 2)))
      (Z.smul_mem (1/3) (coordinateY_all_edges 3)))
    (Z.smul_mem (1/3) (coordinateY_all_edges 4))

theorem coordinateCloserB_all_edges :
    HasZeroAllEdgeTraces boundaryCoordinatePatch coordinateCloserB :=
  let Z := allEdgeZeroSubmodule boundaryCoordinatePatch
  Z.add_mem
    (Z.add_mem
      (Z.add_mem
        (Z.sub_mem (Z.smul_mem (-1/12) (coordinateY_all_edges 0))
          (Z.smul_mem (1/4) (coordinateY_all_edges 1)))
        (Z.smul_mem (2/3) (coordinateY_all_edges 2)))
      (Z.smul_mem (2/3) (coordinateY_all_edges 3)))
    (Z.smul_mem (1/3) (coordinateY_all_edges 4))

theorem boundaryCoordinateRepair_all_edges
    (g : EdgeData (⊤ : Submodule ℝ (Fin 3 → ℝ))) :
    HasZeroAllEdgeTraces boundaryCoordinatePatch (boundaryCoordinateRepair g) :=
  let Z := allEdgeZeroSubmodule boundaryCoordinatePatch
  Z.add_mem
    (Z.smul_mem ((coordinateCoeffA 0 - coordinateCoeffA 1 + coordinateCoeffA 2) g)
      coordinateCloserA_all_edges)
    (Z.smul_mem ((-coordinateCoeffB 0 + coordinateCoeffB 1 - coordinateCoeffB 2) g)
      coordinateCloserB_all_edges)

#print axioms boundaryCoordinateRepair_all_edges

end LeanProject.Quartic.Boundary
