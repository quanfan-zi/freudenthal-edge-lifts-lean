import LeanProject.QuarticProof.BoundaryPullbackEdges
import LeanProject.QuarticProof.IntegralBoundaryCoordinateMorePullbacks

noncomputable section
open MvPolynomial

namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

theorem coordinateEndpointB_other (a : Fin 3) :
    HasZeroOtherEdgeTraces boundaryCoordinatePatch (coordinateEndpointB a) := by
  intro K i j _ hn t _
  rw [divergenceValue_edge_eq_pullback boundaryCoordinatePatch, coordinateEndpointB_pullback]
  fin_cases a <;> fin_cases K <;> fin_cases i <;> fin_cases j
  all_goals norm_num [IsTargetEdge, boundaryCoordinatePatch, funext_iff,
    Fin.forall_fin_succ, Fin.ext_iff, -Fin.val_eq_zero_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons] at hn
  all_goals norm_num [coordinateEndpointBPullbackData, coordinateCxyz,
    segmentPoint, bodyCapVertices, bodyA, bodyB, ringVertices,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

#print axioms coordinateEndpointB_other

end LeanProject.Quartic.Boundary
