import LeanProject.QuarticProof.BoundaryPullbackEdges
import LeanProject.QuarticProof.IntegralBoundaryCoordinateMorePullbacks
import LeanProject.QuarticProof.IntegralBoundaryCoordinateYPullbacks

noncomputable section
open MvPolynomial

namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

theorem coordinateY_edge_zero (a : Fin 5) (K : Fin 6) (i j : Fin 4) (t : ℝ) :
    divergenceValue (coordinateY a) K
      (segmentPoint (boundaryCoordinatePatch.vertices K i)
        (boundaryCoordinatePatch.vertices K j) t) = 0 := by
  rw [divergenceValue_edge_eq_pullback boundaryCoordinatePatch, coordinateY_pullback]
  fin_cases a <;> fin_cases K
  all_goals norm_num [coordinateYPullbackData, coordinateCxyz,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  all_goals fin_cases i <;> fin_cases j
  all_goals norm_num [segmentPoint, bodyCapVertices, bodyA, bodyB, ringVertices,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

#print axioms coordinateY_edge_zero

end LeanProject.Quartic.Boundary
