import LeanProject.QuarticProof.BoundaryCoordinateExpanded
import LeanProject.QuarticProof.BoundaryDiagonalTrace

noncomputable section

open scoped BigOperators
open MvPolynomial

namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem coordinateEndpointA_target (i k : Fin 3) (t : ℝ) :
    divergenceValue (coordinateEndpointA i) (Fin.castLE (by decide : 3 ≤ 6) k)
      (segmentPoint boundaryCoordinatePatch.A boundaryCoordinatePatch.B t) =
      if i = k then (1 - t) ^ 2 * t else 0 := by
  fin_cases i
  all_goals fin_cases k
  all_goals norm_num [divergenceValue, divergence, coordinateEndpointA,
    coordinateFaceA, faceField, coordinateLambda_expanded, coordinateLambdaExpanded,
    affinePolynomial, dirX, dirY, dirZ, segmentPoint, boundaryCoordinatePatch,
    Fin.sum_univ_succ, Fin.castLE, Fin.ext_iff, -Fin.val_eq_zero_iff,
    Pi.single_apply, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons, mul_comm]
  all_goals ring

theorem coordinateEndpointB_target (i k : Fin 3) (t : ℝ) :
    divergenceValue (coordinateEndpointB i) (Fin.castLE (by decide : 3 ≤ 6) k)
      (segmentPoint boundaryCoordinatePatch.A boundaryCoordinatePatch.B t) =
      if i = k then (1 - t) * t ^ 2 else 0 := by
  fin_cases i
  all_goals fin_cases k
  all_goals norm_num [divergenceValue, divergence, coordinateEndpointB,
    coordinateFaceB, faceField, coordinateLambda_expanded, coordinateLambdaExpanded,
    affinePolynomial, dirX, dirY, dirZ, segmentPoint, boundaryCoordinatePatch,
    Fin.sum_univ_succ, Fin.castLE, Fin.ext_iff, -Fin.val_eq_zero_iff,
    Pi.single_apply, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons, mul_comm]
  all_goals ring

#print axioms coordinateEndpointA_target
#print axioms coordinateEndpointB_target

end LeanProject.Quartic.Boundary
