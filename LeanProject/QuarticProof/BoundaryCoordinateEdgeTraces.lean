import LeanProject.QuarticProof.BoundaryCoordinateTrace
import LeanProject.QuarticProof.IntegralBoundaryCoordinateDerivative

noncomputable section
open MvPolynomial
open scoped BigOperators

namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

theorem coordinateEndpointA_other (a : Fin 3) :
    HasZeroOtherEdgeTraces boundaryCoordinatePatch (coordinateEndpointA a) := by
  intro K i j hij hn t ht
  fin_cases a
  all_goals fin_cases K
  all_goals fin_cases i
  all_goals fin_cases j
  all_goals norm_num [Fin.ext_iff, -Fin.val_eq_zero_iff] at hij
  all_goals norm_num [IsTargetEdge, boundaryCoordinatePatch, funext_iff,
    Fin.forall_fin_succ, Fin.ext_iff, -Fin.val_eq_zero_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons] at hn
  all_goals norm_num [divergenceValue, divergence, coordinateEndpointA,
    coordinateFaceA, faceField, coordinateLambda_expanded, coordinateLambdaExpanded,
    affinePolynomial, dirX, dirY, dirZ, segmentPoint, boundaryCoordinatePatch,
    Fin.sum_univ_succ, Fin.ext_iff, -Fin.val_eq_zero_iff, Pi.single_apply,
    MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, coordinate_pderiv_two,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  all_goals first
    | ring
    | (left; ring)
    | (right; ring)
    | (right; left; ring)
    | (right; right; ring)
  all_goals simp

#print axioms coordinateEndpointA_other

end LeanProject.Quartic.Boundary
