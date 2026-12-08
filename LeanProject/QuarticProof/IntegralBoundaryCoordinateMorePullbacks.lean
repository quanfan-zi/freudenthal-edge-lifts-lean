import LeanProject.QuarticProof.IntegralBoundaryCoordinatePullbacks

noncomputable section
open MvPolynomial
namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem coordinateEndpointB_pullback : ∀ i K,
    tetraPullback (boundaryCoordinatePatch.vertices K) (divergence (coordinateEndpointB i) K) =
      coordinateEndpointBPullbackData i K := by
  intro i K
  fin_cases i <;> fin_cases K
  all_goals norm_num [tetraPullback, tetraCoordinatePolynomial,
    divergence, coordinateEndpointB, coordinateFaceB, faceField,
    coordinateLambda_expanded, coordinateLambdaExpanded, affinePolynomial,
    dirX, dirY, dirZ, boundaryCoordinatePatch, coordinateEndpointBPullbackData, coordinateCxyz,
    Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, body_cons_val_five, body_cons_val_six, body_cons_val_seven,
    Matrix.head_cons, Matrix.tail_cons, Pi.single_apply,
    Fin.ext_iff, -Fin.val_eq_zero_iff, map_ofNat,
    MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, coordinate_pderiv_two]
  all_goals ring

#print axioms coordinateEndpointB_pullback

end LeanProject.Quartic.Boundary
