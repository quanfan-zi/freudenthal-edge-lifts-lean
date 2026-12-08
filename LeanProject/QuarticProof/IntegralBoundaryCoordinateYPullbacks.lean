import LeanProject.QuarticProof.IntegralBoundaryCoordinatePullbacks

noncomputable section
open MvPolynomial
namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem coordinateY_pullback : ∀ i K,
    tetraPullback (boundaryCoordinatePatch.vertices K) (divergence (coordinateY i) K) =
      coordinateYPullbackData i K := by
  intro i K
  fin_cases i <;> fin_cases K
  all_goals norm_num [tetraPullback, tetraCoordinatePolynomial,
    divergence, coordinateY, coordinateFaceA, coordinateFaceB, faceField, edgeField,
    coordinateLambda_expanded, coordinateLambdaExpanded, affinePolynomial,
    dirX, dirY, dirZ, boundaryCoordinatePatch, coordinateYPullbackData, coordinateCxyz,
    Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, body_cons_val_five, body_cons_val_six, body_cons_val_seven,
    Matrix.head_cons, Matrix.tail_cons, Pi.single_apply,
    Fin.ext_iff, -Fin.val_eq_zero_iff, map_ofNat, two_smul,
    MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, coordinate_pderiv_two]
  all_goals ring

#print axioms coordinateY_pullback

end LeanProject.Quartic.Boundary
