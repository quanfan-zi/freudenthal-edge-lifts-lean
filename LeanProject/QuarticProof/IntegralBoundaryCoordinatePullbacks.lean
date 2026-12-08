import LeanProject.QuarticProof.IntegralBoundaryCoordinateData
import LeanProject.QuarticProof.IntegralBoundaryCoordinateDerivative
import LeanProject.QuarticProof.BoundaryCoordinateExpanded
import LeanProject.QuarticProof.IntegralAffine

noncomputable section
open MvPolynomial
namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem boundaryCoordinate_abs_det :
    ∀ K : Fin 6,
      |LinearMap.det (tetraAffine (boundaryCoordinatePatch.vertices K)).linear| = 1 := by
  norm_num [Fin.forall_fin_succ, ← LinearMap.det_toMatrix', tetraAffine,
    LinearMap.toMatrix'_apply, Matrix.det_fin_three, boundaryCoordinatePatch,
    smul_eq_mul, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, body_cons_val_five,
    Matrix.head_cons, Matrix.tail_cons, Pi.single_apply, Fin.ext_iff]

theorem coordinateEndpointA_pullback : ∀ i K,
    tetraPullback (boundaryCoordinatePatch.vertices K) (divergence (coordinateEndpointA i) K) =
      coordinateEndpointAPullbackData i K := by
  intro i K
  fin_cases i <;> fin_cases K
  all_goals norm_num [tetraPullback, tetraCoordinatePolynomial,
    divergence, coordinateEndpointA, coordinateFaceA, faceField,
    coordinateLambda_expanded, coordinateLambdaExpanded, affinePolynomial,
    dirX, dirY, dirZ, boundaryCoordinatePatch, coordinateEndpointAPullbackData, coordinateCxyz,
    Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, body_cons_val_five, body_cons_val_six, body_cons_val_seven,
    Matrix.head_cons, Matrix.tail_cons, Pi.single_apply,
    Fin.ext_iff, -Fin.val_eq_zero_iff, map_ofNat,
    MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, coordinate_pderiv_two]
  all_goals ring

#print axioms boundaryCoordinate_abs_det
#print axioms coordinateEndpointA_pullback

end LeanProject.Quartic.Boundary
