import LeanProject.QuarticProof.RidgeMomentData
import LeanProject.QuarticProof.BodyGlobalCoordinates
import LeanProject.QuarticProof.IntegralAffine
import LeanProject.QuarticProof.IntegralBoundaryCoordinateDerivative

noncomputable section
open MvPolynomial
namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

theorem ridgeSource_pullback (i : Fin 4) (K : Fin 8) :
    tetraPullback (bodyCapVertices K) (divergence (ridgeMomentField i) K) =
      ridgeSourcePullbackData i K := by
  fin_cases i <;> fin_cases K
  all_goals norm_num [tetraPullback, tetraCoordinatePolynomial, divergence,
    ridgeMomentField, ridgeSourceVstar, ridgeSourceCommonA,
    ridgeSourceEndpointB0, ridgeSourceEndpointB1,
    bodyFaceA, faceField, bodyLambda_expanded, bodyLambdaExpanded, bodyLocalLambda,
    dirX, dirY, dirZ, bodyCapVertices, bodyA, bodyB, ringVertices,
    Fin.sum_univ_succ, pderiv_mul, pderiv_pow, coordinate_pderiv_two,
    Fin.ext_iff, -Fin.val_eq_zero_iff, MvPolynomial.smul_eq_C_mul,
    Pi.single_apply, ridgeSourcePullbackData, bodyCxyz, map_ofNat,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

#print axioms ridgeSource_pullback
end LeanProject.Quartic.Boundary
