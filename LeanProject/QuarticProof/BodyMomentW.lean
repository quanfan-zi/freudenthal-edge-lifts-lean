import LeanProject.QuarticProof.BodyMomentData
import LeanProject.QuarticProof.BodyGlobalCoordinates
import LeanProject.QuarticProof.IntegralAffine
import LeanProject.QuarticProof.IntegralBoundaryCoordinateDerivative

noncomputable section
open scoped BigOperators
open MvPolynomial
namespace LeanProject.Quartic
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

theorem bodyW_pullback (K : Fin 8) :
    tetraPullback (bodyCapVertices K) (divergence bodyW K) =
      bodyWPullbackData K := by
  fin_cases K
  all_goals norm_num [tetraPullback, tetraCoordinatePolynomial, divergence,
    bodyW, bodyFaceA, bodyFaceB, faceField, edgeField,
    bodyLambda_expanded, bodyLambdaExpanded, bodyLocalLambda,
    dirX, dirY, dirZ, bodyCapVertices, bodyA, bodyB, ringVertices,
    Fin.sum_univ_succ, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
    Boundary.coordinate_pderiv_two, Fin.ext_iff, -Fin.val_eq_zero_iff,
    MvPolynomial.smul_eq_C_mul, Pi.single_apply, bodyWPullbackData, bodyCxyz, map_ofNat,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

  all_goals ring

#print axioms bodyW_pullback

end LeanProject.Quartic



