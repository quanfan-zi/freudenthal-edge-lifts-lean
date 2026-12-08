import LeanProject.QuarticProof.BodyLiftPullbackData
import LeanProject.QuarticProof.BodyGlobalCoordinates
import LeanProject.QuarticProof.IntegralAffine

noncomputable section
open MvPolynomial
open scoped BigOperators
namespace LeanProject.Quartic
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

theorem bodyEndpointB_pullback (i : Fin 6) (K : Fin 8) :
    tetraPullback (bodyCapVertices K) (divergence (bodyEndpointB i) K) =
      bodyLiftBPullbackData i K := by
  fin_cases i, K
  all_goals norm_num [tetraPullback, tetraCoordinatePolynomial, divergence,
    bodyEndpointB, bodyFaceB, faceField,
    bodyLambda_expanded, bodyLambdaExpanded, bodyLocalLambda,
    dirX, dirY, dirZ, bodyCapVertices, bodyA, bodyB, ringVertices,
    Fin.sum_univ_succ, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
    Fin.ext_iff, -Fin.val_eq_zero_iff, Pi.single_apply,
    bodyLiftBPullbackData, referenceLiftB, referenceBubble,
    bodyLiftBBubble2, bodyLiftBBubble3, bodyCxyz,
    MvPolynomial.smul_eq_C_mul, map_ofNat,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]



  all_goals ring

#print axioms bodyEndpointB_pullback

end LeanProject.Quartic




