import LeanProject.QuarticProof.BodyMomentData
import LeanProject.QuarticProof.BodyGlobalCoordinates
import LeanProject.QuarticProof.IntegralAffine

noncomputable section
open scoped BigOperators
open MvPolynomial
namespace LeanProject.Quartic
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

theorem bodyFan_pullback (i : Fin 4) (K : Fin 8) :
    tetraPullback (bodyCapVertices K) (divergence (bodyPhi i) K) =
      bodyFanPullbackData i K := by
  fin_cases i
  all_goals fin_cases K
  all_goals norm_num [tetraPullback, tetraCoordinatePolynomial, divergence,
    bodyPhi, bodyFaceA, bodyFaceB, faceField, bodyLambda_expanded, bodyLambdaExpanded,
    bodyLocalLambda, dirX, dirY, dirZ, bodyCapVertices, bodyA, bodyB, ringVertices,
    Fin.sum_univ_succ, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
    Fin.ext_iff, -Fin.val_eq_zero_iff, Pi.single_apply, bodyFanPullbackData, bodyCxyz,
    map_ofNat, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

#print axioms bodyFan_pullback

end LeanProject.Quartic
