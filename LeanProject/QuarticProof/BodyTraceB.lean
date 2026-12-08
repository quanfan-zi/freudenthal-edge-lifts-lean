import LeanProject.QuarticProof.BodyFields

noncomputable section
open scoped BigOperators
open MvPolynomial
namespace LeanProject.Quartic
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

theorem bodyEndpointB_target (i k : Fin 6) (t : ℝ) :
    divergenceValue (bodyEndpointB i) (Fin.castLE (by decide : 6 ≤ 8) k)
      (segmentPoint bodyA bodyB t) =
      if i = k then (1-t)*t^2 else 0 := by
  fin_cases i
  all_goals fin_cases k
  all_goals norm_num [divergenceValue, divergence, bodyEndpointB, bodyFaceB,
    faceField, bodyLambda, bodyVertexIds, bodyLocalLambda, dirX, dirY, dirZ,
    segmentPoint, bodyA, bodyB, Fin.sum_univ_succ, Fin.castLE, Fin.ext_iff,
    -Fin.val_eq_zero_iff, Pi.single_apply,
    MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

#print axioms bodyEndpointB_target

end LeanProject.Quartic
