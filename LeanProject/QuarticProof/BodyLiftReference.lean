import LeanProject.QuarticProof.BodyLiftPullbackData
import LeanProject.QuarticProof.LocalGeometry

noncomputable section
open MvPolynomial
namespace LeanProject.Quartic

theorem referenceLiftA_shape :
    referenceLiftA = (bodyLocalLambda 0 0)^2 * bodyLocalLambda 0 1 := by
  norm_num [referenceLiftA, bodyCxyz, bodyLocalLambda, map_ofNat]
  ring

theorem referenceLiftB_shape :
    referenceLiftB = bodyLocalLambda 0 0 * (bodyLocalLambda 0 1)^2 := by
  norm_num [referenceLiftB, bodyCxyz, bodyLocalLambda, map_ofNat]
  ring

theorem referenceLiftA_other_edge (t : ℝ) : ∀ i j : Fin 4,
    ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) →
    MvPolynomial.eval (segmentPoint (bodyCapVertices 0 i) (bodyCapVertices 0 j) t)
      referenceLiftA = 0 := by
  norm_num [Fin.forall_fin_succ, referenceLiftA_shape,
    bodyLocalLambda_on_segment, Fin.ext_iff, -Fin.val_eq_zero_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

theorem referenceLiftB_other_edge (t : ℝ) : ∀ i j : Fin 4,
    ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) →
    MvPolynomial.eval (segmentPoint (bodyCapVertices 0 i) (bodyCapVertices 0 j) t)
      referenceLiftB = 0 := by
  norm_num [Fin.forall_fin_succ, referenceLiftB_shape,
    bodyLocalLambda_on_segment, Fin.ext_iff, -Fin.val_eq_zero_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

theorem body_original_endpoints : ∀ K : Fin 8, K.val < 6 →
    bodyCapVertices K 0 = bodyA ∧ bodyCapVertices K 1 = bodyB := by
  norm_num [Fin.forall_fin_succ, bodyCapVertices,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

#print axioms referenceLiftA_other_edge
#print axioms referenceLiftB_other_edge
#print axioms body_original_endpoints
end LeanProject.Quartic


