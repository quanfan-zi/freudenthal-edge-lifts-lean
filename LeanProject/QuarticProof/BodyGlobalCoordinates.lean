import LeanProject.QuarticProof.BodyFields

noncomputable section
open scoped BigOperators
open MvPolynomial
namespace LeanProject.Quartic

def bodyLambdaExpanded : Fin 8 → Fin 9 → Poly :=
  ![![bodyLocalLambda 0 0, bodyLocalLambda 0 1, bodyLocalLambda 0 2, bodyLocalLambda 0 3,
      0,0,0,0,0],
    ![bodyLocalLambda 1 0, bodyLocalLambda 1 1, 0, bodyLocalLambda 1 2,
      bodyLocalLambda 1 3, 0,0,0,0],
    ![bodyLocalLambda 2 0, bodyLocalLambda 2 1, 0,0, bodyLocalLambda 2 2,
      bodyLocalLambda 2 3, 0,0,0],
    ![bodyLocalLambda 3 0, bodyLocalLambda 3 1, 0,0,0, bodyLocalLambda 3 2,
      bodyLocalLambda 3 3, 0,0],
    ![bodyLocalLambda 4 0, bodyLocalLambda 4 1, 0,0,0,0, bodyLocalLambda 4 2,
      bodyLocalLambda 4 3, 0],
    ![bodyLocalLambda 5 0, bodyLocalLambda 5 1, bodyLocalLambda 5 3, 0,0,0,0,
      bodyLocalLambda 5 2, 0],
    ![0, bodyLocalLambda 6 2, 0,0,0,0, bodyLocalLambda 6 0,
      bodyLocalLambda 6 1, bodyLocalLambda 6 3],
    ![0, bodyLocalLambda 7 1, 0,0,0, bodyLocalLambda 7 3,
      bodyLocalLambda 7 0, 0, bodyLocalLambda 7 2]]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem bodyLambda_expanded : ∀ (K : Fin 8) (a : Fin 9),
    bodyLambda K a = bodyLambdaExpanded K a := by
  norm_num [Fin.forall_fin_succ, bodyLambda, bodyLambdaExpanded, bodyVertexIds,
    Fin.sum_univ_succ, Fin.ext_iff, -Fin.val_eq_zero_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  repeat' constructor

#print axioms bodyLambda_expanded

end LeanProject.Quartic
