import LeanProject.QuarticProof.LocalGeometry
import LeanProject.QuarticProof.BodyGlobalCoordinates

noncomputable section
open MvPolynomial
open scoped BigOperators

namespace LeanProject.Quartic

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem bodyLambda_eval_agrees_of_nonneg (K L : Fin 8) (a : Fin 9) (x : Point)
    (hK : ∀ i, 0 ≤ MvPolynomial.eval x (bodyLocalLambda K i))
    (hL : ∀ i, 0 ≤ MvPolynomial.eval x (bodyLocalLambda L i)) :
    MvPolynomial.eval x (bodyLambda K a) = MvPolynomial.eval x (bodyLambda L a) := by
  rw [bodyLambda_expanded, bodyLambda_expanded]
  fin_cases K
  all_goals fin_cases L
  all_goals norm_num [← bodyAffineLocal_eq_eval, bodyAffineLocal,
    coordinateAffine_apply, Fin.forall_fin_succ, sub_nonneg,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons] at hK hL
  all_goals fin_cases a
  all_goals norm_num [bodyLambdaExpanded, ← bodyAffineLocal_eq_eval,
    bodyAffineLocal, coordinateAffine_apply,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  all_goals linarith only [hK.1, hK.2.1, hK.2.2.1, hK.2.2.2,
    hL.1, hL.2.1, hL.2.2.1, hL.2.2.2]

theorem bodyLambda_eval_agrees (K L : Fin 8) (a : Fin 9) (x : Point)
    (hK : x ∈ cell bodyCapPatch K) (hL : x ∈ cell bodyCapPatch L) :
    MvPolynomial.eval x (bodyLambda K a) = MvPolynomial.eval x (bodyLambda L a) := by
  exact bodyLambda_eval_agrees_of_nonneg K L a x
    (fun i => body_local_eval_nonneg K i x hK)
    (fun i => body_local_eval_nonneg L i x hL)

#print axioms bodyLambda_eval_agrees

end LeanProject.Quartic

