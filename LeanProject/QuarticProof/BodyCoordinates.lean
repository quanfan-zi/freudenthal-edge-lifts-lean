import LeanProject.QuarticProof.BodyFields

noncomputable section

open scoped BigOperators
open MvPolynomial

namespace LeanProject.Quartic

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem bodyLocalLambda_at_vertex (K : Fin 8) (i j : Fin 4) :
    MvPolynomial.eval (bodyCapVertices K j) (bodyLocalLambda K i) =
      if i = j then 1 else 0 := by
  fin_cases K
  all_goals fin_cases i
  all_goals fin_cases j
  all_goals norm_num [bodyLocalLambda, bodyCapVertices,
    bodyA, bodyB, ringVertices, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]

#print axioms bodyLocalLambda_at_vertex

end LeanProject.Quartic
