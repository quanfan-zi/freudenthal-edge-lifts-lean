import LeanProject.QuarticProof.BodyFields

noncomputable section

open scoped BigOperators
open MvPolynomial

namespace LeanProject.Quartic

set_option maxRecDepth 10000

theorem bodyLocalLambda_sum (K : Fin 8) :
    ∑ i : Fin 4, bodyLocalLambda K i = 1 := by
  fin_cases K
  all_goals simp [bodyLocalLambda, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  ring

#print axioms bodyLocalLambda_sum

end LeanProject.Quartic
