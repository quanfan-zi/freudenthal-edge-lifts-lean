import LeanProject.QuarticProof.BodyFields

noncomputable section
open scoped BigOperators
open MvPolynomial

namespace LeanProject.Quartic

theorem bodyLocalLambda_reconstruction (K : Fin 8) (j : Fin 3) :
    ∑ i : Fin 4, C (bodyCapVertices K i j) * bodyLocalLambda K i = X j := by
  fin_cases K
  all_goals fin_cases j
  all_goals norm_num [bodyLocalLambda, bodyCapVertices, bodyA, bodyB, ringVertices,
    Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  all_goals try rfl
  all_goals norm_num [map_ofNat]
  all_goals ring
  all_goals rfl

#print axioms bodyLocalLambda_reconstruction

end LeanProject.Quartic
