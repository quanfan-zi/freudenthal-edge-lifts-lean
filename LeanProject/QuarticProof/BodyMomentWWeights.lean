import LeanProject.QuarticProof.BodyMomentWeights

noncomputable section
namespace LeanProject.Quartic
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem bodyWPullbackData_weight : ∀ K : Fin 8,
    polynomialMomentFormula (bodyWPullbackData K) = bodyWMomentData K / 360 := by
  norm_num only [Fin.forall_fin_succ, Fin.forall_fin_zero,
    bodyWPullbackData, bodyWMomentData, bodyCxyz,
    map_add, map_zero, polynomialMomentFormula_Cxyz,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, body_cons_val_six, body_cons_val_seven, body_cons_val_eight,
    Matrix.head_cons, Matrix.tail_cons]

  decide

#print axioms bodyWPullbackData_weight

end LeanProject.Quartic

