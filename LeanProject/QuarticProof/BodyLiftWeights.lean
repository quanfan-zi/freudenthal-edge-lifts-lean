import LeanProject.QuarticProof.BodyLiftPullbackData
import LeanProject.QuarticProof.BodyBubbleShape

noncomputable section
namespace LeanProject.Quartic

theorem referenceLiftA_weight : polynomialMomentFormula referenceLiftA = 1 / 360 := by
  norm_num only [referenceLiftA, bodyCxyz, map_add, polynomialMomentFormula_Cxyz]

theorem referenceLiftB_weight : polynomialMomentFormula referenceLiftB = 1 / 360 := by
  norm_num only [referenceLiftB, bodyCxyz, map_add, polynomialMomentFormula_Cxyz]

theorem referenceBubble_two_weight : polynomialMomentFormula (referenceBubble 2) = 1 / 720 := by
  have h := bodyFanPullbackData_weight 0 1
  rw [bodyFan_data_is_bubble, map_smul] at h
  norm_num [bodyFanMomentData, bodyFanBubbleIndex, smul_eq_mul,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons] at h
  linarith

theorem referenceBubble_three_weight : polynomialMomentFormula (referenceBubble 3) = 1 / 720 := by
  have h := bodyFanPullbackData_weight 0 3
  rw [bodyFan_data_is_bubble, map_smul] at h
  norm_num [bodyFanMomentData, bodyFanBubbleIndex, smul_eq_mul,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons] at h
  linarith

theorem bodyLiftAPullbackData_weight : ∀ i : Fin 6, ∀ K : Fin 8,
    polynomialMomentFormula (bodyLiftAPullbackData i K) = bodyLiftAMomentData i K / 360 := by
  norm_num [Fin.forall_fin_succ, bodyLiftAPullbackData, map_add, map_smul,
    referenceLiftA_weight, referenceBubble_two_weight, referenceBubble_three_weight,
    bodyLiftABubble2, bodyLiftABubble3, bodyLiftAMomentData, smul_eq_mul,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

theorem bodyLiftBPullbackData_weight : ∀ i : Fin 6, ∀ K : Fin 8,
    polynomialMomentFormula (bodyLiftBPullbackData i K) = bodyLiftBMomentData i K / 360 := by
  norm_num [Fin.forall_fin_succ, bodyLiftBPullbackData, map_add, map_smul,
    referenceLiftB_weight, referenceBubble_two_weight, referenceBubble_three_weight,
    bodyLiftBBubble2, bodyLiftBBubble3, bodyLiftBMomentData, smul_eq_mul,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

#print axioms bodyLiftAPullbackData_weight
#print axioms bodyLiftBPullbackData_weight
end LeanProject.Quartic



