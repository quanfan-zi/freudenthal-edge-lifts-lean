import LeanProject.QuarticProof.BodyBubbleData

noncomputable section
open MvPolynomial
namespace LeanProject.Quartic
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem bodyFan_data_is_bubble : ∀ (i : Fin 4) (K : Fin 8),
    bodyFanPullbackData i K =
      (2 * bodyFanMomentData i K) • referenceBubble (bodyFanBubbleIndex i K) := by
  norm_num [Fin.forall_fin_succ, bodyFanPullbackData, bodyCxyz, bodyFanMomentData,
    referenceBubble, bodyFanBubbleIndex, bodyLocalLambda, MvPolynomial.smul_eq_C_mul,
    map_ofNat, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

  repeat' constructor
  all_goals ring

#print axioms bodyFan_data_is_bubble

end LeanProject.Quartic


