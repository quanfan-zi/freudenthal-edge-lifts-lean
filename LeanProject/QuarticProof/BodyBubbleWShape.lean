import LeanProject.QuarticProof.BodyBubbleData

noncomputable section
open MvPolynomial
namespace LeanProject.Quartic
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem bodyW_data_is_bubble : ∀ K : Fin 8,
    bodyWPullbackData K =
      (2 * bodyWMomentData K) • referenceBubble (bodyWBubbleIndex K) := by
  norm_num [Fin.forall_fin_succ, bodyWPullbackData, bodyCxyz, bodyWMomentData,
    referenceBubble, bodyWBubbleIndex, bodyLocalLambda, MvPolynomial.smul_eq_C_mul,
    map_ofNat, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

  repeat' constructor
  all_goals ring

#print axioms bodyW_data_is_bubble

end LeanProject.Quartic


