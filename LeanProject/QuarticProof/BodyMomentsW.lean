import LeanProject.QuarticProof.BodyMoments
import LeanProject.QuarticProof.BodyMomentW
import LeanProject.QuarticProof.BodyMomentWWeights

noncomputable section
namespace LeanProject.Quartic

theorem bodyW_moments (K : Fin 8) :
    moments bodyCapPatch bodyW K = bodyWMomentData K / 360 :=
  (bodyCap_moments_eq_formula bodyW K).trans
    ((congrArg polynomialMomentFormula (bodyW_pullback K)).trans
      (bodyWPullbackData_weight K))

theorem body_moments_sub_apply {n m : ℕ} (P : Patch n m) (v w : Field n) (K : Fin n) :
    moments P (v-w) K = moments P v K - moments P w K :=
  congrFun ((momentsLinearMap P).map_sub v w) K

theorem body_moments_neg_apply {n m : ℕ} (P : Patch n m) (v : Field n) (K : Fin n) :
    moments P (-v) K = -moments P v K :=
  congrFun ((momentsLinearMap P).map_neg v) K

def bodyWChiMomentData : Fin 8 → ℝ := ![1,-1,1,-1,1,-1,0,0]

theorem bodyWChi_moments (K : Fin 8) :
    moments bodyCapPatch bodyWChi K = bodyWChiMomentData K := by
  fin_cases K
  all_goals norm_num [bodyWChi, moments_add_apply, moments_smul_apply,
    body_moments_sub_apply, body_moments_neg_apply, bodyPhi_moments, bodyW_moments,
    bodyFanMomentData, bodyWMomentData, bodyWChiMomentData,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

#print axioms bodyW_moments
#print axioms bodyWChi_moments
end LeanProject.Quartic


