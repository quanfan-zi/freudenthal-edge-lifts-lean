import LeanProject.QuarticProof.BodyMomentData
import LeanProject.QuarticProof.IntegralCalculations

noncomputable section
open MvPolynomial
namespace LeanProject.Quartic

def bodyFanMomentData : Fin 4 → Fin 8 → ℝ :=
  ![![0,-1,1,1,-1,0,0,0], ![-1,0,0,-1,1,1,0,0],
    ![1,-1,0,0,-1,1,0,0], ![-1,1,1,-1,0,0,0,0]]

def bodyWMomentData : Fin 8 → ℝ := ![-2,2,0,2,-2,0,0,0]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem bodyFanPullbackData_weight : ∀ (i : Fin 4) (K : Fin 8),
    polynomialMomentFormula (bodyFanPullbackData i K) = bodyFanMomentData i K / 360 := by
  norm_num only [Fin.forall_fin_succ, Fin.forall_fin_zero,
    bodyFanPullbackData, bodyFanMomentData, bodyCxyz,
    map_add, map_zero, polynomialMomentFormula_Cxyz,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, body_cons_val_six, body_cons_val_seven, body_cons_val_eight,
    Matrix.head_cons, Matrix.tail_cons]
  decide

#print axioms bodyFanPullbackData_weight

end LeanProject.Quartic
