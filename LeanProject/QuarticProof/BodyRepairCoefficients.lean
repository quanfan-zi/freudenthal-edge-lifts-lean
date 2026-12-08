import LeanProject.QuarticProof.BodyOperators
import LeanProject.QuarticProof.BodyFiniteCoordinates
import Mathlib.Tactic.Linarith

noncomputable section
open scoped BigOperators

namespace LeanProject.Quartic

set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def bodyFanMomentCoefficients : Fin 4 → Fin 6 → ℝ :=
  ![![0,-1,1,1,-1,0], ![-1,0,0,-1,1,1],
    ![1,-1,0,0,-1,1], ![-1,1,1,-1,0,0]]

theorem bodyRepairCoefficient_reconstruct (z : ZeroSumSixMoments) (j : Fin 6) :
    (∑ i : Fin 4, bodyRepairCoefficient i z * bodyFanMomentCoefficients i j) +
      360 * bodyAlpha z * bodyChi j = 360 * (z : Fin 6 → ℝ) j := by
  have hz : totalSixMoment (z : Fin 6 → ℝ) = 0 := z.property
  simp [totalSixMoment, Fin.sum_univ_succ] at hz
  fin_cases j
  all_goals norm_num [bodyRepairCoefficient, bodyRepairCoefficientMatrix,
    bodyCenteredMoment, bodyMomentCoordinate, bodyAlpha, bodyChi,
    bodyFanMomentCoefficients, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  all_goals rw [body_six_eta (z : Fin 6 → ℝ)] at hz ⊢
  all_goals norm_num [Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at hz ⊢
  all_goals linarith

#print axioms bodyRepairCoefficient_reconstruct

end LeanProject.Quartic
