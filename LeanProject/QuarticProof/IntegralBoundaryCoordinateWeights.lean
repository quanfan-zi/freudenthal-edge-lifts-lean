import LeanProject.QuarticProof.IntegralBoundaryCoordinateData
import LeanProject.QuarticProof.IntegralCalculations

noncomputable section
open MvPolynomial
namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def coordinateEndpointAMomentData : Fin 3 → Fin 6 → ℝ :=
  ![![1,-1,0,0,0,0], ![-1,1,0,0,0,0], ![1,-1,0,0,0,0]]

def coordinateEndpointBMomentData : Fin 3 → Fin 6 → ℝ :=
  ![![0,-1,1,0,0,0], ![0,1,-1,0,0,0], ![0,-1,1,0,0,0]]

def coordinateYMomentData : Fin 5 → Fin 6 → ℝ :=
  ![![2,-2,0,2,0,-2], ![-2,-2,0,2,0,2], ![-1,1,0,1,-1,0],
    ![0,0,-1,0,1,0], ![1,-1,-1,0,0,1]]

theorem coordinateEndpointAPullbackData_weight : ∀ i K,
    polynomialMomentFormula (coordinateEndpointAPullbackData i K) =
      coordinateEndpointAMomentData i K / 360 := by
  norm_num only [Fin.forall_fin_succ, Fin.forall_fin_zero,
    coordinateEndpointAPullbackData, coordinateEndpointAMomentData, coordinateCxyz,
    map_add, map_zero, polynomialMomentFormula_Cxyz,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]
  decide

theorem coordinateEndpointBPullbackData_weight : ∀ i K,
    polynomialMomentFormula (coordinateEndpointBPullbackData i K) =
      coordinateEndpointBMomentData i K / 360 := by
  norm_num only [Fin.forall_fin_succ, Fin.forall_fin_zero,
    coordinateEndpointBPullbackData, coordinateEndpointBMomentData, coordinateCxyz,
    map_add, map_zero, polynomialMomentFormula_Cxyz,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]
  decide

theorem coordinateYPullbackData_weight : ∀ i K,
    polynomialMomentFormula (coordinateYPullbackData i K) =
      coordinateYMomentData i K / 360 := by
  norm_num only [Fin.forall_fin_succ, Fin.forall_fin_zero,
    coordinateYPullbackData, coordinateYMomentData, coordinateCxyz,
    map_add, map_zero, polynomialMomentFormula_Cxyz,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]
  decide

#print axioms coordinateEndpointAPullbackData_weight
#print axioms coordinateEndpointBPullbackData_weight
#print axioms coordinateYPullbackData_weight

end LeanProject.Quartic.Boundary
