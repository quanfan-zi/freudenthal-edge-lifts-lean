import LeanProject.QuarticProof.IntegralBoundaryCoordinateWeights
import LeanProject.QuarticProof.IntegralBoundaryCoordinateMorePullbacks
import LeanProject.QuarticProof.IntegralBoundaryCoordinateYPullbacks

noncomputable section
open MvPolynomial
namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem coordinateEndpointA_moments_apply (i : Fin 3) (K : Fin 6) :
    moments boundaryCoordinatePatch (coordinateEndpointA i) K =
      coordinateEndpointAMomentData i K / 360 := by
  rw [moments_eq_formula_of_abs_det_one _ _ _ (boundaryCoordinate_abs_det K),
    coordinateEndpointA_pullback, coordinateEndpointAPullbackData_weight]

theorem coordinateEndpointB_moments_apply (i : Fin 3) (K : Fin 6) :
    moments boundaryCoordinatePatch (coordinateEndpointB i) K =
      coordinateEndpointBMomentData i K / 360 := by
  rw [moments_eq_formula_of_abs_det_one _ _ _ (boundaryCoordinate_abs_det K),
    coordinateEndpointB_pullback, coordinateEndpointBPullbackData_weight]

theorem coordinateY_moments_apply (i : Fin 5) (K : Fin 6) :
    moments boundaryCoordinatePatch (coordinateY i) K =
      coordinateYMomentData i K / 360 := by
  rw [moments_eq_formula_of_abs_det_one _ _ _ (boundaryCoordinate_abs_det K),
    coordinateY_pullback, coordinateYPullbackData_weight]

theorem coordinateCloserA_moments :
    moments boundaryCoordinatePatch coordinateCloserA =
      fun K => (![1,-1,0,0,0,0] : Fin 6 → ℝ) K / 360 := by
  ext K
  change (momentsLinearMap boundaryCoordinatePatch) coordinateCloserA K = _
  simp only [coordinateCloserA, map_add, map_sub, map_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change (1/6 : ℝ) * moments boundaryCoordinatePatch (coordinateY 0) K -
    (1/3 : ℝ) * moments boundaryCoordinatePatch (coordinateY 2) K -
    (1/3 : ℝ) * moments boundaryCoordinatePatch (coordinateY 3) K +
    (1/3 : ℝ) * moments boundaryCoordinatePatch (coordinateY 4) K = _
  rw [coordinateY_moments_apply, coordinateY_moments_apply,
    coordinateY_moments_apply, coordinateY_moments_apply]
  fin_cases K <;> norm_num [coordinateYMomentData,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]

theorem coordinateCloserB_moments :
    moments boundaryCoordinatePatch coordinateCloserB =
      fun K => (![0,1,-1,0,0,0] : Fin 6 → ℝ) K / 360 := by
  ext K
  change (momentsLinearMap boundaryCoordinatePatch) coordinateCloserB K = _
  simp only [coordinateCloserB, map_add, map_sub, map_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change (-1/12 : ℝ) * moments boundaryCoordinatePatch (coordinateY 0) K -
    (1/4 : ℝ) * moments boundaryCoordinatePatch (coordinateY 1) K +
    (2/3 : ℝ) * moments boundaryCoordinatePatch (coordinateY 2) K +
    (2/3 : ℝ) * moments boundaryCoordinatePatch (coordinateY 3) K +
    (1/3 : ℝ) * moments boundaryCoordinatePatch (coordinateY 4) K = _
  rw [coordinateY_moments_apply, coordinateY_moments_apply,
    coordinateY_moments_apply, coordinateY_moments_apply, coordinateY_moments_apply]
  fin_cases K <;> norm_num [coordinateYMomentData,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]

#print axioms coordinateEndpointA_moments_apply
#print axioms coordinateEndpointB_moments_apply
#print axioms coordinateY_moments_apply
#print axioms coordinateCloserA_moments
#print axioms coordinateCloserB_moments

end LeanProject.Quartic.Boundary
