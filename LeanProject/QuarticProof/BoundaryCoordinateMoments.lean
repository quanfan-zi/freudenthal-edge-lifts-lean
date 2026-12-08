import LeanProject.QuarticProof.IntegralBoundaryCoordinateMoments

noncomputable section
open scoped BigOperators

namespace LeanProject.Quartic.Boundary

@[simp] theorem boundaryCoordinateRepair_apply
    (g : EdgeData (⊤ : Submodule ℝ (Fin 3 → ℝ))) :
    boundaryCoordinateRepair g =
      ((coordinateCoeffA 0 - coordinateCoeffA 1 + coordinateCoeffA 2) g) • coordinateCloserA +
      ((-coordinateCoeffB 0 + coordinateCoeffB 1 - coordinateCoeffB 2) g) • coordinateCloserB := rfl

theorem boundaryCoordinateRepair_moments
    (g : EdgeData (⊤ : Submodule ℝ (Fin 3 → ℝ))) :
    moments boundaryCoordinatePatch (boundaryCoordinateRepair g) =
      moments boundaryCoordinatePatch (boundaryCoordinateLift g) := by
  change (momentsLinearMap boundaryCoordinatePatch) (boundaryCoordinateRepair g) =
    (momentsLinearMap boundaryCoordinatePatch) (boundaryCoordinateLift g)
  simp only [boundaryCoordinateRepair_apply, boundaryCoordinateLift_apply,
    map_add, map_smul, map_sum]
  ext K
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    momentsLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [coordinateCloserA_moments, coordinateCloserB_moments,
    coordinateEndpointA_moments_apply, coordinateEndpointB_moments_apply,
    Fin.sum_univ_succ, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply]
  fin_cases K
  all_goals norm_num [coordinateEndpointAMomentData, coordinateEndpointBMomentData,
    coordinateCoeffA, coordinateCoeffB, Fin.succ,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  all_goals ring
  all_goals try rfl
  change (g.1 : Fin 3 → ℝ) 0 * (-1 / 360) + (g.1 : Fin 3 → ℝ) 1 * (1 / 360) +
    (g.1 : Fin 3 → ℝ) 2 * (-1 / 360) + (g.2 : Fin 3 → ℝ) 0 * (-1 / 360) +
    (g.2 : Fin 3 → ℝ) 1 * (1 / 360) + (g.2 : Fin 3 → ℝ) 2 * (-1 / 360) =
    (g.1 : Fin 3 → ℝ) 0 * (-1 / 360) + (g.1 : Fin 3 → ℝ) 1 * (1 / 360) +
    (g.2 : Fin 3 → ℝ) 0 * (-1 / 360) + (g.2 : Fin 3 → ℝ) 1 * (1 / 360) +
    (g.1 : Fin 3 → ℝ) 2 * (-1 / 360) + (g.2 : Fin 3 → ℝ) 2 * (-1 / 360)
  ring

#print axioms boundaryCoordinateRepair_moments

end LeanProject.Quartic.Boundary
