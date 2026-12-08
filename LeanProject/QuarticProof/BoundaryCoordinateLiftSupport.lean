import LeanProject.QuarticProof.BoundaryCoordinateExpanded

noncomputable section
open scoped BigOperators

namespace LeanProject.Quartic.Boundary

theorem coordinateEndpointA_supported (a : Fin 3) :
    SupportedOnPreliminaryPatch boundaryCoordinatePatch (coordinateEndpointA a) := by
  intro K hn
  fin_cases a <;> fin_cases K
  all_goals norm_num [boundaryCoordinatePatch, Fin.ext_iff, -Fin.val_eq_zero_iff] at hn
  all_goals norm_num [coordinateEndpointA, coordinateFaceA, faceField,
    coordinateLambda_expanded, coordinateLambdaExpanded, funext_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

theorem coordinateEndpointB_supported (a : Fin 3) :
    SupportedOnPreliminaryPatch boundaryCoordinatePatch (coordinateEndpointB a) := by
  intro K hn
  fin_cases a <;> fin_cases K
  all_goals norm_num [boundaryCoordinatePatch, Fin.ext_iff, -Fin.val_eq_zero_iff] at hn
  all_goals norm_num [coordinateEndpointB, coordinateFaceB, faceField,
    coordinateLambda_expanded, coordinateLambdaExpanded, funext_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

theorem boundaryCoordinateLift_support
    (g : EdgeData (⊤ : Submodule ℝ (Fin 3 → ℝ))) :
    SupportedOnPreliminaryPatch boundaryCoordinatePatch (boundaryCoordinateLift g) := by
  intro K hn
  have hA (i : Fin 3) : coordinateEndpointA i K = 0 := coordinateEndpointA_supported i K hn
  have hB (i : Fin 3) : coordinateEndpointB i K = 0 := coordinateEndpointB_supported i K hn
  ext j
  simp [boundaryCoordinateLift, LinearMap.sum_apply, Finset.sum_apply, hA, hB]

#print axioms coordinateEndpointB_supported
#print axioms boundaryCoordinateLift_support

end LeanProject.Quartic.Boundary
