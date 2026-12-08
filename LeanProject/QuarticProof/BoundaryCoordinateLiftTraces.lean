import LeanProject.QuarticProof.BoundaryCoordinateTrace
import LeanProject.QuarticProof.BodyTraceSum

noncomputable section
open scoped BigOperators

namespace LeanProject.Quartic.Boundary

theorem boundaryCoordinateLift_target
    (g : EdgeData (⊤ : Submodule ℝ (Fin 3 → ℝ))) :
    HasTargetTrace boundaryCoordinatePatch (boundaryCoordinateLift g) g := by
  intro k t _
  change (divergenceValueLinearMap (Fin.castLE (by decide : 3 ≤ 6) k)
    (segmentPoint boundaryCoordinatePatch.A boundaryCoordinatePatch.B t))
      (boundaryCoordinateLift g) = _
  simp only [boundaryCoordinateLift_apply, map_sum, map_add, map_smul]
  simp [divergenceValueLinearMap, coordinateEndpointA_target, coordinateEndpointB_target,
    prescribedTrace, coordinateCoeffA, coordinateCoeffB, smul_eq_mul,
    mul_ite, Finset.sum_add_distrib, mul_assoc]

#print axioms boundaryCoordinateLift_target

end LeanProject.Quartic.Boundary
