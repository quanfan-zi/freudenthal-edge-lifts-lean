import LeanProject.QuarticProof.InteriorFaceMorePullbacks
import LeanProject.QuarticProof.InteriorFaceWeights

noncomputable section
open scoped BigOperators
namespace LeanProject.Quartic.InteriorFace

theorem faceEndpointA_moments (i : Fin 4) : moments facePatch (faceEndpointA i) = 0 := by
  funext K
  change moments facePatch (faceEndpointA i) K = 0
  rw [moments_eq_formula_of_abs_det_one _ _ _ (face_abs_det K), faceEndpointA_pullback]
  split_ifs <;> simp only [faceReferenceA2_weight, faceReferenceA3_weight, map_zero]

theorem faceEndpointB_moments (i : Fin 4) : moments facePatch (faceEndpointB i) = 0 := by
  funext K
  change moments facePatch (faceEndpointB i) K = 0
  rw [moments_eq_formula_of_abs_det_one _ _ _ (face_abs_det K), faceEndpointB_pullback]
  split_ifs <;> simp only [faceReferenceB2_weight, faceReferenceB3_weight, map_zero]

theorem faceLift_moments_zero (g : EdgeData faceCompatibility) :
    moments facePatch (faceLift g) = 0 := by
  change (momentsLinearMap facePatch) (faceLift g) = 0
  simp only [faceLift, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.smulRight_apply, map_sum, map_add, map_smul]
  change (∑ i : Fin 4, (faceCoeffA i g • moments facePatch (faceEndpointA i) +
    faceCoeffB i g • moments facePatch (faceEndpointB i))) = 0
  simp only [faceEndpointA_moments, faceEndpointB_moments,
    smul_zero, add_zero, Finset.sum_const_zero]

#print axioms faceEndpointA_moments
#print axioms faceEndpointB_moments
#print axioms faceLift_moments_zero

end LeanProject.Quartic.InteriorFace
