import LeanProject.AlgebraicProof.ReferenceFacePairs
import LeanProject.AlgebraicProof.WeightedMomentsPair
import LeanProject.QuarticProof.InteriorFaceProof

noncomputable section
open scoped BigOperators
open LeanProject.Quartic
open LeanProject.Quartic.InteriorFace

namespace LeanProject.Algebraic

theorem faceEndpointA_weighted_mem (i : Fin 4) :
    faceEndpointA i ∈ weightedMomentKernel facePatch (fun K => faceLambda K 1) :=
  (faceWeightedPair i).first_mem 1 (faceRing i-faceA)

theorem faceEndpointB_weighted_mem (i : Fin 4) :
    faceEndpointB i ∈ weightedMomentKernel facePatch (fun K => faceLambda K 1) :=
  (faceWeightedPair i).second_mem 1 (faceRing i-faceB)

theorem faceLift_weighted_mem (g : EdgeData faceCompatibility) :
    faceLift g ∈ weightedMomentKernel facePatch (fun K => faceLambda K 1) := by
  simpa only [faceLift, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.smulRight_apply] using
    ((weightedMomentKernel facePatch (fun K => faceLambda K 1)).sum_mem
      (fun (i : Fin 4) _ =>
        (weightedMomentKernel facePatch (fun K => faceLambda K 1)).add_mem
          ((weightedMomentKernel facePatch (fun K => faceLambda K 1)).smul_mem
            (faceCoeffA i g) (faceEndpointA_weighted_mem i))
          ((weightedMomentKernel facePatch (fun K => faceLambda K 1)).smul_mem
            (faceCoeffB i g) (faceEndpointB_weighted_mem i))))

theorem faceLift_weighted_moments_zero :
    WeightedMomentsZero facePatch faceLift (fun K => faceLambda K 1) :=
  weightedMomentsZero_of_mem facePatch faceCompatibility faceLift _ faceLift_weighted_mem

#print axioms faceLift_weighted_moments_zero

end LeanProject.Algebraic
