import LeanProject.AlgebraicProof.WeightedMomentsPair
import LeanProject.AlgebraicProof.WeightedMomentsBodyPairs
import LeanProject.QuarticProof.BodyOperators
import LeanProject.QuarticProof.BoundaryRidgeFields

noncomputable section
open scoped BigOperators
namespace LeanProject.Algebraic
open LeanProject.Quartic

theorem bodyFaceA_weighted_mem (w : Fin 9) (i : Fin 6) (d : Point) :
    bodyFaceA i d ∈ weightedMomentKernel bodyCapPatch (fun K => bodyLambda K w) :=
  (weightedBodyPair i).first_mem w d

theorem bodyFaceB_weighted_mem (w : Fin 9) (i : Fin 6) (d : Point) :
    bodyFaceB i d ∈ weightedMomentKernel bodyCapPatch (fun K => bodyLambda K w) :=
  (weightedBodyPair i).second_mem w d

theorem bodyEndpointA_weighted_mem (w : Fin 9) : ∀ i : Fin 6,
    bodyEndpointA i ∈ weightedMomentKernel bodyCapPatch (fun K => bodyLambda K w) :=
  let Z := weightedMomentKernel bodyCapPatch (fun K => bodyLambda K w)
  Fin.cases (Z.sub_mem (bodyFaceA_weighted_mem w 0 dirX) (bodyFaceA_weighted_mem w 5 dirZ))
    (Fin.cases (Z.sub_mem (bodyFaceA_weighted_mem w 2 dirY) (bodyFaceA_weighted_mem w 3 dirZ))
      (Fin.cases (bodyFaceA_weighted_mem w 3 dirZ)
        (Fin.cases (bodyFaceA_weighted_mem w 3 dirY)
          (Fin.cases (Z.sub_mem (bodyFaceA_weighted_mem w 4 dirZ) (bodyFaceA_weighted_mem w 3 dirY))
            (Fin.cases (bodyFaceA_weighted_mem w 5 dirZ) (fun i => Fin.elim0 i))))))

theorem bodyEndpointB_weighted_mem (w : Fin 9) : ∀ i : Fin 6,
    bodyEndpointB i ∈ weightedMomentKernel bodyCapPatch (fun K => bodyLambda K w) :=
  let Z := weightedMomentKernel bodyCapPatch (fun K => bodyLambda K w)
  Fin.cases (Z.neg_mem (bodyFaceB_weighted_mem w 0 dirY))
    (Fin.cases (Z.neg_mem (bodyFaceB_weighted_mem w 2 dirX))
      (Fin.cases (Z.neg_mem (bodyFaceB_weighted_mem w 2 dirZ))
        (Fin.cases (Z.neg_mem (bodyFaceB_weighted_mem w 4 dirY))
          (Fin.cases (Z.neg_mem (bodyFaceB_weighted_mem w 4 dirX))
            (Fin.cases (Z.neg_mem (bodyFaceB_weighted_mem w 0 dirZ)) (fun i => Fin.elim0 i))))))

theorem bodyLift_weighted_mem (w : Fin 9) (g : BodyData) :
    bodyLift g ∈ weightedMomentKernel bodyCapPatch (fun K => bodyLambda K w) :=
  (bodyLift_apply g).symm ▸
    (weightedMomentKernel bodyCapPatch (fun K => bodyLambda K w)).sum_mem (fun i _ =>
      (weightedMomentKernel bodyCapPatch (fun K => bodyLambda K w)).add_mem
        ((weightedMomentKernel bodyCapPatch (fun K => bodyLambda K w)).smul_mem
          ((g.1 : Fin 6 → ℝ) i) (bodyEndpointA_weighted_mem w i))
        ((weightedMomentKernel bodyCapPatch (fun K => bodyLambda K w)).smul_mem
          ((g.2 : Fin 6 → ℝ) i) (bodyEndpointB_weighted_mem w i)))

theorem bodyWeightedMomentsZero (w : Fin 9) :
    WeightedMomentsZero bodyCapPatch bodyLift (fun K => bodyLambda K w) :=
  weightedMomentsZero_of_mem bodyCapPatch ⊤ bodyLift _ (bodyLift_weighted_mem w)

open Boundary

theorem ridgeSourceVstar_weighted_mem (w : Fin 9) :
    ridgeSourceVstar ∈ weightedMomentKernel ridgeSourcePatch (fun K => bodyLambda K w) := by
  change ridgeSourceVstar ∈ weightedMomentKernel bodyCapPatch (fun K => bodyLambda K w)
  exact (weightedMomentKernel bodyCapPatch (fun K => bodyLambda K w)).sub_mem
    (bodyFaceA_weighted_mem w 2 (dirX+dirY)) (bodyFaceA_weighted_mem w 3 dirZ)

theorem ridgeSourceCommonA_weighted_mem (w : Fin 9) :
    ridgeSourceCommonA ∈ weightedMomentKernel ridgeSourcePatch (fun K => bodyLambda K w) := by
  change ridgeSourceCommonA ∈ weightedMomentKernel bodyCapPatch (fun K => bodyLambda K w)
  exact bodyFaceA_weighted_mem w 2 (dirX+dirY+dirZ)

theorem ridgeSourceEndpointB0_weighted_mem (w : Fin 9) :
    ridgeSourceEndpointB0 ∈ weightedMomentKernel ridgeSourcePatch (fun K => bodyLambda K w) := by
  change ridgeSourceEndpointB0 ∈ weightedMomentKernel bodyCapPatch (fun K => bodyLambda K w)
  exact (weightedBodyPair 2).third_mem w dirX

theorem ridgeSourceEndpointB1_weighted_mem (w : Fin 9) :
    ridgeSourceEndpointB1 ∈ weightedMomentKernel ridgeSourcePatch (fun K => bodyLambda K w) := by
  change ridgeSourceEndpointB1 ∈ weightedMomentKernel bodyCapPatch (fun K => bodyLambda K w)
  exact (weightedBodyPair 2).third_mem w dirZ

theorem ridgeSourceLift_weighted_mem (w : Fin 9)
    (g : EdgeData (⊤ : Submodule ℝ (Fin 2 → ℝ))) :
    ridgeSourceLift g ∈ weightedMomentKernel ridgeSourcePatch (fun K => bodyLambda K w) := by
  let Z := weightedMomentKernel ridgeSourcePatch (fun K => bodyLambda K w)
  simpa only [ridgeSourceLift, LinearMap.add_apply, LinearMap.smulRight_apply] using
    (Z.add_mem
      (Z.add_mem
        (Z.add_mem
          (Z.smul_mem ((ridgeCoefficientA 0-ridgeCoefficientA 1) g)
            (ridgeSourceVstar_weighted_mem w))
          (Z.smul_mem (ridgeCoefficientA 1 g) (ridgeSourceCommonA_weighted_mem w)))
        (Z.smul_mem (ridgeCoefficientB 0 g) (ridgeSourceEndpointB0_weighted_mem w)))
      (Z.smul_mem (ridgeCoefficientB 1 g) (ridgeSourceEndpointB1_weighted_mem w)))

theorem ridgeSourceWeightedMomentsZero (w : Fin 9) :
    WeightedMomentsZero ridgeSourcePatch ridgeSourceLift (fun K => bodyLambda K w) :=
  weightedMomentsZero_of_mem ridgeSourcePatch ⊤ ridgeSourceLift _ (ridgeSourceLift_weighted_mem w)

#print axioms bodyWeightedMomentsZero
#print axioms ridgeSourceWeightedMomentsZero

end LeanProject.Algebraic
