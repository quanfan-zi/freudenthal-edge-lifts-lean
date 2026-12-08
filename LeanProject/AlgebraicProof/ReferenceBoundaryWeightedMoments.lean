import LeanProject.AlgebraicProof.ReferenceBoundaryPairs
import LeanProject.AlgebraicProof.WeightedMomentsPair
import LeanProject.QuarticProof.BoundaryDiagonalProof
import LeanProject.QuarticProof.BoundaryCoordinateProof

noncomputable section
open scoped BigOperators
open LeanProject.Quartic
open LeanProject.Quartic.Boundary

namespace LeanProject.Algebraic

theorem diagonalAField_weighted_mem :
    diagonalAField ∈ weightedMomentKernel boundaryDiagonalPatch (fun K => diagonalLambda K 1) :=
  diagonalWeightedPair.first_mem 1 (dirX+dirY+dirZ)

theorem diagonalBField_weighted_mem :
    diagonalBField ∈ weightedMomentKernel boundaryDiagonalPatch (fun K => diagonalLambda K 1) :=
  diagonalWeightedPair.second_mem 1 dirX

theorem diagonalLift_weighted_mem (g : EdgeData diagonalCompatibility) :
    boundaryDiagonalLift g ∈
      weightedMomentKernel boundaryDiagonalPatch (fun K => diagonalLambda K 1) :=
  let Z := weightedMomentKernel boundaryDiagonalPatch (fun K => diagonalLambda K 1)
  Z.add_mem (Z.smul_mem (diagonalCoeffA g) diagonalAField_weighted_mem)
    (Z.smul_mem (diagonalCoeffB g) diagonalBField_weighted_mem)

theorem diagonalLift_weighted_moments_zero :
    WeightedMomentsZero boundaryDiagonalPatch boundaryDiagonalLift (fun K => diagonalLambda K 1) :=
  weightedMomentsZero_of_mem boundaryDiagonalPatch diagonalCompatibility boundaryDiagonalLift _
    diagonalLift_weighted_mem

theorem coordinateFaceA3_weighted_mem (d : Point) :
    coordinateFaceA 3 d ∈
      weightedMomentKernel boundaryCoordinatePatch (fun K => coordinateLambda K 1) :=
  coordinateWeightedPair3.first_mem 1 d

theorem coordinateFaceA4_weighted_mem (d : Point) :
    coordinateFaceA 4 d ∈
      weightedMomentKernel boundaryCoordinatePatch (fun K => coordinateLambda K 1) :=
  coordinateWeightedPair4.first_mem 1 d

theorem coordinateFaceB3_weighted_mem (d : Point) :
    coordinateFaceB 3 d ∈
      weightedMomentKernel boundaryCoordinatePatch (fun K => coordinateLambda K 1) :=
  coordinateWeightedPair3.second_mem 1 d

theorem coordinateFaceB4_weighted_mem (d : Point) :
    coordinateFaceB 4 d ∈
      weightedMomentKernel boundaryCoordinatePatch (fun K => coordinateLambda K 1) :=
  coordinateWeightedPair4.second_mem 1 d

theorem coordinateEndpointA_weighted_mem : ∀ i : Fin 3,
    coordinateEndpointA i ∈
      weightedMomentKernel boundaryCoordinatePatch (fun K => coordinateLambda K 1) :=
  let Z := weightedMomentKernel boundaryCoordinatePatch (fun K => coordinateLambda K 1)
  Fin.cases (coordinateFaceA3_weighted_mem (dirX+dirY+dirZ))
    (Fin.cases (Z.neg_mem (coordinateFaceA3_weighted_mem dirX))
      (Fin.cases (Z.add_mem (coordinateFaceA4_weighted_mem (dirX+dirY+dirZ))
        (coordinateFaceA3_weighted_mem dirX)) (fun i => Fin.elim0 i)))

theorem coordinateEndpointB_weighted_mem : ∀ i : Fin 3,
    coordinateEndpointB i ∈
      weightedMomentKernel boundaryCoordinatePatch (fun K => coordinateLambda K 1) :=
  let Z := weightedMomentKernel boundaryCoordinatePatch (fun K => coordinateLambda K 1)
  Fin.cases (Z.sub_mem (coordinateFaceB3_weighted_mem dirY)
    (coordinateFaceB4_weighted_mem dirX))
    (Fin.cases (coordinateFaceB4_weighted_mem dirX)
      (Fin.cases (coordinateFaceB4_weighted_mem dirY) (fun i => Fin.elim0 i)))

theorem coordinateLift_weighted_mem (g : EdgeData (⊤ : Submodule ℝ (Fin 3 → ℝ))) :
    boundaryCoordinateLift g ∈
      weightedMomentKernel boundaryCoordinatePatch (fun K => coordinateLambda K 1) :=
  (boundaryCoordinateLift_apply g).symm ▸
    (weightedMomentKernel boundaryCoordinatePatch (fun K => coordinateLambda K 1)).sum_mem
      (fun i _ =>
        (weightedMomentKernel boundaryCoordinatePatch (fun K => coordinateLambda K 1)).add_mem
          ((weightedMomentKernel boundaryCoordinatePatch (fun K => coordinateLambda K 1)).smul_mem
            (coordinateCoeffA i g) (coordinateEndpointA_weighted_mem i))
          ((weightedMomentKernel boundaryCoordinatePatch (fun K => coordinateLambda K 1)).smul_mem
            (coordinateCoeffB i g) (coordinateEndpointB_weighted_mem i)))

theorem coordinateLift_weighted_moments_zero :
    WeightedMomentsZero boundaryCoordinatePatch boundaryCoordinateLift
      (fun K => coordinateLambda K 1) :=
  weightedMomentsZero_of_mem boundaryCoordinatePatch ⊤ boundaryCoordinateLift _
    coordinateLift_weighted_mem

#print axioms diagonalLift_weighted_moments_zero
#print axioms coordinateLift_weighted_moments_zero

end LeanProject.Algebraic
