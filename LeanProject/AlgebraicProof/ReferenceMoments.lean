import LeanProject.AlgebraicProof.CaseWeights
import LeanProject.AlgebraicProof.WeightedMomentsBody
import LeanProject.AlgebraicProof.ReferenceFaceWeightedMoments
import LeanProject.AlgebraicProof.ReferenceBoundaryWeightedMoments

noncomputable section
namespace LeanProject.Algebraic
open LeanProject.Quartic

theorem zeroLift_weighted_moments {n m : ℕ} (P : Patch n m)
    (S : Submodule ℝ (Fin m → ℝ)) (b : Fin n → Poly) :
    WeightedMomentsZero P (0 : EdgeData S →ₗ[ℝ] Field n) b :=
  fun r _ => ((totalMoments P).comp (mulFieldMap (fun K => b K ^ r))).map_zero

theorem referenceMoments (c : ReferenceGeometry) :
    WeightedMomentsZero (referencePatch c) (referenceLift c) (referenceWeight c).b := by
  cases c with
  | bodyDiagonal => exact bodyWeightedMomentsZero 1
  | interiorCoordinate =>
    exact piola_weighted_moments bodyCapPatch ⊤ bodyLift (fun K => bodyLambda K 1)
      interiorCoordinateEquiv (by rw [interiorCoordinateEquiv_det]; norm_num)
      (bodyWeightedMomentsZero 1)
  | interiorFaceDiagonal => exact faceLift_weighted_moments_zero
  | singleRidge => exact zeroLift_weighted_moments _ _ _
  | boundaryDiagonal => exact diagonalLift_weighted_moments_zero
  | boundaryCoordinate => exact coordinateLift_weighted_moments_zero
  | doubleRidge =>
    exact piola_weighted_moments Boundary.ridgeSourcePatch ⊤ Boundary.ridgeSourceLift
      (fun K => bodyLambda K 4) ridgeRotationEquiv
      (by rw [ridgeRotationEquiv_det]; norm_num) (ridgeSourceWeightedMomentsZero 4)

#print axioms referenceMoments
end LeanProject.Algebraic
