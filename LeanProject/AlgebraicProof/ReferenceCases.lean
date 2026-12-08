import LeanProject.QuarticProof.Verified
import LeanProject.QuarticProof.PiolaStatements
import LeanProject.QuarticProof.ReferenceTransforms

noncomputable section
namespace LeanProject.Algebraic
open LeanProject.Quartic

inductive ReferenceGeometry where
  | bodyDiagonal | interiorCoordinate | interiorFaceDiagonal | singleRidge
  | boundaryDiagonal | boundaryCoordinate | doubleRidge
  deriving DecidableEq, Repr

def cellCount : ReferenceGeometry → ℕ
  | .bodyDiagonal | .interiorCoordinate | .doubleRidge => 8
  | .interiorFaceDiagonal => 4
  | .singleRidge => 1
  | .boundaryDiagonal => 2
  | .boundaryCoordinate => 6

def targetCount : ReferenceGeometry → ℕ
  | .bodyDiagonal | .interiorCoordinate => 6
  | .interiorFaceDiagonal => 4
  | .singleRidge => 1
  | .boundaryDiagonal | .doubleRidge => 2
  | .boundaryCoordinate => 3

def referencePatch (c : ReferenceGeometry) : Patch (cellCount c) (targetCount c) :=
  match c with
  | .bodyDiagonal => bodyCapPatch
  | .interiorCoordinate => interiorCoordinatePatch
  | .interiorFaceDiagonal => InteriorFace.facePatch
  | .singleRidge => Boundary.singleRidgePatch
  | .boundaryDiagonal => Boundary.boundaryDiagonalPatch
  | .boundaryCoordinate => Boundary.boundaryCoordinatePatch
  | .doubleRidge => Boundary.doubleRidgePatch

def referenceCompatibility (c : ReferenceGeometry) : Submodule ℝ (Fin (targetCount c) → ℝ) :=
  match c with
  | .bodyDiagonal | .interiorCoordinate | .boundaryCoordinate | .doubleRidge => ⊤
  | .interiorFaceDiagonal => InteriorFace.faceCompatibility
  | .singleRidge => ⊥
  | .boundaryDiagonal => Boundary.diagonalCompatibility

def referenceLift (c : ReferenceGeometry) :
    EdgeData (referenceCompatibility c) →ₗ[ℝ] Field (cellCount c) :=
  match c with
  | .bodyDiagonal => bodyLift
  | .interiorCoordinate => (piolaMap interiorCoordinateEquiv).comp bodyLift
  | .interiorFaceDiagonal => InteriorFace.faceLift
  | .singleRidge => 0
  | .boundaryDiagonal => Boundary.boundaryDiagonalLift
  | .boundaryCoordinate => Boundary.boundaryCoordinateLift
  | .doubleRidge => (piolaMap ridgeRotationEquiv).comp Boundary.ridgeSourceLift

def referenceRepair (c : ReferenceGeometry) :
    EdgeData (referenceCompatibility c) →ₗ[ℝ] Field (cellCount c) :=
  match c with
  | .bodyDiagonal => bodyRepair
  | .interiorCoordinate => (piolaMap interiorCoordinateEquiv).comp bodyRepair
  | .interiorFaceDiagonal => InteriorFace.faceRepair
  | .singleRidge | .boundaryDiagonal => 0
  | .boundaryCoordinate => Boundary.boundaryCoordinateRepair
  | .doubleRidge => (piolaMap ridgeRotationEquiv).comp Boundary.ridgeSourceRepair

theorem referenceBodyLift_spec : IsQuarticLift bodyCapPatch ⊤ bodyLift :=
  fun g => ⟨bodyLift_admissible g, bodyLift_supported g,
    bodyLift_target_trace g, bodyLift_other_edge_trace g⟩

theorem referenceBodyRepair_spec : IsQuarticRepair bodyCapPatch ⊤ bodyLift bodyRepair :=
  fun g => ⟨bodyMomentRepair_admissible (bodyLiftZeroSumMoments g),
    bodyMomentRepair_all_edge_traces (bodyLiftZeroSumMoments g), bodyRepair_moments g⟩

theorem referenceZero_specs {n m : ℕ} (P : Patch n m) :
    IsQuarticLift P ⊥ 0 ∧ IsQuarticRepair P ⊥ 0 0 := by
  simp [IsQuarticLift, IsQuarticRepair, IsAdmissibleQuarticField,
    HasDegreeAtMostFour, AgreesOnIntersections, VanishesOnOuterBoundary,
    SupportedOnPreliminaryPatch, HasTargetTrace, HasZeroOtherEdgeTraces,
    HasZeroAllEdgeTraces, divergenceValue, divergence, Boundary.prescribedTrace_bot]

theorem referenceLift_spec (c : ReferenceGeometry) :
    IsQuarticLift (referencePatch c) (referenceCompatibility c) (referenceLift c) := by
  cases c with
  | bodyDiagonal => exact referenceBodyLift_spec
  | interiorCoordinate => exact piola_isLift bodyCapPatch ⊤ interiorCoordinateEquiv _ referenceBodyLift_spec
  | interiorFaceDiagonal => exact InteriorFace.faceLift_isQuarticLift
  | singleRidge => exact (referenceZero_specs Boundary.singleRidgePatch).1
  | boundaryDiagonal => exact fun g =>
      ⟨Boundary.boundaryDiagonalLift_admissible g, Boundary.boundaryDiagonalLift_support g,
        Boundary.boundaryDiagonalLift_target g, Boundary.boundaryDiagonalLift_other g⟩
  | boundaryCoordinate => exact fun g =>
      ⟨Boundary.boundaryCoordinateLift_admissible g, Boundary.boundaryCoordinateLift_support g,
        Boundary.boundaryCoordinateLift_target g, Boundary.boundaryCoordinateLift_other g⟩
  | doubleRidge =>
    exact piola_isLift Boundary.ridgeSourcePatch ⊤ ridgeRotationEquiv _
      Boundary.ridgeSource_isQuarticLift

theorem referenceRepair_spec (c : ReferenceGeometry) :
    IsQuarticRepair (referencePatch c) (referenceCompatibility c)
      (referenceLift c) (referenceRepair c) := by
  cases c with
  | bodyDiagonal => exact referenceBodyRepair_spec
  | interiorCoordinate =>
    exact piola_isRepair bodyCapPatch ⊤ interiorCoordinateEquiv
      (by rw [interiorCoordinateEquiv_det]; norm_num) _ _ referenceBodyRepair_spec
  | interiorFaceDiagonal => exact InteriorFace.faceRepair_isQuarticRepair
  | singleRidge => exact (referenceZero_specs Boundary.singleRidgePatch).2
  | boundaryDiagonal => exact fun g =>
      ⟨Boundary.admissible_zero _, Boundary.zero_all_edge_traces _,
        (momentsLinearMap Boundary.boundaryDiagonalPatch).map_zero.trans
          (Boundary.boundaryDiagonalLift_moments_zero
            Boundary.diagonalAField_moments_zero Boundary.diagonalBField_moments_zero g).symm⟩
  | boundaryCoordinate => exact fun g =>
      ⟨Boundary.boundaryCoordinateRepair_admissible g,
        Boundary.boundaryCoordinateRepair_all_edges g, Boundary.boundaryCoordinateRepair_moments g⟩
  | doubleRidge =>
    exact piola_isRepair Boundary.ridgeSourcePatch ⊤ ridgeRotationEquiv
      (by rw [ridgeRotationEquiv_det]; norm_num) _ _ Boundary.ridgeSourceRepair_isQuarticRepair

#print axioms referenceLift_spec
#print axioms referenceRepair_spec
end LeanProject.Algebraic
