import LeanProject.QuarticProof.InteriorFaceBoundary
import LeanProject.QuarticProof.InteriorFaceLiftTraces
import LeanProject.QuarticProof.InteriorFaceMoments

noncomputable section
open scoped BigOperators
namespace LeanProject.Quartic.InteriorFace

theorem faceLift_admissible (g : EdgeData faceCompatibility) :
    IsAdmissibleQuarticField facePatch (faceLift g) := by
  simpa only [faceLift, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.smulRight_apply] using
    (Boundary.admissible_sum facePatch Finset.univ
      (fun i : Fin 4 => faceCoeffA i g • faceEndpointA i + faceCoeffB i g • faceEndpointB i)
      (fun i _ => Boundary.admissible_add facePatch
        (Boundary.admissible_smul facePatch (faceEndpointA_admissible i) (faceCoeffA i g))
        (Boundary.admissible_smul facePatch (faceEndpointB_admissible i) (faceCoeffB i g))))

theorem faceLift_support (g : EdgeData faceCompatibility) :
    SupportedOnPreliminaryPatch facePatch (faceLift g) := by
  intro K h
  exact False.elim (h (Finset.mem_univ K))

theorem faceRepair_admissible (g : EdgeData faceCompatibility) :
    IsAdmissibleQuarticField facePatch (faceRepair g) := by
  change IsAdmissibleQuarticField facePatch (0 : Field 4)
  exact Boundary.admissible_zero facePatch

theorem faceRepair_all_edges (g : EdgeData faceCompatibility) :
    HasZeroAllEdgeTraces facePatch (faceRepair g) := by
  change HasZeroAllEdgeTraces facePatch (0 : Field 4)
  exact (allEdgeZeroSubmodule facePatch).zero_mem

theorem faceRepair_moments (g : EdgeData faceCompatibility) :
    moments facePatch (faceRepair g) = moments facePatch (faceLift g) := by
  change moments facePatch (0 : Field 4) = moments facePatch (faceLift g)
  rw [faceLift_moments_zero]
  exact (momentsLinearMap facePatch).map_zero

theorem faceLift_isQuarticLift : IsQuarticLift facePatch faceCompatibility faceLift :=
  fun g => ⟨faceLift_admissible g, faceLift_support g, faceLift_target g, faceLift_other g⟩

theorem faceRepair_isQuarticRepair :
    IsQuarticRepair facePatch faceCompatibility faceLift faceRepair :=
  fun g => ⟨faceRepair_admissible g, faceRepair_all_edges g, faceRepair_moments g⟩

/-- The complete four-tetrahedron construction, with actual polynomial fields and Lebesgue moments. -/
theorem interiorFace_proved : InteriorFaceStatement :=
  ⟨faceLift, faceRepair, faceLift_isQuarticLift, faceRepair_isQuarticRepair⟩

#print axioms faceLift_isQuarticLift
#print axioms faceRepair_isQuarticRepair
#print axioms interiorFace_proved

end LeanProject.Quartic.InteriorFace
