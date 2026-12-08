import LeanProject.QuarticProof.ReferenceTransforms
import LeanProject.QuarticProof.BoundaryRidgeFields

noncomputable section
namespace LeanProject.Quartic.Boundary

theorem ridgeSource_rotated_patch :
    affinePatch ridgeSourcePatch ridgeRotationEquiv = doubleRidgePatch := by
  rfl

#print axioms ridgeSource_rotated_patch
end LeanProject.Quartic.Boundary
