import LeanProject.QuarticProof.BoundaryRidgeTraces
import LeanProject.QuarticProof.BoundaryRidgeRepair
import LeanProject.QuarticProof.BoundaryRidgeGeometry
import LeanProject.QuarticProof.PiolaStatements

noncomputable section
namespace LeanProject.Quartic.Boundary

theorem ridgeSource_isQuarticLift : IsQuarticLift ridgeSourcePatch ⊤ ridgeSourceLift :=
  fun g => ⟨ridgeSourceLift_admissible g, ridgeSourceLift_support g,
    ridgeSourceLift_target g, ridgeSourceLift_other g⟩

theorem ridgeSource_proved : QuarticLiftRepairStatement ridgeSourcePatch ⊤ :=
  ⟨ridgeSourceLift, ridgeSourceRepair, ridgeSource_isQuarticLift,
    ridgeSourceRepair_isQuarticRepair⟩

/-- Appendix A.4: the two-tetrahedron ridge, after the specified cyclic rotation. -/
theorem doubleRidge_proved : DoubleRidgeStatement := by
  change QuarticLiftRepairStatement doubleRidgePatch ⊤
  rw [← ridgeSource_rotated_patch]
  exact quarticStatement_affine ridgeSourcePatch ⊤ ridgeRotationEquiv
    (by rw [ridgeRotationEquiv_det]; norm_num) ridgeSource_proved

#print axioms ridgeSource_proved
#print axioms doubleRidge_proved
end LeanProject.Quartic.Boundary
