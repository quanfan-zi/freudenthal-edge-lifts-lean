import LeanProject.QuarticProof.BodyTheorem
import LeanProject.QuarticProof.PiolaStatements
import LeanProject.QuarticProof.ReferenceTransforms

noncomputable section
namespace LeanProject.Quartic

theorem interiorCoordinate_proved : InteriorCoordinateStatement :=
  quarticStatement_affine bodyCapPatch ⊤ interiorCoordinateEquiv
    (by rw [interiorCoordinateEquiv_det]; norm_num) bodyDiagonalQuartic

def interiorCoordinatePatchX : Patch 8 6 :=
  affinePatch interiorCoordinatePatch ridgeRotationEquiv

def interiorCoordinatePatchY : Patch 8 6 :=
  affinePatch interiorCoordinatePatchX ridgeRotationEquiv

theorem interiorCoordinateX_proved : QuarticLiftRepairStatement interiorCoordinatePatchX ⊤ :=
  quarticStatement_affine interiorCoordinatePatch ⊤ ridgeRotationEquiv
    (by rw [ridgeRotationEquiv_det]; norm_num) interiorCoordinate_proved

theorem interiorCoordinateY_proved : QuarticLiftRepairStatement interiorCoordinatePatchY ⊤ :=
  quarticStatement_affine interiorCoordinatePatchX ⊤ ridgeRotationEquiv
    (by rw [ridgeRotationEquiv_det]; norm_num) interiorCoordinateX_proved

/-- The same construction is transported by every volume-preserving affine equivalence. -/
theorem bodyDiagonal_affine_proved (e : Point ≃ᵃ[ℝ] Point)
    (hdet : |LinearMap.det e.toAffineMap.linear| = 1) :
    QuarticLiftRepairStatement (affinePatch bodyCapPatch e) ⊤ :=
  quarticStatement_affine bodyCapPatch ⊤ e hdet bodyDiagonalQuartic

#print axioms interiorCoordinate_proved
#print axioms interiorCoordinateX_proved
#print axioms interiorCoordinateY_proved

end LeanProject.Quartic
