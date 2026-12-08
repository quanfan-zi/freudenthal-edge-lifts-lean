import LeanProject.QuarticProof.AffinePatch
import LeanProject.QuarticProof.BoundaryTemplates

noncomputable section
namespace LeanProject.Quartic

def ridgeRotationLinearEquiv : Point ≃ₗ[ℝ] Point where
  toFun x := ![x 2, x 0, x 1]
  invFun x := ![x 1, x 2, x 0]
  left_inv x := by ext j; fin_cases j <;> rfl
  right_inv x := by ext j; fin_cases j <;> rfl
  map_add' x y := by ext j; fin_cases j <;> rfl
  map_smul' c x := by ext j; fin_cases j <;> rfl

def ridgeRotationEquiv : Point ≃ᵃ[ℝ] Point := ridgeRotationLinearEquiv.toAffineEquiv

theorem ridgeRotationEquiv_apply (x : Point) :
    ridgeRotationEquiv x = Boundary.ridgeRotation x := rfl

theorem ridgeRotationEquiv_det :
    LinearMap.det ridgeRotationEquiv.toAffineMap.linear = 1 := by
  norm_num [← LinearMap.det_toMatrix', LinearMap.toMatrix'_apply, Matrix.det_fin_three,
    ridgeRotationEquiv, LinearEquiv.toAffineEquiv, ridgeRotationLinearEquiv, Pi.single_apply,
    Matrix.cons_val_two, Fin.ext_iff]

def interiorCoordinateLinearEquiv : Point ≃ₗ[ℝ] Point where
  toFun x := ![x 1 - x 2, -x 0 + x 1, x 1]
  invFun x := ![x 2 - x 1, x 2, x 2 - x 0]
  left_inv x := by ext j; fin_cases j <;> simp <;> ring
  right_inv x := by ext j; fin_cases j <;> simp <;> ring
  map_add' x y := by ext j; fin_cases j <;> simp <;> ring
  map_smul' c x := by ext j; fin_cases j <;> simp [smul_eq_mul] <;> ring

def interiorCoordinateEquiv : Point ≃ᵃ[ℝ] Point :=
  AffineEquiv.mk' (fun x => ![1 + x 1 - x 2, 1 - x 0 + x 1, x 1])
    interiorCoordinateLinearEquiv 0 (fun x => by
      ext j; fin_cases j <;> simp [interiorCoordinateLinearEquiv] <;> ring)

theorem interiorCoordinateEquiv_apply (x : Point) :
    interiorCoordinateEquiv x = ![1 + x 1 - x 2, 1 - x 0 + x 1, x 1] := rfl

theorem interiorCoordinateEquiv_det :
    LinearMap.det interiorCoordinateEquiv.toAffineMap.linear = 1 := by
  norm_num [← LinearMap.det_toMatrix', LinearMap.toMatrix'_apply, Matrix.det_fin_three,
    interiorCoordinateEquiv, AffineEquiv.mk', interiorCoordinateLinearEquiv, Pi.single_apply,
    Matrix.cons_val_two, Fin.ext_iff]

def interiorCoordinatePatch : Patch 8 6 := affinePatch bodyCapPatch interiorCoordinateEquiv

def InteriorCoordinateStatement : Prop := QuarticLiftRepairStatement interiorCoordinatePatch ⊤

theorem interiorCoordinatePatch_endpoints :
    interiorCoordinatePatch.A = ![1, 1, 0] ∧
      interiorCoordinatePatch.B = ![1, 1, 1] := by
  constructor <;> ext j <;> fin_cases j <;> norm_num
    [interiorCoordinatePatch, affinePatch, interiorCoordinateEquiv_apply,
      bodyCapPatch, bodyA, bodyB, Matrix.cons_val_two]

#print axioms ridgeRotationEquiv_det
#print axioms interiorCoordinateEquiv_det

end LeanProject.Quartic
