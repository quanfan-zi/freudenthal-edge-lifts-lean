import LeanProject.QuarticProof.BoundaryTemplates
import LeanProject.QuarticProof.BoundaryDegrees

noncomputable section

open scoped BigOperators
open MvPolynomial

namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 10000

/-- Global identifiers A=0, B=1, E1=2, E2=3, E3=4. -/
def diagonalVertexIds : Fin 2 → Fin 4 → Fin 5 :=
  ![![0, 2, 1, 4], ![0, 3, 1, 4]]

def diagonalGlobalVertices : Fin 5 → Point :=
  ![![0, 0, 0], ![0, 1, 1], ![0, 0, 1], ![0, 1, 0], ![1, 1, 1]]

/-- The actual affine barycentric polynomials, with zero at absent vertices. -/
def diagonalLambda : Fin 2 → Fin 5 → Poly :=
  ![![1 - X 2, X 1 - X 0, X 2 - X 1, 0, X 0],
    ![1 - X 1, X 2 - X 0, 0, X 1 - X 2, X 0]]

def diagonalAField : Field 2 :=
  faceField diagonalLambda 0 1 4 (dirX + dirY + dirZ)

def diagonalBField : Field 2 :=
  faceField diagonalLambda 1 0 4 dirX

def diagonalCoeffA : EdgeData diagonalCompatibility →ₗ[ℝ] ℝ where
  toFun := fun g => (g.1 : Fin 2 → ℝ) 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def diagonalCoeffB : EdgeData diagonalCompatibility →ₗ[ℝ] ℝ where
  toFun := fun g => (g.2 : Fin 2 → ℝ) 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def boundaryDiagonalLift : EdgeData diagonalCompatibility →ₗ[ℝ] Field 2 :=
  diagonalCoeffA.smulRight diagonalAField + diagonalCoeffB.smulRight diagonalBField

theorem diagonalCompatibility_eq (z : diagonalCompatibility) :
    (z : Fin 2 → ℝ) 0 = (z : Fin 2 → ℝ) 1 := by
  exact sub_eq_zero.mp z.property

theorem diagonalLambda_degree :
    ∀ K a, (diagonalLambda K a).totalDegree ≤ 1 := by
  simp [diagonalLambda, Fin.forall_fin_succ]

theorem diagonalAField_degree : HasDegreeAtMostFour diagonalAField :=
  faceField_degree diagonalLambda diagonalLambda_degree 0 1 4 (dirX + dirY + dirZ)

theorem diagonalBField_degree : HasDegreeAtMostFour diagonalBField :=
  faceField_degree diagonalLambda diagonalLambda_degree 1 0 4 dirX

theorem diagonalAField_target (K : Fin 2) (t : ℝ) :
    divergenceValue diagonalAField K
      (segmentPoint boundaryDiagonalPatch.A boundaryDiagonalPatch.B t) =
      (1 - t) ^ 2 * t := by
  fin_cases K
  all_goals simp [divergenceValue, divergence, diagonalAField, faceField,
    diagonalLambda, dirX, dirY, dirZ, boundaryDiagonalPatch, segmentPoint,
    Fin.sum_univ_succ]

theorem diagonalBField_target (K : Fin 2) (t : ℝ) :
    divergenceValue diagonalBField K
      (segmentPoint boundaryDiagonalPatch.A boundaryDiagonalPatch.B t) =
      (1 - t) * t ^ 2 := by
  fin_cases K
  all_goals simp [divergenceValue, divergence, diagonalBField, faceField,
    diagonalLambda, dirX, boundaryDiagonalPatch, segmentPoint,
    Fin.sum_univ_succ]
  all_goals ring

theorem diagonalLambda_vertex :
    ∀ K i a, MvPolynomial.eval (boundaryDiagonalPatch.vertices K i)
      (diagonalLambda K a) = if diagonalVertexIds K i = a then 1 else 0 := by
  norm_num [Fin.forall_fin_succ, boundaryDiagonalPatch, diagonalLambda,
    diagonalVertexIds, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Fin.succ]
  decide

theorem diagonalAField_edge_formula (t : ℝ) :
    ∀ K i j, divergenceValue diagonalAField K
      (segmentPoint (boundaryDiagonalPatch.vertices K i)
        (boundaryDiagonalPatch.vertices K j) t) =
      if i = 0 ∧ j = 2 then (1 - t) ^ 2 * t
      else if i = 2 ∧ j = 0 then t ^ 2 * (1 - t) else 0 := by
  norm_num [Fin.forall_fin_succ, divergenceValue, divergence, diagonalAField,
    faceField, diagonalLambda, dirX, dirY, dirZ, boundaryDiagonalPatch,
    segmentPoint, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Fin.succ, Pi.single_apply]
  norm_num [Fin.ext_iff, mul_comm]

theorem diagonalBField_edge_formula (t : ℝ) :
    ∀ K i j, divergenceValue diagonalBField K
      (segmentPoint (boundaryDiagonalPatch.vertices K i)
        (boundaryDiagonalPatch.vertices K j) t) =
      if i = 0 ∧ j = 2 then (1 - t) * t ^ 2
      else if i = 2 ∧ j = 0 then t * (1 - t) ^ 2 else 0 := by
  norm_num [Fin.forall_fin_succ, divergenceValue, divergence, diagonalBField,
    faceField, diagonalLambda, dirX, boundaryDiagonalPatch,
    segmentPoint, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Fin.succ, Pi.single_apply]
  norm_num [Fin.ext_iff, mul_comm]

#print axioms diagonalLambda_vertex
#print axioms diagonalAField_edge_formula
#print axioms diagonalBField_edge_formula

end LeanProject.Quartic.Boundary
