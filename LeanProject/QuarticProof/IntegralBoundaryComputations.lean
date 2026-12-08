import LeanProject.QuarticProof.IntegralAffine
import LeanProject.QuarticProof.IntegralCalculations
import LeanProject.QuarticProof.BoundaryDiagonal

noncomputable section

open MeasureTheory MvPolynomial
open scoped BigOperators

namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem boundaryDiagonal_abs_det :
    ∀ K : Fin 2,
      |LinearMap.det (tetraAffine (boundaryDiagonalPatch.vertices K)).linear| = 1 := by
  norm_num [Fin.forall_fin_succ, ← LinearMap.det_toMatrix', tetraAffine,
    LinearMap.toMatrix'_apply, Matrix.det_fin_three, boundaryDiagonalPatch,
    smul_eq_mul, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Pi.single_apply, Fin.ext_iff]

def diagonalReferenceA : Poly :=
  (X 0 - X 1) * (1 - X 0) * (1 - X 0 - 2 * X 1 + 2 * X 2)

def diagonalReferenceB : Poly :=
  (1 - X 0) * (X 0 - X 1) * (X 0 - 3 * X 1 + 2 * X 2)

theorem diagonalAField_pullback :
    ∀ K : Fin 2,
      tetraPullback (boundaryDiagonalPatch.vertices K) (divergence diagonalAField K) =
        diagonalReferenceA := by
  norm_num [Fin.forall_fin_succ, tetraPullback, tetraCoordinatePolynomial,
    divergence, diagonalAField, faceField, diagonalLambda,
    dirX, dirY, dirZ, boundaryDiagonalPatch, diagonalReferenceA,
    Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Pi.single_apply,
    Fin.ext_iff, map_ofNat]
  constructor
  all_goals ring

theorem diagonalBField_pullback :
    ∀ K : Fin 2,
      tetraPullback (boundaryDiagonalPatch.vertices K) (divergence diagonalBField K) =
        diagonalReferenceB := by
  norm_num [Fin.forall_fin_succ, tetraPullback, tetraCoordinatePolynomial,
    divergence, diagonalBField, faceField, diagonalLambda,
    dirX, dirY, dirZ, boundaryDiagonalPatch, diagonalReferenceB,
    Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Pi.single_apply,
    Fin.ext_iff, map_ofNat]
  ring

def diagonalExpansionA : Poly :=
  (C (-1 : ℝ) * X 0 ^ 0 * X 1 ^ 1 * X 2 ^ 0) +
  (C (-2 : ℝ) * X 0 ^ 0 * X 1 ^ 1 * X 2 ^ 1) +
  (C (2 : ℝ) * X 0 ^ 0 * X 1 ^ 2 * X 2 ^ 0) +
  (C (1 : ℝ) * X 0 ^ 1 * X 1 ^ 0 * X 2 ^ 0) +
  (C (2 : ℝ) * X 0 ^ 1 * X 1 ^ 0 * X 2 ^ 1) +
  (C (2 : ℝ) * X 0 ^ 1 * X 1 ^ 1 * X 2 ^ 1) +
  (C (-2 : ℝ) * X 0 ^ 1 * X 1 ^ 2 * X 2 ^ 0) +
  (C (-2 : ℝ) * X 0 ^ 2 * X 1 ^ 0 * X 2 ^ 0) +
  (C (-2 : ℝ) * X 0 ^ 2 * X 1 ^ 0 * X 2 ^ 1) +
  (C (1 : ℝ) * X 0 ^ 2 * X 1 ^ 1 * X 2 ^ 0) +
  (C (1 : ℝ) * X 0 ^ 3 * X 1 ^ 0 * X 2 ^ 0)

def diagonalExpansionB : Poly :=
  (C (-2 : ℝ) * X 0 ^ 0 * X 1 ^ 1 * X 2 ^ 1) +
  (C (3 : ℝ) * X 0 ^ 0 * X 1 ^ 2 * X 2 ^ 0) +
  (C (2 : ℝ) * X 0 ^ 1 * X 1 ^ 0 * X 2 ^ 1) +
  (C (-4 : ℝ) * X 0 ^ 1 * X 1 ^ 1 * X 2 ^ 0) +
  (C (2 : ℝ) * X 0 ^ 1 * X 1 ^ 1 * X 2 ^ 1) +
  (C (-3 : ℝ) * X 0 ^ 1 * X 1 ^ 2 * X 2 ^ 0) +
  (C (1 : ℝ) * X 0 ^ 2 * X 1 ^ 0 * X 2 ^ 0) +
  (C (-2 : ℝ) * X 0 ^ 2 * X 1 ^ 0 * X 2 ^ 1) +
  (C (4 : ℝ) * X 0 ^ 2 * X 1 ^ 1 * X 2 ^ 0) +
  (C (-1 : ℝ) * X 0 ^ 3 * X 1 ^ 0 * X 2 ^ 0)

theorem diagonalReferenceA_expansion : diagonalReferenceA = diagonalExpansionA := by
  norm_num [diagonalReferenceA, diagonalExpansionA, map_ofNat]
  ring

theorem diagonalReferenceB_expansion : diagonalReferenceB = diagonalExpansionB := by
  norm_num [diagonalReferenceB, diagonalExpansionB, map_ofNat]
  ring

theorem diagonalExpansionA_formula : polynomialMomentFormula diagonalExpansionA = 0 := by
  norm_num only [diagonalExpansionA, map_add, polynomialMomentFormula_Cxyz]

theorem diagonalExpansionB_formula : polynomialMomentFormula diagonalExpansionB = 0 := by
  norm_num only [diagonalExpansionB, map_add, polynomialMomentFormula_Cxyz]

theorem diagonalReferenceA_formula : polynomialMomentFormula diagonalReferenceA = 0 := by
  exact (congrArg polynomialMomentFormula diagonalReferenceA_expansion).trans
    diagonalExpansionA_formula

theorem diagonalReferenceB_formula : polynomialMomentFormula diagonalReferenceB = 0 := by
  exact (congrArg polynomialMomentFormula diagonalReferenceB_expansion).trans
    diagonalExpansionB_formula

theorem diagonalAField_moments_apply (K : Fin 2) :
    moments boundaryDiagonalPatch diagonalAField K = 0 := by
  exact (moments_eq_formula_of_abs_det_one boundaryDiagonalPatch diagonalAField K
    (boundaryDiagonal_abs_det K)).trans
      ((congrArg polynomialMomentFormula (diagonalAField_pullback K)).trans
        diagonalReferenceA_formula)

theorem diagonalBField_moments_apply (K : Fin 2) :
    moments boundaryDiagonalPatch diagonalBField K = 0 := by
  exact (moments_eq_formula_of_abs_det_one boundaryDiagonalPatch diagonalBField K
    (boundaryDiagonal_abs_det K)).trans
      ((congrArg polynomialMomentFormula (diagonalBField_pullback K)).trans
        diagonalReferenceB_formula)

theorem diagonalAField_moments_zero : moments boundaryDiagonalPatch diagonalAField = 0 := by
  exact funext diagonalAField_moments_apply

theorem diagonalBField_moments_zero : moments boundaryDiagonalPatch diagonalBField = 0 := by
  exact funext diagonalBField_moments_apply

#print axioms diagonalAField_moments_zero
#print axioms diagonalBField_moments_zero

end LeanProject.Quartic.Boundary
