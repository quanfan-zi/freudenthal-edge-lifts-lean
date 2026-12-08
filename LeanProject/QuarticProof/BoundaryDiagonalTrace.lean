import LeanProject.QuarticProof.BoundaryDiagonal
import LeanProject.QuarticProof.Integrals

noncomputable section

namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 10000

theorem diagonal_isTargetEdge :
    ∀ K i j, IsTargetEdge boundaryDiagonalPatch K i j ↔
      (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by
  norm_num [Fin.forall_fin_succ, IsTargetEdge, boundaryDiagonalPatch,
    funext_iff, Matrix.cons_val_two, Matrix.cons_val_three, Fin.succ]
  decide

theorem diagonal_nontarget_pairs {K : Fin 2} {i j : Fin 4}
    (h : ¬ IsTargetEdge boundaryDiagonalPatch K i j) :
    ¬ (i = 0 ∧ j = 2) ∧ ¬ (i = 2 ∧ j = 0) :=
  not_or.mp (h ∘ (diagonal_isTargetEdge K i j).mpr)

theorem diagonalAField_other :
    HasZeroOtherEdgeTraces boundaryDiagonalPatch diagonalAField :=
  fun K i j _ h t _ => (diagonalAField_edge_formula t K i j).trans
    (by simp [(diagonal_nontarget_pairs h).1, (diagonal_nontarget_pairs h).2])

theorem diagonalBField_other :
    HasZeroOtherEdgeTraces boundaryDiagonalPatch diagonalBField :=
  fun K i j _ h t _ => (diagonalBField_edge_formula t K i j).trans
    (by simp [(diagonal_nontarget_pairs h).1, (diagonal_nontarget_pairs h).2])

theorem boundaryDiagonalLift_degree (g : EdgeData diagonalCompatibility) :
    HasDegreeAtMostFour (boundaryDiagonalLift g) :=
  field_degree_add
    (field_degree_smul diagonalAField_degree (diagonalCoeffA g))
    (field_degree_smul diagonalBField_degree (diagonalCoeffB g))

theorem boundary_divergenceValue_add {n : ℕ} (v w : Field n) (K : Fin n) (x : Point) :
    divergenceValue (v + w) K x = divergenceValue v K x + divergenceValue w K x := by
  simp [divergenceValue, divergence_add]

theorem boundary_divergenceValue_smul {n : ℕ} (c : ℝ) (v : Field n)
    (K : Fin n) (x : Point) :
    divergenceValue (c • v) K x = c * divergenceValue v K x := by
  simp [divergenceValue, divergence_smul]

theorem diagonalCompatibility_eval (z : diagonalCompatibility) (i : Fin 2) :
    (z : Fin 2 → ℝ) i = (z : Fin 2 → ℝ) 0 :=
  Fin.cases rfl (Fin.cases (diagonalCompatibility_eq z).symm (fun j => Fin.elim0 j)) i

@[simp] theorem boundaryDiagonalLift_apply (g : EdgeData diagonalCompatibility) :
    boundaryDiagonalLift g = diagonalCoeffA g • diagonalAField +
      diagonalCoeffB g • diagonalBField := rfl

theorem boundaryDiagonalLift_target (g : EdgeData diagonalCompatibility) :
    HasTargetTrace boundaryDiagonalPatch (boundaryDiagonalLift g) g :=
  fun i t _ => by
    simp [boundary_divergenceValue_add, boundary_divergenceValue_smul,
      diagonalAField_target, diagonalBField_target, prescribedTrace,
      diagonalCoeffA, diagonalCoeffB, diagonalCompatibility_eval, mul_assoc]

theorem boundaryDiagonalLift_other (g : EdgeData diagonalCompatibility) :
    HasZeroOtherEdgeTraces boundaryDiagonalPatch (boundaryDiagonalLift g) :=
  fun K i j hij hn t ht => by
    simp [boundary_divergenceValue_add, boundary_divergenceValue_smul,
      diagonalAField_other K i j hij hn t ht, diagonalBField_other K i j hij hn t ht]

theorem diagonal_all_preliminary :
    ∀ K : Fin 2, K ∈ boundaryDiagonalPatch.preliminaryCells := by
  decide

theorem boundaryDiagonalLift_support (g : EdgeData diagonalCompatibility) :
    SupportedOnPreliminaryPatch boundaryDiagonalPatch (boundaryDiagonalLift g) :=
  fun K h => (h (diagonal_all_preliminary K)).elim

#print axioms boundaryDiagonalLift_target
#print axioms boundaryDiagonalLift_other

end LeanProject.Quartic.Boundary
