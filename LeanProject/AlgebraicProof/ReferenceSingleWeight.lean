import LeanProject.AlgebraicProof.ReferenceWeightData
import LeanProject.QuarticProof.BoundaryZero
import LeanProject.QuarticProof.BoundaryDegrees

noncomputable section
open LeanProject.Quartic
open LeanProject.Quartic.Boundary
open MvPolynomial

namespace LeanProject.Algebraic

theorem single_weight_target : ∀ (_i : Fin 1) (t : ℝ),
    MvPolynomial.eval (segmentPoint singleRidgePatch.A singleRidgePatch.B t)
      (X 2-X 1 : Poly) = t := by
  norm_num [Fin.forall_fin_succ, singleRidgePatch, segmentPoint,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem single_target_preliminary :
    ∀ i, singleRidgePatch.targetCells i ∈ singleRidgePatch.preliminaryCells := by
  norm_num [Fin.forall_fin_succ, singleRidgePatch]

theorem single_target_vertices : ∀ a, ∃ i j : Fin 4, i ≠ j ∧
    singleRidgePatch.vertices (singleRidgePatch.targetCells a) i = singleRidgePatch.A ∧
      singleRidgePatch.vertices (singleRidgePatch.targetCells a) j = singleRidgePatch.B := by
  norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, singleRidgePatch,
    Fin.ext_iff, -Fin.val_eq_zero_iff, funext_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

def singleReferenceWeight :
    ReferenceWeightData singleRidgePatch ⊥ (0 : EdgeData ⊥ →ₗ[ℝ] Field 1) where
  b := fun _ => X 2-X 1
  degree := fun _ => degree_X_sub_X 2 1
  agrees := fun _ _ _ _ _ => rfl
  target := fun i t _ => single_weight_target i t
  edges := fun _ _ _ _ _ _ _ => funext fun _ => map_zero (MvPolynomial.eval _)
  support := fun _ _ _ K hK => False.elim (hK ⟨K,rfl⟩)
  hpre := single_target_preliminary
  target_vertices := single_target_vertices

#print axioms singleReferenceWeight

end LeanProject.Algebraic
