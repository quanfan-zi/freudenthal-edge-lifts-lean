import LeanProject.AlgebraicProof.DominoData
import LeanProject.QuarticProof.BodyFields
import LeanProject.QuarticProof.InteriorFaceFields
import LeanProject.QuarticProof.BoundaryRidgeFields

noncomputable section
open LeanProject.Quartic
open LeanProject.Quartic.Boundary

namespace LeanProject.Algebraic

set_option maxRecDepth 10000

def bodyDominoOrder : Fin 6 ↪ Fin 8 := ⟨![5,4,3,2,1,0], by decide⟩
def faceDominoOrder : Fin 4 ↪ Fin 4 := ⟨![3,2,1,0], by decide⟩
def diagonalDominoOrder : Fin 2 ↪ Fin 2 := Function.Embedding.refl _
def coordinateDominoOrder : Fin 3 ↪ Fin 6 := Fin.castLEEmb (by decide : 3 ≤ 6)
def ridgeSourceDominoOrder : Fin 3 ↪ Fin 8 := ⟨![3,2,1], by decide⟩

theorem bodyDominoOrder_covers : ∀ K,
    K ∈ bodyCapPatch.preliminaryCells ↔ K ∈ Set.range bodyDominoOrder := by
  norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Set.mem_range, bodyDominoOrder,
    bodyCapPatch, Fin.ext_iff, -Fin.val_eq_zero_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]

theorem faceDominoOrder_covers : ∀ K,
    K ∈ InteriorFace.facePatch.preliminaryCells ↔ K ∈ Set.range faceDominoOrder := by
  norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Set.mem_range, faceDominoOrder,
    InteriorFace.facePatch, Fin.ext_iff, -Fin.val_eq_zero_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

theorem diagonalDominoOrder_covers : ∀ K,
    K ∈ boundaryDiagonalPatch.preliminaryCells ↔ K ∈ Set.range diagonalDominoOrder := by
  norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Set.mem_range, diagonalDominoOrder,
    boundaryDiagonalPatch, Fin.ext_iff, -Fin.val_eq_zero_iff]

theorem coordinateDominoOrder_covers : ∀ K,
    K ∈ boundaryCoordinatePatch.preliminaryCells ↔ K ∈ Set.range coordinateDominoOrder := by
  norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Set.mem_range, coordinateDominoOrder,
    boundaryCoordinatePatch, Fin.castLE, Fin.ext_iff, -Fin.val_eq_zero_iff]

theorem ridgeSourceDominoOrder_covers : ∀ K,
    K ∈ ridgeSourcePatch.preliminaryCells ↔ K ∈ Set.range ridgeSourceDominoOrder := by
  norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Set.mem_range, ridgeSourceDominoOrder,
    ridgeSourcePatch, Fin.ext_iff, -Fin.val_eq_zero_iff,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

#print axioms bodyDominoOrder_covers
#print axioms faceDominoOrder_covers
#print axioms diagonalDominoOrder_covers
#print axioms coordinateDominoOrder_covers
#print axioms ridgeSourceDominoOrder_covers

end LeanProject.Algebraic
