import LeanProject.AlgebraicProof.FacePairReorder
import LeanProject.QuarticProof.BoundaryTemplates

noncomputable section
open LeanProject.Quartic
open LeanProject.Quartic.Boundary

namespace LeanProject.Algebraic

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Indices 0,1,2 refer to the diagonal face, coordinate face C3, and coordinate face C4. -/
def boundaryPairPlusVertices : Fin 3 → Fin 4 → Point :=
  ![fun j => boundaryDiagonalPatch.vertices 0 (![0,2,3,1] j),
    fun j => boundaryCoordinatePatch.vertices 0 (![2,3,1,0] j),
    fun j => boundaryCoordinatePatch.vertices 1 (![0,3,1,2] j)]

def boundaryPairMinusVertices : Fin 3 → Fin 4 → Point :=
  ![fun j => boundaryDiagonalPatch.vertices 1 (![0,2,3,1] j),
    fun j => boundaryCoordinatePatch.vertices 1 (![0,3,2,1] j),
    fun j => boundaryCoordinatePatch.vertices 2 (![0,3,1,2] j)]

def boundaryPairPlusDirection : Fin 3 → Point → Point :=
  ![fun d => ![d 2,-d 0+d 2,-d 0+d 1],
    fun d => ![-d 0+d 2,-d 0-d 1+d 2,-d 1+d 2],
    fun d => ![d 2,-d 0+d 2,-d 1+d 2]]

def boundaryPairMinusDirection : Fin 3 → Point → Point :=
  ![fun d => ![d 1,-d 0+d 1,-d 0+d 2],
    fun d => ![d 2,d 0-d 1+d 2,-d 1+d 2],
    fun d => ![d 2,-d 1+d 2,-d 0+d 2]]

theorem boundaryPair_plus_inverse (i : Fin 3) (d : Point) :
    (tetraAffine (boundaryPairPlusVertices i)).linear (boundaryPairPlusDirection i d) = d := by
  funext j
  fin_cases i <;> fin_cases j
  all_goals norm_num [tetraAffine, boundaryPairPlusVertices, boundaryPairPlusDirection,
    boundaryDiagonalPatch, boundaryCoordinatePatch, smul_eq_mul,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  all_goals ring
  all_goals rfl

theorem boundaryPair_minus_inverse (i : Fin 3) (d : Point) :
    (tetraAffine (boundaryPairMinusVertices i)).linear (boundaryPairMinusDirection i d) = d := by
  funext j
  fin_cases i <;> fin_cases j
  all_goals norm_num [tetraAffine, boundaryPairMinusVertices, boundaryPairMinusDirection,
    boundaryDiagonalPatch, boundaryCoordinatePatch, smul_eq_mul,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  all_goals ring
  all_goals rfl

theorem boundaryPair_plus_det : ∀ i : Fin 3,
    |LinearMap.det (tetraAffine (boundaryPairPlusVertices i)).linear| = 1 := by
  norm_num [Fin.forall_fin_succ, ← LinearMap.det_toMatrix', tetraAffine,
    LinearMap.toMatrix'_apply, Matrix.det_fin_three, boundaryPairPlusVertices,
    boundaryDiagonalPatch, boundaryCoordinatePatch, smul_eq_mul, Pi.single_apply,
    Fin.ext_iff, -Fin.val_eq_zero_iff, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]

theorem boundaryPair_minus_det : ∀ i : Fin 3,
    |LinearMap.det (tetraAffine (boundaryPairMinusVertices i)).linear| = 1 := by
  norm_num [Fin.forall_fin_succ, ← LinearMap.det_toMatrix', tetraAffine,
    LinearMap.toMatrix'_apply, Matrix.det_fin_three, boundaryPairMinusVertices,
    boundaryDiagonalPatch, boundaryCoordinatePatch, smul_eq_mul, Pi.single_apply,
    Fin.ext_iff, -Fin.val_eq_zero_iff, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]

theorem boundaryPair_opposite (i : Fin 3) (d : Point) :
    (boundaryPairPlusDirection i d 2-boundaryPairPlusDirection i d 1) +
      (boundaryPairMinusDirection i d 2-boundaryPairMinusDirection i d 1) = 0 := by
  fin_cases i
  all_goals norm_num [boundaryPairPlusDirection, boundaryPairMinusDirection,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

end LeanProject.Algebraic
