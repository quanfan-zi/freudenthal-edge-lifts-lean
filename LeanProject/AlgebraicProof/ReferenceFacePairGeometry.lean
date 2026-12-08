import LeanProject.AlgebraicProof.FacePairReorder
import LeanProject.QuarticProof.InteriorFaceFields

noncomputable section
open LeanProject.Quartic
open LeanProject.Quartic.InteriorFace

namespace LeanProject.Algebraic

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def facePairPlusVertices (i : Fin 4) : Fin 4 → Point := facePatch.vertices i

def facePairMinusVertices (i : Fin 4) : Fin 4 → Point :=
  fun j => facePatch.vertices (facePrev i) (![0,1,3,2] j)

def facePairPlusDirection : Fin 4 → Point → Point :=
  ![fun d => ![-d 0+d 1,-d 0+d 2,d 2],
    fun d => ![-d 0+d 2,d 2,d 1],
    fun d => ![d 2,d 1,-d 0+d 1],
    fun d => ![d 1,-d 0+d 1,-d 0+d 2]]

def facePairMinusDirection : Fin 4 → Point → Point :=
  ![fun d => ![d 1,d 2,-d 0+d 2],
    fun d => ![-d 0+d 1,d 1,d 2],
    fun d => ![-d 0+d 2,-d 0+d 1,d 1],
    fun d => ![d 2,-d 0+d 2,-d 0+d 1]]

theorem facePair_minus_cell (i : Fin 4) :
    cell facePatch (facePrev i) = convexHull ℝ (Set.range (facePairMinusVertices i)) :=
  reordered_cell facePatch (facePrev i) ![0,1,3,2] (by decide)

theorem facePair_distinct : ∀ i : Fin 4, i ≠ facePrev i := by
  norm_num [Fin.forall_fin_succ, facePrev, Fin.ext_iff, -Fin.val_eq_zero_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

theorem facePair_plus_inverse (i : Fin 4) (d : Point) :
    (tetraAffine (facePairPlusVertices i)).linear (facePairPlusDirection i d) = d := by
  funext j
  fin_cases i <;> fin_cases j
  all_goals norm_num [tetraAffine, facePairPlusVertices, facePairPlusDirection,
    facePatch, faceA, faceB, faceRing, smul_eq_mul,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  all_goals ring
  all_goals rfl

theorem facePair_minus_inverse (i : Fin 4) (d : Point) :
    (tetraAffine (facePairMinusVertices i)).linear (facePairMinusDirection i d) = d := by
  funext j
  fin_cases i <;> fin_cases j
  all_goals norm_num [tetraAffine, facePairMinusVertices, facePairMinusDirection,
    facePrev, facePatch, faceA, faceB, faceRing, smul_eq_mul,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  all_goals ring
  all_goals rfl

theorem facePair_plus_det : ∀ i : Fin 4,
    |LinearMap.det (tetraAffine (facePairPlusVertices i)).linear| = 1 := by
  norm_num [Fin.forall_fin_succ, ← LinearMap.det_toMatrix', tetraAffine,
    LinearMap.toMatrix'_apply, Matrix.det_fin_three, facePairPlusVertices,
    facePatch, faceA, faceB, faceRing, smul_eq_mul, Pi.single_apply,
    Fin.ext_iff, -Fin.val_eq_zero_iff, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]

theorem facePair_minus_det : ∀ i : Fin 4,
    |LinearMap.det (tetraAffine (facePairMinusVertices i)).linear| = 1 := by
  norm_num [Fin.forall_fin_succ, ← LinearMap.det_toMatrix', tetraAffine,
    LinearMap.toMatrix'_apply, Matrix.det_fin_three, facePairMinusVertices,
    facePatch, facePrev, faceA, faceB, faceRing, smul_eq_mul, Pi.single_apply,
    Fin.ext_iff, -Fin.val_eq_zero_iff, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]

theorem facePair_opposite (i : Fin 4) (d : Point) :
    (facePairPlusDirection i d 2-facePairPlusDirection i d 1) +
      (facePairMinusDirection i d 2-facePairMinusDirection i d 1) = 0 := by
  fin_cases i
  all_goals norm_num [facePairPlusDirection, facePairMinusDirection,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

#print axioms facePair_opposite

end LeanProject.Algebraic
