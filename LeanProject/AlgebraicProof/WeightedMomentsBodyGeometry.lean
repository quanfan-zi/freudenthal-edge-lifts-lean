import LeanProject.AlgebraicProof.WeightedMomentsPairData
import LeanProject.QuarticProof.BodyGlobalCoordinates

noncomputable section
open MvPolynomial
namespace LeanProject.Algebraic
open LeanProject.Quartic

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def swapLastVertices (v : Fin 4 → Point) : Fin 4 → Point := ![v 0,v 1,v 3,v 2]
def swapReferenceDirection (c : Point) : Point := ![c 0,c 0-c 1+c 2,c 2]

theorem range_swapLastVertices (v : Fin 4 → Point) :
    Set.range (swapLastVertices v) = Set.range v := by
  ext x
  simp [swapLastVertices, Fin.exists_fin_succ, eq_comm, or_comm, or_left_comm]
  tauto

theorem tetraAffine_swapLast_linear (v : Fin 4 → Point) (c : Point) :
    (tetraAffine (swapLastVertices v)).linear (swapReferenceDirection c) =
      (tetraAffine v).linear c := by
  funext j
  simp [tetraAffine, swapLastVertices, swapReferenceDirection, smul_eq_mul,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

def weightedBodyPlus (i : Fin 6) : Fin 8 := Fin.castLE (by decide : 6 ≤ 8) i
def weightedBodyMinus : Fin 6 → Fin 8 := ![5,0,1,2,3,4]
def weightedBodyNode (i : Fin 6) : Fin 9 := ⟨i.val+2, by omega⟩

def weightedBodyDirection (K : Fin 8) (d : Point) : Point :=
  ![![d 0,d 1,d 2], ![d 1,-d 0+d 1+d 2,d 2],
    ![d 1,d 2,d 0], ![d 2,d 0-d 1+d 2,d 0],
    ![d 2,d 0,d 1], ![d 0,d 0+d 1-d 2,d 1],
    ![d 0,d 0-d 1+d 2,d 0-d 1], ![d 1,d 1-d 2,d 0-d 2]] K

theorem weightedBodyDirection_inverse (K : Fin 8) (d : Point) :
    (tetraAffine (bodyCapVertices K)).linear (weightedBodyDirection K d) = d := by
  fin_cases K
  all_goals funext j
  all_goals fin_cases j
  all_goals norm_num [weightedBodyDirection, tetraAffine, bodyCapVertices, bodyA, bodyB,
    ringVertices, smul_eq_mul, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, body_cons_val_five, body_cons_val_six, body_cons_val_seven,
    Matrix.head_cons, Matrix.tail_cons]
  all_goals ring_nf
  all_goals rfl

#print axioms weightedBodyDirection_inverse

end LeanProject.Algebraic
