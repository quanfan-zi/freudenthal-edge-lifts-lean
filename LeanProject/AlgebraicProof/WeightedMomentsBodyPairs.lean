import LeanProject.AlgebraicProof.WeightedMomentsBodyGeometry
import LeanProject.QuarticProof.IntegralBoundaryCoordinateDerivative

noncomputable section
open MvPolynomial
namespace LeanProject.Algebraic
open LeanProject.Quartic

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def weightedBodyPlusVertices (i : Fin 6) : Fin 4 → Point :=
  bodyCapVertices (weightedBodyPlus i)

def weightedBodyMinusVertices (i : Fin 6) : Fin 4 → Point :=
  swapLastVertices (bodyCapVertices (weightedBodyMinus i))

def weightedBodyFaceNodes (i : Fin 6) : Fin 3 → Fin 9 := ![0,1,weightedBodyNode i]
def weightedBodyRefCoordinates : Fin 3 → Poly := ![1-X 0,X 2,X 0-X 1]

theorem weightedBodyMinus_det (i : Fin 6) :
    |LinearMap.det (tetraAffine (weightedBodyMinusVertices i)).linear| = 1 := by
  fin_cases i
  all_goals norm_num [weightedBodyMinusVertices, weightedBodyMinus, swapLastVertices,
    ← LinearMap.det_toMatrix', LinearMap.toMatrix'_apply, Matrix.det_fin_three,
    tetraAffine, bodyCapVertices, bodyA, bodyB, ringVertices, smul_eq_mul,
    Pi.single_apply, Fin.ext_iff, -Fin.val_eq_zero_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

theorem weightedBodyPlus_pullback (i : Fin 6) (a : Fin 3) :
    tetraPullback (weightedBodyPlusVertices i)
      (bodyLambda (weightedBodyPlus i) (weightedBodyFaceNodes i a)) = weightedBodyRefCoordinates a := by
  fin_cases i <;> fin_cases a
  all_goals norm_num [weightedBodyPlusVertices, weightedBodyPlus, weightedBodyFaceNodes,
    weightedBodyNode, weightedBodyRefCoordinates, Fin.castLE, tetraPullback,
    tetraCoordinatePolynomial, bodyLambda_expanded, bodyLambdaExpanded, bodyLocalLambda,
    bodyCapVertices, bodyA, bodyB, ringVertices, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

theorem weightedBodyMinus_pullback (i : Fin 6) (a : Fin 3) :
    tetraPullback (weightedBodyMinusVertices i)
      (bodyLambda (weightedBodyMinus i) (weightedBodyFaceNodes i a)) = weightedBodyRefCoordinates a := by
  fin_cases i <;> fin_cases a
  all_goals norm_num [weightedBodyMinusVertices, weightedBodyMinus, swapLastVertices,
    weightedBodyFaceNodes, weightedBodyNode, weightedBodyRefCoordinates,
    tetraPullback, tetraCoordinatePolynomial, bodyLambda_expanded, bodyLambdaExpanded,
    bodyLocalLambda, bodyCapVertices, bodyA, bodyB, ringVertices,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

theorem weightedBodyPair_trace (i : Fin 6) (a : Fin 9) :
    facetPolynomial 2 (tetraPullback (weightedBodyPlusVertices i)
      (bodyLambda (weightedBodyPlus i) a)) =
    facetPolynomial 2 (tetraPullback (weightedBodyMinusVertices i)
      (bodyLambda (weightedBodyMinus i) a)) := by
  fin_cases i <;> fin_cases a
  all_goals norm_num [facetPolynomial, facetCoordinates, weightedBodyPlusVertices,
    weightedBodyMinusVertices, weightedBodyPlus, weightedBodyMinus, swapLastVertices,
    Fin.castLE, tetraPullback, tetraCoordinatePolynomial, bodyLambda_expanded,
    bodyLambdaExpanded, bodyLocalLambda, bodyCapVertices, bodyA, bodyB, ringVertices,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

theorem weightedBodyPair_opposite (i : Fin 6) (d : Point) :
    (weightedBodyDirection (weightedBodyPlus i) d 2-weightedBodyDirection (weightedBodyPlus i) d 1) +
    (swapReferenceDirection (weightedBodyDirection (weightedBodyMinus i) d) 2-
      swapReferenceDirection (weightedBodyDirection (weightedBodyMinus i) d) 1) = 0 := by
  fin_cases i
  all_goals norm_num [weightedBodyPlus, weightedBodyMinus, weightedBodyDirection,
    swapReferenceDirection, Fin.castLE, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

theorem weightedBodyPair_outside (i : Fin 6) (J : Fin 8)
    (hp : J ≠ weightedBodyPlus i) (hm : J ≠ weightedBodyMinus i) :
    bodyLambda J 0 * bodyLambda J 1 * bodyLambda J (weightedBodyNode i) = 0 := by
  fin_cases i <;> fin_cases J
  all_goals norm_num [weightedBodyPlus, Fin.castLE, Fin.ext_iff, -Fin.val_eq_zero_iff] at hp
  all_goals norm_num [weightedBodyMinus, Fin.ext_iff, -Fin.val_eq_zero_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons] at hm
  all_goals norm_num [bodyLambda_expanded, bodyLambdaExpanded, bodyLocalLambda, weightedBodyNode,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

def weightedBodyPair (i : Fin 6) :
    WeightedFacePair bodyCapPatch bodyLambda 0 1 (weightedBodyNode i)
      (weightedBodyPlus i) (weightedBodyMinus i) where
  distinct := by fin_cases i <;> decide
  plusVertices := weightedBodyPlusVertices i
  minusVertices := weightedBodyMinusVertices i
  plusCell := rfl
  minusCell := by simp only [cell, bodyCapPatch, weightedBodyMinusVertices, range_swapLastVertices]
  plusDet := bodyCap_abs_det (weightedBodyPlus i)
  minusDet := weightedBodyMinus_det i
  plusDirection := weightedBodyDirection (weightedBodyPlus i)
  minusDirection := fun d => swapReferenceDirection (weightedBodyDirection (weightedBodyMinus i) d)
  plusInverse := weightedBodyDirection_inverse (weightedBodyPlus i)
  minusInverse d := (tetraAffine_swapLast_linear _ _).trans
    (weightedBodyDirection_inverse (weightedBodyMinus i) d)
  plusA := weightedBodyPlus_pullback i 0
  plusB := weightedBodyPlus_pullback i 1
  plusC := weightedBodyPlus_pullback i 2
  minusA := weightedBodyMinus_pullback i 0
  minusB := weightedBodyMinus_pullback i 1
  minusC := weightedBodyMinus_pullback i 2
  trace_agrees := weightedBodyPair_trace i
  opposite := weightedBodyPair_opposite i
  outside := weightedBodyPair_outside i

#print axioms weightedBodyPair
end LeanProject.Algebraic
