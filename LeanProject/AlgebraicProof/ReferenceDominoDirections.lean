import LeanProject.AlgebraicProof.WeightedMomentsBodyPairs
import LeanProject.AlgebraicProof.ReferenceFacePairs
import LeanProject.AlgebraicProof.ReferenceBoundaryPairs
import LeanProject.AlgebraicProof.WeightedMomentsIntegrationByParts
import LeanProject.QuarticProof.IntegralBoundaryCoordinateDerivative

noncomputable section
open MvPolynomial
open scoped BigOperators
open LeanProject.Quartic
open LeanProject.Quartic.Boundary
open LeanProject.Quartic.InteriorFace

namespace LeanProject.Algebraic

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def bodyDominoSingleSlot : Fin 6 → Fin 3 := ![0,1,0,1,0,1]
def bodyDominoSingleNode : Fin 6 → Fin 9 := ![0,1,0,1,0,1]
def bodyDominoDirection : Fin 6 → Point := ![dirY,dirX,dirX,dirY,dirX,dirX]
def faceDominoDirection : Fin 4 → Point := ![dirX,dirY,dirX,dirY]

theorem bodyDomino_plus_tangent : ∀ i,
    polyDirectional (bodyDominoDirection i)
      (bodyLambda (weightedBodyPlus i) (bodyDominoSingleNode i)) = 0 := by
  norm_num [Fin.forall_fin_succ, polyDirectional, Fin.sum_univ_succ,
    bodyDominoDirection, bodyDominoSingleNode, weightedBodyPlus, Fin.castLE,
    bodyLambda_expanded, bodyLambdaExpanded, bodyLocalLambda, dirX, dirY,
    Fin.ext_iff, -Fin.val_eq_zero_iff, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]

theorem bodyDomino_minus_tangent : ∀ i,
    polyDirectional (bodyDominoDirection i)
      (bodyLambda (weightedBodyMinus i) (bodyDominoSingleNode i)) = 0 := by
  norm_num [Fin.forall_fin_succ, polyDirectional, Fin.sum_univ_succ,
    bodyDominoDirection, bodyDominoSingleNode, weightedBodyMinus,
    bodyLambda_expanded, bodyLambdaExpanded, bodyLocalLambda, dirX, dirY,
    Fin.ext_iff, -Fin.val_eq_zero_iff, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]

theorem bodyDomino_flux_nonzero : ∀ i,
    (weightedBodyPair i).plusDirection (bodyDominoDirection i) 2 -
      (weightedBodyPair i).plusDirection (bodyDominoDirection i) 1 ≠ 0 := by
  norm_num [Fin.forall_fin_succ, weightedBodyPair, weightedBodyDirection, weightedBodyPlus,
    bodyDominoDirection, dirX, dirY, Fin.castLE, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]

theorem faceDomino_plus_tangent : ∀ i,
    polyDirectional (faceDominoDirection i) (faceLambda i (Fin.natAdd 2 i)) = 0 := by
  norm_num [Fin.forall_fin_succ, polyDirectional, Fin.sum_univ_succ, faceDominoDirection,
    faceLambda, affinePolynomial, dirX, dirY, Fin.natAdd,
    Fin.ext_iff, -Fin.val_eq_zero_iff, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]

theorem faceDomino_minus_tangent : ∀ i,
    polyDirectional (faceDominoDirection i) (faceLambda (facePrev i) (Fin.natAdd 2 i)) = 0 := by
  norm_num [Fin.forall_fin_succ, polyDirectional, Fin.sum_univ_succ, faceDominoDirection,
    faceLambda, affinePolynomial, facePrev, dirX, dirY, Fin.natAdd,
    Fin.ext_iff, -Fin.val_eq_zero_iff, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]

theorem faceDomino_flux_nonzero : ∀ i,
    (faceWeightedPair i).plusDirection (faceDominoDirection i) 2 -
      (faceWeightedPair i).plusDirection (faceDominoDirection i) 1 ≠ 0 := by
  norm_num [Fin.forall_fin_succ, faceWeightedPair, facePairPlusDirection,
    faceDominoDirection, dirX, dirY, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]

theorem diagonalDomino_plus_tangent : polyDirectional dirY (diagonalLambda 0 4) = 0 := by
  norm_num [polyDirectional, Fin.sum_univ_succ, diagonalLambda, dirY,
    Fin.ext_iff, -Fin.val_eq_zero_iff, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]

theorem diagonalDomino_minus_tangent : polyDirectional dirY (diagonalLambda 1 4) = 0 := by
  norm_num [polyDirectional, Fin.sum_univ_succ, diagonalLambda, dirY,
    Fin.ext_iff, -Fin.val_eq_zero_iff, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]

theorem diagonalDomino_flux_nonzero :
    diagonalWeightedPair.plusDirection dirY 2 - diagonalWeightedPair.plusDirection dirY 1 ≠ 0 := by
  norm_num [diagonalWeightedPair, boundaryPairPlusDirection, dirY,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem coordinateDomino3_plus_tangent : polyDirectional dirX (coordinateLambda 0 1) = 0 := by
  norm_num [polyDirectional, Fin.sum_univ_succ, coordinateLambda_expanded,
    coordinateLambdaExpanded, affinePolynomial, dirX, coordinate_pderiv_two,
    Fin.ext_iff, -Fin.val_eq_zero_iff, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]

theorem coordinateDomino3_minus_tangent : polyDirectional dirX (coordinateLambda 1 1) = 0 := by
  norm_num [polyDirectional, Fin.sum_univ_succ, coordinateLambda_expanded,
    coordinateLambdaExpanded, affinePolynomial, dirX, coordinate_pderiv_two,
    Fin.ext_iff, -Fin.val_eq_zero_iff, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]

theorem coordinateDomino3_flux_nonzero :
    coordinateWeightedPair3.plusDirection dirX 2 - coordinateWeightedPair3.plusDirection dirX 1 ≠ 0 := by
  norm_num [coordinateWeightedPair3, boundaryPairPlusDirection, dirX,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem coordinateDomino4_plus_tangent : polyDirectional dirX (coordinateLambda 1 0) = 0 := by
  norm_num [polyDirectional, Fin.sum_univ_succ, coordinateLambda_expanded,
    coordinateLambdaExpanded, affinePolynomial, dirX, coordinate_pderiv_two,
    Fin.ext_iff, -Fin.val_eq_zero_iff, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]

theorem coordinateDomino4_minus_tangent : polyDirectional dirX (coordinateLambda 2 0) = 0 := by
  norm_num [polyDirectional, Fin.sum_univ_succ, coordinateLambda_expanded,
    coordinateLambdaExpanded, affinePolynomial, dirX, coordinate_pderiv_two,
    Fin.ext_iff, -Fin.val_eq_zero_iff, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]

theorem coordinateDomino4_flux_nonzero :
    coordinateWeightedPair4.plusDirection dirX 2 - coordinateWeightedPair4.plusDirection dirX 1 ≠ 0 := by
  norm_num [coordinateWeightedPair4, boundaryPairPlusDirection, dirX,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

#print axioms bodyDomino_plus_tangent
#print axioms bodyDomino_flux_nonzero
#print axioms faceDomino_plus_tangent
#print axioms faceDomino_flux_nonzero
#print axioms coordinateDomino3_flux_nonzero

end LeanProject.Algebraic
