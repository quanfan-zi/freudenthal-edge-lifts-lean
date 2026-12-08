import LeanProject.AlgebraicProof.ReferenceBoundaryPairGeometry
import LeanProject.QuarticProof.BoundaryDiagonal
import LeanProject.QuarticProof.BoundaryCoordinateExpanded

noncomputable section
open MvPolynomial
open LeanProject.Quartic
open LeanProject.Quartic.Boundary

namespace LeanProject.Algebraic

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def boundaryPairReferenceCoordinate : Fin 3 → Poly := ![1-X 0,X 2,X 0-X 1]

theorem diagonalPair_plus_pullback (s : Fin 3) :
    tetraPullback (boundaryPairPlusVertices 0) (diagonalLambda 0 (![0,1,4] s)) =
      boundaryPairReferenceCoordinate s := by
  fin_cases s
  all_goals norm_num [tetraPullback, tetraCoordinatePolynomial, boundaryPairPlusVertices,
    boundaryPairMinusVertices, boundaryPairReferenceCoordinate, boundaryDiagonalPatch,
    boundaryCoordinatePatch, diagonalLambda, coordinateLambda_expanded, coordinateLambdaExpanded,
    affinePolynomial, map_ofNat, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

theorem diagonalPair_minus_pullback (s : Fin 3) :
    tetraPullback (boundaryPairMinusVertices 0) (diagonalLambda 1 (![0,1,4] s)) =
      boundaryPairReferenceCoordinate s := by
  fin_cases s
  all_goals norm_num [tetraPullback, tetraCoordinatePolynomial, boundaryPairPlusVertices,
    boundaryPairMinusVertices, boundaryPairReferenceCoordinate, boundaryDiagonalPatch,
    boundaryCoordinatePatch, diagonalLambda, coordinateLambda_expanded, coordinateLambdaExpanded,
    affinePolynomial, map_ofNat, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

theorem diagonalPair_trace_agrees (j : Fin 5) :
    facetPolynomial 2 (tetraPullback (boundaryPairPlusVertices 0) (diagonalLambda 0 j)) =
      facetPolynomial 2 (tetraPullback (boundaryPairMinusVertices 0) (diagonalLambda 1 j)) := by
  fin_cases j
  all_goals norm_num [facetPolynomial, facetCoordinates, algebraMap_eq,
    tetraPullback, tetraCoordinatePolynomial, boundaryPairPlusVertices, boundaryPairMinusVertices,
    boundaryDiagonalPatch, boundaryCoordinatePatch, diagonalLambda,
    coordinateLambda_expanded, coordinateLambdaExpanded, affinePolynomial, map_ofNat,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]

def diagonalWeightedPair :
    WeightedFacePair boundaryDiagonalPatch diagonalLambda 0 1 4 0 1 where
  distinct := by decide
  plusVertices := boundaryPairPlusVertices 0
  minusVertices := boundaryPairMinusVertices 0
  plusCell := reordered_cell boundaryDiagonalPatch 0 ![0,2,3,1] (by decide)
  minusCell := reordered_cell boundaryDiagonalPatch 1 ![0,2,3,1] (by decide)
  plusDet := boundaryPair_plus_det 0
  minusDet := boundaryPair_minus_det 0
  plusDirection := boundaryPairPlusDirection 0
  minusDirection := boundaryPairMinusDirection 0
  plusInverse := boundaryPair_plus_inverse 0
  minusInverse := boundaryPair_minus_inverse 0
  plusA := diagonalPair_plus_pullback 0
  plusB := diagonalPair_plus_pullback 1
  plusC := diagonalPair_plus_pullback 2
  minusA := diagonalPair_minus_pullback 0
  minusB := diagonalPair_minus_pullback 1
  minusC := diagonalPair_minus_pullback 2
  trace_agrees := diagonalPair_trace_agrees
  opposite := boundaryPair_opposite 0
  outside := fun J h0 h1 => ((by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) J).elim
    (fun h => False.elim (h0 h)) (fun h => False.elim (h1 h))

theorem coordinatePair3_plus_pullback (s : Fin 3) :
    tetraPullback (boundaryPairPlusVertices 1) (coordinateLambda 0 (![0,1,3] s)) =
      boundaryPairReferenceCoordinate s := by
  fin_cases s
  all_goals norm_num [tetraPullback, tetraCoordinatePolynomial, boundaryPairPlusVertices,
    boundaryPairMinusVertices, boundaryPairReferenceCoordinate, boundaryDiagonalPatch,
    boundaryCoordinatePatch, diagonalLambda, coordinateLambda_expanded, coordinateLambdaExpanded,
    affinePolynomial, map_ofNat, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

theorem coordinatePair3_minus_pullback (s : Fin 3) :
    tetraPullback (boundaryPairMinusVertices 1) (coordinateLambda 1 (![0,1,3] s)) =
      boundaryPairReferenceCoordinate s := by
  fin_cases s
  all_goals norm_num [tetraPullback, tetraCoordinatePolynomial, boundaryPairPlusVertices,
    boundaryPairMinusVertices, boundaryPairReferenceCoordinate, boundaryDiagonalPatch,
    boundaryCoordinatePatch, diagonalLambda, coordinateLambda_expanded, coordinateLambdaExpanded,
    affinePolynomial, map_ofNat, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

theorem coordinatePair3_trace_agrees (j : Fin 8) :
    facetPolynomial 2 (tetraPullback (boundaryPairPlusVertices 1) (coordinateLambda 0 j)) =
      facetPolynomial 2 (tetraPullback (boundaryPairMinusVertices 1) (coordinateLambda 1 j)) := by
  fin_cases j
  all_goals norm_num [facetPolynomial, facetCoordinates, algebraMap_eq,
    tetraPullback, tetraCoordinatePolynomial, boundaryPairPlusVertices, boundaryPairMinusVertices,
    boundaryDiagonalPatch, boundaryCoordinatePatch, diagonalLambda,
    coordinateLambda_expanded, coordinateLambdaExpanded, affinePolynomial, map_ofNat,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]

theorem coordinatePair3_outside (J : Fin 6) (hK : J ≠ 0) (hL : J ≠ 1) :
    coordinateLambda J 0 * coordinateLambda J 1 * coordinateLambda J 3 = 0 := by
  fin_cases J
  all_goals norm_num [coordinateLambda_expanded, coordinateLambdaExpanded,
    Fin.ext_iff, -Fin.val_eq_zero_iff, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, body_cons_val_five, Matrix.head_cons, Matrix.tail_cons] at *

def coordinateWeightedPair3 :
    WeightedFacePair boundaryCoordinatePatch coordinateLambda 0 1 3 0 1 where
  distinct := by decide
  plusVertices := boundaryPairPlusVertices 1
  minusVertices := boundaryPairMinusVertices 1
  plusCell := reordered_cell boundaryCoordinatePatch 0 ![2,3,1,0] (by decide)
  minusCell := reordered_cell boundaryCoordinatePatch 1 ![0,3,2,1] (by decide)
  plusDet := boundaryPair_plus_det 1
  minusDet := boundaryPair_minus_det 1
  plusDirection := boundaryPairPlusDirection 1
  minusDirection := boundaryPairMinusDirection 1
  plusInverse := boundaryPair_plus_inverse 1
  minusInverse := boundaryPair_minus_inverse 1
  plusA := coordinatePair3_plus_pullback 0
  plusB := coordinatePair3_plus_pullback 1
  plusC := coordinatePair3_plus_pullback 2
  minusA := coordinatePair3_minus_pullback 0
  minusB := coordinatePair3_minus_pullback 1
  minusC := coordinatePair3_minus_pullback 2
  trace_agrees := coordinatePair3_trace_agrees
  opposite := boundaryPair_opposite 1
  outside := coordinatePair3_outside

theorem coordinatePair4_plus_pullback (s : Fin 3) :
    tetraPullback (boundaryPairPlusVertices 2) (coordinateLambda 1 (![0,1,4] s)) =
      boundaryPairReferenceCoordinate s := by
  fin_cases s
  all_goals norm_num [tetraPullback, tetraCoordinatePolynomial, boundaryPairPlusVertices,
    boundaryPairMinusVertices, boundaryPairReferenceCoordinate, boundaryDiagonalPatch,
    boundaryCoordinatePatch, diagonalLambda, coordinateLambda_expanded, coordinateLambdaExpanded,
    affinePolynomial, map_ofNat, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

theorem coordinatePair4_minus_pullback (s : Fin 3) :
    tetraPullback (boundaryPairMinusVertices 2) (coordinateLambda 2 (![0,1,4] s)) =
      boundaryPairReferenceCoordinate s := by
  fin_cases s
  all_goals norm_num [tetraPullback, tetraCoordinatePolynomial, boundaryPairPlusVertices,
    boundaryPairMinusVertices, boundaryPairReferenceCoordinate, boundaryDiagonalPatch,
    boundaryCoordinatePatch, diagonalLambda, coordinateLambda_expanded, coordinateLambdaExpanded,
    affinePolynomial, map_ofNat, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

theorem coordinatePair4_trace_agrees (j : Fin 8) :
    facetPolynomial 2 (tetraPullback (boundaryPairPlusVertices 2) (coordinateLambda 1 j)) =
      facetPolynomial 2 (tetraPullback (boundaryPairMinusVertices 2) (coordinateLambda 2 j)) := by
  fin_cases j
  all_goals norm_num [facetPolynomial, facetCoordinates, algebraMap_eq,
    tetraPullback, tetraCoordinatePolynomial, boundaryPairPlusVertices, boundaryPairMinusVertices,
    boundaryDiagonalPatch, boundaryCoordinatePatch, diagonalLambda,
    coordinateLambda_expanded, coordinateLambdaExpanded, affinePolynomial, map_ofNat,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]

theorem coordinatePair4_outside (J : Fin 6) (hK : J ≠ 1) (hL : J ≠ 2) :
    coordinateLambda J 0 * coordinateLambda J 1 * coordinateLambda J 4 = 0 := by
  fin_cases J
  all_goals norm_num [coordinateLambda_expanded, coordinateLambdaExpanded,
    Fin.ext_iff, -Fin.val_eq_zero_iff, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, body_cons_val_five, Matrix.head_cons, Matrix.tail_cons] at *

def coordinateWeightedPair4 :
    WeightedFacePair boundaryCoordinatePatch coordinateLambda 0 1 4 1 2 where
  distinct := by decide
  plusVertices := boundaryPairPlusVertices 2
  minusVertices := boundaryPairMinusVertices 2
  plusCell := reordered_cell boundaryCoordinatePatch 1 ![0,3,1,2] (by decide)
  minusCell := reordered_cell boundaryCoordinatePatch 2 ![0,3,1,2] (by decide)
  plusDet := boundaryPair_plus_det 2
  minusDet := boundaryPair_minus_det 2
  plusDirection := boundaryPairPlusDirection 2
  minusDirection := boundaryPairMinusDirection 2
  plusInverse := boundaryPair_plus_inverse 2
  minusInverse := boundaryPair_minus_inverse 2
  plusA := coordinatePair4_plus_pullback 0
  plusB := coordinatePair4_plus_pullback 1
  plusC := coordinatePair4_plus_pullback 2
  minusA := coordinatePair4_minus_pullback 0
  minusB := coordinatePair4_minus_pullback 1
  minusC := coordinatePair4_minus_pullback 2
  trace_agrees := coordinatePair4_trace_agrees
  opposite := boundaryPair_opposite 2
  outside := coordinatePair4_outside

#print axioms diagonalWeightedPair
#print axioms coordinateWeightedPair3
#print axioms coordinateWeightedPair4

end LeanProject.Algebraic
