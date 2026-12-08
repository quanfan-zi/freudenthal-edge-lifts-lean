import LeanProject.AlgebraicProof.ReferenceFacePairGeometry

noncomputable section
open MvPolynomial
open LeanProject.Quartic
open LeanProject.Quartic.InteriorFace

namespace LeanProject.Algebraic

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def facePairNode (i : Fin 4) : Fin 3 → Fin 6 := ![0,1,Fin.natAdd 2 i]

def pairReferenceCoordinate : Fin 3 → Poly := ![1-X 0,X 2,X 0-X 1]

theorem facePair_plus_pullback (i : Fin 4) (s : Fin 3) :
    tetraPullback (facePairPlusVertices i) (faceLambda i (facePairNode i s)) =
      pairReferenceCoordinate s := by
  fin_cases i <;> fin_cases s
  all_goals norm_num [tetraPullback, tetraCoordinatePolynomial, facePairPlusVertices,
    facePairNode, pairReferenceCoordinate, faceLambda, Boundary.affinePolynomial,
    facePatch, faceA, faceB, faceRing, Fin.natAdd, map_ofNat,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

theorem facePair_minus_pullback (i : Fin 4) (s : Fin 3) :
    tetraPullback (facePairMinusVertices i) (faceLambda (facePrev i) (facePairNode i s)) =
      pairReferenceCoordinate s := by
  fin_cases i <;> fin_cases s
  all_goals norm_num [tetraPullback, tetraCoordinatePolynomial, facePairMinusVertices,
    facePairNode, pairReferenceCoordinate, faceLambda, Boundary.affinePolynomial,
    facePrev, facePatch, faceA, faceB, faceRing, Fin.natAdd, map_ofNat,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

theorem facePair_trace_agrees (i : Fin 4) (j : Fin 6) :
    facetPolynomial 2 (tetraPullback (facePairPlusVertices i) (faceLambda i j)) =
      facetPolynomial 2 (tetraPullback (facePairMinusVertices i) (faceLambda (facePrev i) j)) := by
  fin_cases i <;> fin_cases j
  all_goals norm_num [facetPolynomial, facetCoordinates, algebraMap_eq,
    tetraPullback, tetraCoordinatePolynomial, facePairPlusVertices, facePairMinusVertices,
    faceLambda, Boundary.affinePolynomial, facePrev, facePatch, faceA, faceB, faceRing,
    map_ofNat, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

theorem facePair_outside (i J : Fin 4) (hK : J ≠ i) (hL : J ≠ facePrev i) :
    faceLambda J 0 * faceLambda J 1 * faceLambda J (Fin.natAdd 2 i) = 0 := by
  fin_cases i <;> fin_cases J
  all_goals norm_num [faceLambda, facePrev, Fin.natAdd, Fin.ext_iff, -Fin.val_eq_zero_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, Matrix.head_cons, Matrix.tail_cons] at *

def faceWeightedPair (i : Fin 4) :
    WeightedFacePair facePatch faceLambda 0 1 (Fin.natAdd 2 i) i (facePrev i) where
  distinct := facePair_distinct i
  plusVertices := facePairPlusVertices i
  minusVertices := facePairMinusVertices i
  plusCell := rfl
  minusCell := facePair_minus_cell i
  plusDet := facePair_plus_det i
  minusDet := facePair_minus_det i
  plusDirection := facePairPlusDirection i
  minusDirection := facePairMinusDirection i
  plusInverse := facePair_plus_inverse i
  minusInverse := facePair_minus_inverse i
  plusA := facePair_plus_pullback i 0
  plusB := facePair_plus_pullback i 1
  plusC := facePair_plus_pullback i 2
  minusA := facePair_minus_pullback i 0
  minusB := facePair_minus_pullback i 1
  minusC := facePair_minus_pullback i 2
  trace_agrees := facePair_trace_agrees i
  opposite := facePair_opposite i
  outside := facePair_outside i

#print axioms faceWeightedPair

end LeanProject.Algebraic
