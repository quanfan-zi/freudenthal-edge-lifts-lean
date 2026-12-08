import LeanProject.AlgebraicProof.DominoFieldCore
import Mathlib.Tactic.FieldSimp

noncomputable section
open MvPolynomial
namespace LeanProject.Algebraic
open LeanProject.Quartic

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def dominoReferenceMultiplier : Fin 3 → Poly :=
  ![X 2*(X 0-X 1), (1-X 0)*(X 0-X 1), (1-X 0)*X 2]

def dominoFacetExpansion : Fin 3 → Poly :=
  ![referenceCxyz 1 2 2 0 + referenceCxyz (-2) 1 3 0 + referenceCxyz 1 0 4 0 +
      referenceCxyz (-1) 3 2 0 + referenceCxyz 2 2 3 0 + referenceCxyz (-1) 1 4 0,
    referenceCxyz 1 2 1 0 + referenceCxyz (-2) 1 2 0 + referenceCxyz 1 0 3 0 +
      referenceCxyz (-2) 3 1 0 + referenceCxyz 4 2 2 0 + referenceCxyz (-2) 1 3 0 +
      referenceCxyz 1 4 1 0 + referenceCxyz (-2) 3 2 0 + referenceCxyz 1 2 3 0,
    referenceCxyz 1 1 2 0 + referenceCxyz (-1) 0 3 0 + referenceCxyz (-2) 2 2 0 +
      referenceCxyz 2 1 3 0 + referenceCxyz 1 3 2 0 + referenceCxyz (-1) 2 3 0]

theorem domino_reference_facet_expansion (s : Fin 3) :
    facetPolynomial 2 (referenceTripleScalar (dominoReferenceMultiplier s)) =
      dominoFacetExpansion s := by
  fin_cases s
  all_goals norm_num [facetPolynomial, facetCoordinates, referenceTripleScalar,
    dominoReferenceMultiplier, dominoFacetExpansion, referenceCxyz, map_ofNat,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

theorem domino_reference_facet_moment (s : Fin 3) :
    facetMoment 2 (referenceTripleScalar (dominoReferenceMultiplier s)) = 1/1260 := by
  change triangleMoment (facetPolynomial 2 (referenceTripleScalar (dominoReferenceMultiplier s))) = _
  rw [domino_reference_facet_expansion]
  fin_cases s
  all_goals norm_num only [dominoFacetExpansion, Matrix.cons_val_zero', Matrix.cons_val_succ',
    map_add, triangleMoment_Cxyz, if_true]

namespace WeightedFacePair
variable {n m v : ℕ} {P : Patch n m} {lam : Fin n → Fin v → Poly}
  {a b c : Fin v} {K L : Fin n}

theorem dominoMultiplier_pullback_plus (D : WeightedFacePair P lam a b c K L) (s : Fin 3) :
    tetraPullback D.plusVertices (dominoMultiplier lam a b c s K) =
      dominoReferenceMultiplier s := by
  fin_cases s
  all_goals simp only [dominoMultiplier, dominoReferenceMultiplier,
    Matrix.cons_val_zero', Matrix.cons_val_succ',
    tetraPullback_mul, D.plusA, D.plusB, D.plusC]

theorem dominoMultiplier_pullback_minus (D : WeightedFacePair P lam a b c K L) (s : Fin 3) :
    tetraPullback D.minusVertices (dominoMultiplier lam a b c s L) =
      dominoReferenceMultiplier s := by
  fin_cases s
  all_goals simp only [dominoMultiplier, dominoReferenceMultiplier,
    Matrix.cons_val_zero', Matrix.cons_val_succ',
    tetraPullback_mul, D.minusA, D.minusB, D.minusC]

theorem quintic_moment_plus (D : WeightedFacePair P lam a b c K L) (s : Fin 3) (d : Point) :
    moments P (quinticDominoAt lam a b c s d) K = dominoFlux D d/1260 := by
  rw [quinticDominoAt, D.plus_moment, D.dominoMultiplier_pullback_plus,
    domino_reference_facet_moment]
  simp only [dominoFlux, div_eq_mul_inv, one_mul]

theorem quintic_moment_minus (D : WeightedFacePair P lam a b c K L) (s : Fin 3) (d : Point) :
    moments P (quinticDominoAt lam a b c s d) L = -(dominoFlux D d/1260) := by
  rw [quinticDominoAt, D.minus_moment, D.dominoMultiplier_pullback_minus,
    domino_reference_facet_moment]
  dsimp only [dominoFlux]
  linarith only [D.opposite d]

theorem quintic_moments (D : WeightedFacePair P lam a b c K L) (s : Fin 3) (d : Point) :
    moments P (quinticDominoAt lam a b c s d) =
      (dominoFlux D d/1260) • (Pi.single K 1-Pi.single L 1) := by
  funext J
  by_cases hK : J = K
  · subst J
    rw [D.quintic_moment_plus]
    simp [D.distinct]
  · by_cases hL : J = L
    · subst J
      rw [D.quintic_moment_minus]
      simp [Ne.symm D.distinct]
    · have hz : moments P (quinticDominoAt lam a b c s d) J = 0 :=
        D.outside_moment (dominoMultiplier lam a b c s) d J hK hL
      rw [hz]
      simp [hK, hL]

theorem normalized_moments (D : WeightedFacePair P lam a b c K L) (s : Fin 3) (d : Point)
    (hn : dominoFlux D d ≠ 0) :
    moments P (normalizedDominoField D s d) = Pi.single K 1-Pi.single L 1 := by
  rw [normalizedDominoField, moments_smul, D.quintic_moments, smul_smul]
  have hs : (1260/dominoFlux D d)*(dominoFlux D d/1260) = 1 := by
    field_simp [hn]
  rw [hs, one_smul]

end WeightedFacePair

#print axioms domino_reference_facet_moment
#print axioms WeightedFacePair.quintic_moments
#print axioms WeightedFacePair.normalized_moments

end LeanProject.Algebraic
