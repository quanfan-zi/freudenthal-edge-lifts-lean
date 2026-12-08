import LeanProject.AlgebraicProof.WeightedMomentsPairData
import LeanProject.AlgebraicProof.WeightedMomentsAffine
import LeanProject.AlgebraicProof.WeightedMomentsFlux
import LeanProject.AlgebraicProof.WeightedMomentKernel

noncomputable section
open MvPolynomial MeasureTheory
open scoped BigOperators
namespace LeanProject.Algebraic
open LeanProject.Quartic

def scalarDirectionField {n : ℕ} (q : Fin n → Poly) (d : Point) : Field n :=
  fun K j => C (d j)*q K

def tripleDirectionField {n v : ℕ} (lam : Fin n → Fin v → Poly)
    (a b c : Fin v) (q : Fin n → Poly) (d : Point) : Field n :=
  scalarDirectionField (fun J => lam J a * lam J b * lam J c * q J) d

def tripleNodalField {n v : ℕ} (lam : Fin n → Fin v → Poly)
    (a b c u : Fin v) (d : Point) : Field n :=
  tripleDirectionField lam a b c (fun J => lam J u) d

theorem divergence_scalarDirectionField {n : ℕ} (q : Fin n → Poly) (d : Point) (J : Fin n) :
    divergence (scalarDirectionField q d) J = polyDirectional d (q J) := by
  simp only [divergence, scalarDirectionField, pderiv_C_mul, polyDirectional]

theorem scalarDirection_moment {n m : ℕ} (P : Patch n m) (J : Fin n)
    (q : Fin n → Poly) (d : Point) (v : Fin 4 → Point) (c : Point)
    (hcell : cell P J = convexHull ℝ (Set.range v))
    (hdet : |LinearMap.det (tetraAffine v).linear| = 1)
    (hc : (tetraAffine v).linear c = d) :
    moments P (scalarDirectionField q d) J =
      polynomialMomentFormula (polyDirectional c (tetraPullback v (q J))) := by
  simp only [moments, divergenceValue, divergence_scalarDirectionField]
  rw [hcell]
  exact integral_tetra_directional v c d (q J) hdet hc

theorem tripleNodalField_first {n v : ℕ} (lam : Fin n → Fin v → Poly)
    (a b c : Fin v) (d : Point) :
    tripleNodalField lam a b c a d = faceField lam a b c d := by
  funext J j
  simp only [tripleNodalField, tripleDirectionField, scalarDirectionField, faceField]
  ring

theorem tripleNodalField_second {n v : ℕ} (lam : Fin n → Fin v → Poly)
    (a b c : Fin v) (d : Point) :
    tripleNodalField lam a b c b d = faceField lam b a c d := by
  funext J j
  simp only [tripleNodalField, tripleDirectionField, scalarDirectionField, faceField]
  ring

theorem tripleNodalField_third {n v : ℕ} (lam : Fin n → Fin v → Poly)
    (a b c : Fin v) (d : Point) :
    tripleNodalField lam a b c c d = faceField lam c a b d := by
  funext J j
  simp only [tripleNodalField, tripleDirectionField, scalarDirectionField, faceField]
  ring

namespace WeightedFacePair
variable {n m v : ℕ} {P : Patch n m} {lam : Fin n → Fin v → Poly}
  {a b c : Fin v} {K L : Fin n}

theorem plus_moment (D : WeightedFacePair P lam a b c K L) (q : Fin n → Poly) (d : Point) :
    moments P (tripleDirectionField lam a b c q d) K =
      (D.plusDirection d 2-D.plusDirection d 1)*
        facetMoment 2 (referenceTripleScalar (tetraPullback D.plusVertices (q K))) := by
  change moments P (scalarDirectionField (fun J => lam J a*lam J b*lam J c*q J) d) K = _
  have hp : tetraPullback D.plusVertices (lam K a*lam K b*lam K c*q K) =
      referenceTripleScalar (tetraPullback D.plusVertices (q K)) := by
    simp only [tetraPullback_mul, D.plusA, D.plusB, D.plusC, referenceTripleScalar]
  rw [scalarDirection_moment P K _ d D.plusVertices (D.plusDirection d)
    D.plusCell D.plusDet (D.plusInverse d), hp, referenceTriple_directional_moment]

theorem minus_moment (D : WeightedFacePair P lam a b c K L) (q : Fin n → Poly) (d : Point) :
    moments P (tripleDirectionField lam a b c q d) L =
      (D.minusDirection d 2-D.minusDirection d 1)*
        facetMoment 2 (referenceTripleScalar (tetraPullback D.minusVertices (q L))) := by
  change moments P (scalarDirectionField (fun J => lam J a*lam J b*lam J c*q J) d) L = _
  have hp : tetraPullback D.minusVertices (lam L a*lam L b*lam L c*q L) =
      referenceTripleScalar (tetraPullback D.minusVertices (q L)) := by
    simp only [tetraPullback_mul, D.minusA, D.minusB, D.minusC, referenceTripleScalar]
  rw [scalarDirection_moment P L _ d D.minusVertices (D.minusDirection d)
    D.minusCell D.minusDet (D.minusInverse d), hp, referenceTriple_directional_moment]

theorem outside_moment (D : WeightedFacePair P lam a b c K L) (q : Fin n → Poly) (d : Point)
    (J : Fin n) (hK : J ≠ K) (hL : J ≠ L) :
    moments P (tripleDirectionField lam a b c q d) J = 0 := by
  simp [moments, divergenceValue, divergence, tripleDirectionField, scalarDirectionField,
    D.outside J hK hL]

theorem total_zero (D : WeightedFacePair P lam a b c K L) (q : Fin n → Poly) (d : Point)
    (ht : facetPolynomial 2 (tetraPullback D.plusVertices (q K)) =
      facetPolynomial 2 (tetraPullback D.minusVertices (q L))) :
    totalMoments P (tripleDirectionField lam a b c q d) = 0 := by
  rw [totalMoments_apply, Finset.sum_eq_add_of_mem K L (Finset.mem_univ K)
    (Finset.mem_univ L) D.distinct
      (fun J _ h => D.outside_moment q d J h.1 h.2)]
  rw [D.plus_moment q d, D.minus_moment q d, referenceTriple_facetMoment_congr ht]
  rw [← add_mul, D.opposite d, zero_mul]

theorem nodal_mem (D : WeightedFacePair P lam a b c K L) (u w : Fin v) (d : Point) :
    tripleNodalField lam a b c u d ∈ weightedMomentKernel P (fun J => lam J w) := by
  intro r
  have hf : mulField (fun J => lam J w ^ r) (tripleNodalField lam a b c u d) =
      tripleDirectionField lam a b c (fun J => lam J w ^ r * lam J u) d := by
    funext J j
    simp only [mulField, tripleNodalField, tripleDirectionField, scalarDirectionField]
    ring
  rw [hf]
  apply D.total_zero
  simp only [tetraPullback_mul, tetraPullback_pow, map_mul, map_pow,
    D.trace_agrees w, D.trace_agrees u]

theorem first_mem (D : WeightedFacePair P lam a b c K L) (w : Fin v) (d : Point) :
    faceField lam a b c d ∈ weightedMomentKernel P (fun J => lam J w) := by
  rw [← tripleNodalField_first lam a b c d]
  exact D.nodal_mem a w d

theorem second_mem (D : WeightedFacePair P lam a b c K L) (w : Fin v) (d : Point) :
    faceField lam b a c d ∈ weightedMomentKernel P (fun J => lam J w) := by
  rw [← tripleNodalField_second lam a b c d]
  exact D.nodal_mem b w d

theorem third_mem (D : WeightedFacePair P lam a b c K L) (w : Fin v) (d : Point) :
    faceField lam c a b d ∈ weightedMomentKernel P (fun J => lam J w) := by
  rw [← tripleNodalField_third lam a b c d]
  exact D.nodal_mem c w d

end WeightedFacePair

#print axioms WeightedFacePair.total_zero
#print axioms WeightedFacePair.first_mem
#print axioms WeightedFacePair.second_mem
#print axioms WeightedFacePair.third_mem

end LeanProject.Algebraic
