import LeanProject.AlgebraicProof.DominoData
import LeanProject.AlgebraicProof.WeightedMomentsPair
import LeanProject.AlgebraicProof.NodalEdgeValues

noncomputable section
open MvPolynomial
namespace LeanProject.Algebraic
open LeanProject.Quartic

def dominoSingle {v : ℕ} (a b c : Fin v) (s : Fin 3) : Fin v := ![a,b,c] s

def dominoMultiplier {n v : ℕ} (lam : Fin n → Fin v → Poly)
    (a b c : Fin v) (s : Fin 3) : Fin n → Poly :=
  fun J => ![lam J b*lam J c, lam J a*lam J c, lam J a*lam J b] s

def quinticDominoAt {n v : ℕ} (lam : Fin n → Fin v → Poly)
    (a b c : Fin v) (s : Fin 3) (d : Point) : Field n :=
  tripleDirectionField lam a b c (dominoMultiplier lam a b c s) d

def quinticDomino {n v : ℕ} (lam : Fin n → Fin v → Poly)
    (a b c : Fin v) (d : Point) : Field n :=
  tripleDirectionField lam a b c (fun J => lam J b*lam J c) d

theorem quinticDominoAt_zero {n v : ℕ} (lam : Fin n → Fin v → Poly)
    (a b c : Fin v) (d : Point) : quinticDominoAt lam a b c 0 d = quinticDomino lam a b c d := rfl

structure DominoNodalData {n m v : ℕ} (P : Patch n m)
    (lam : Fin n → Fin v → Poly) (a b c : Fin v) where
  degree : ∀ J u, (lam J u).totalDegree ≤ 1
  agrees : CoordinatesAgree P lam
  ids : Fin n → Fin 4 → Fin v
  edge_value : ∀ J i j u t,
    MvPolynomial.eval (segmentPoint (P.vertices J i) (P.vertices J j) t) (lam J u) =
      nodalEdgeValue (ids J i) (ids J j) u t
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  boundary : ∀ J x, x ∈ cell P J → x ∈ frontier (region P) →
    MvPolynomial.eval x (lam J a)*MvPolynomial.eval x (lam J b)*
      MvPolynomial.eval x (lam J c) = 0

def dominoFlux {n m v : ℕ} {P : Patch n m} {lam : Fin n → Fin v → Poly}
    {a b c : Fin v} {K L : Fin n} (D : WeightedFacePair P lam a b c K L) (d : Point) : ℝ :=
  D.plusDirection d 2-D.plusDirection d 1

def normalizedDominoField {n m v : ℕ} {P : Patch n m} {lam : Fin n → Fin v → Poly}
    {a b c : Fin v} {K L : Fin n} (D : WeightedFacePair P lam a b c K L)
    (s : Fin 3) (d : Point) : Field n :=
  (1260/dominoFlux D d) • quinticDominoAt lam a b c s d

theorem dominoMultiplier_degree {n v : ℕ} {lam : Fin n → Fin v → Poly}
    {a b c : Fin v} (hlam : ∀ J u, (lam J u).totalDegree ≤ 1) (s : Fin 3) (J : Fin n) :
    (dominoMultiplier lam a b c s J).totalDegree ≤ 2 := by
  fin_cases s
  · exact Boundary.degree_mul_le (hlam J b) (hlam J c)
  · exact Boundary.degree_mul_le (hlam J a) (hlam J c)
  · exact Boundary.degree_mul_le (hlam J a) (hlam J b)

theorem quinticDominoAt_degree {n v : ℕ} {lam : Fin n → Fin v → Poly}
    {a b c : Fin v} (hlam : ∀ J u, (lam J u).totalDegree ≤ 1) (s : Fin 3) (d : Point) :
    HasDegreeAtMost 5 (quinticDominoAt lam a b c s d) :=
  fun J j => Boundary.degree_mul_le (MvPolynomial.totalDegree_C (d j)).le
    (Boundary.degree_mul_le
      (Boundary.degree_mul_le (Boundary.degree_mul_le (hlam J a) (hlam J b)) (hlam J c))
      (dominoMultiplier_degree hlam s J))

theorem quinticDominoAt_outside {n m v : ℕ} {P : Patch n m} {lam : Fin n → Fin v → Poly}
    {a b c : Fin v} {K L : Fin n} (D : WeightedFacePair P lam a b c K L)
    (s : Fin 3) (d : Point) (J : Fin n) (hK : J ≠ K) (hL : J ≠ L) :
    quinticDominoAt lam a b c s d J = 0 := by
  funext j
  simp only [quinticDominoAt, tripleDirectionField, scalarDirectionField,
    D.outside J hK hL, zero_mul, mul_zero, Pi.zero_apply]

theorem normalizedDominoField_degree {n m v : ℕ} {P : Patch n m}
    {lam : Fin n → Fin v → Poly} {a b c : Fin v} {K L : Fin n}
    (D : WeightedFacePair P lam a b c K L) (hlam : ∀ J u, (lam J u).totalDegree ≤ 1)
    (s : Fin 3) (d : Point) : HasDegreeAtMost 5 (normalizedDominoField D s d) :=
  fun J j => (MvPolynomial.totalDegree_smul_le (1260/dominoFlux D d)
    (quinticDominoAt lam a b c s d J j)).trans (quinticDominoAt_degree hlam s d J j)

#print axioms quinticDominoAt_degree
#print axioms quinticDominoAt_outside

end LeanProject.Algebraic
