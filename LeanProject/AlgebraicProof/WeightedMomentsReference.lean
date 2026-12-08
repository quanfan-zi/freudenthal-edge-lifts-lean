import LeanProject.QuarticProof.IntegralCalculations
import LeanProject.QuarticProof.PolynomialTransform

noncomputable section
open MvPolynomial
open scoped BigOperators

namespace LeanProject.Algebraic
open LeanProject.Quartic

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def referenceCxyz (r : ℝ) (a b c : ℕ) : Poly :=
  C r * X 0^a * X 1^b * X 2^c

theorem monomial_eq_referenceCxyz (d : Fin 3 →₀ ℕ) (r : ℝ) :
    monomial d r = referenceCxyz r (d 0) (d 1) (d 2) := by
  simpa only [MvPolynomial.monomial_eq, referenceCxyz, Fin.prod_univ_three, mul_assoc] using
    congrArg (fun z : Poly => C r * z)
      (Finsupp.prod_fintype d (fun i e => (X i : Poly)^e) (fun _ => pow_zero _))

def triangleWeight (d : Fin 3 →₀ ℕ) : ℝ :=
  if d 2 = 0 then 1 / ((d 0 + d 1 + 2 : ℕ) : ℝ) / ((d 1 + 1 : ℕ) : ℝ) else 0

def triangleMoment : Poly →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ triangleWeight

theorem triangleMoment_monomial (d : Fin 3 →₀ ℕ) (r : ℝ) :
    triangleMoment (monomial d r) = r * triangleWeight d :=
  Finsupp.linearCombination_single ℝ r d

theorem triangleMoment_Cxyz (r : ℝ) (a b c : ℕ) :
    triangleMoment (referenceCxyz r a b c) =
      if c = 0 then r * (1 / ((a+b+2 : ℕ) : ℝ) / ((b+1 : ℕ) : ℝ)) else 0 := by
  simp only [referenceCxyz, C_apply, X_pow_eq_monomial, monomial_mul,
    triangleMoment_monomial, mul_one]
  norm_num [triangleWeight, Finsupp.add_apply, Finsupp.single_apply, Fin.ext_iff, mul_ite]

def facetCoordinates : Fin 4 → Fin 3 → Poly :=
  ![![1,X 0,X 1], ![X 0,X 0,X 1], ![X 0,X 1,X 1], ![X 0,X 1,0]]

def facetPolynomial (r : Fin 4) : Poly →ₐ[ℝ] Poly := aeval (facetCoordinates r)

def facetMoment (r : Fin 4) : Poly →ₗ[ℝ] ℝ :=
  triangleMoment.comp (facetPolynomial r).toLinearMap

theorem facetPolynomial_zero_Cxyz (r : ℝ) (a b c : ℕ) :
    facetPolynomial 0 (referenceCxyz r a b c) = referenceCxyz r b c 0 := by
  simp [facetPolynomial, facetCoordinates, referenceCxyz, algebraMap_eq,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem facetPolynomial_one_Cxyz (r : ℝ) (a b c : ℕ) :
    facetPolynomial 1 (referenceCxyz r a b c) = referenceCxyz r (a+b) c 0 := by
  simp [facetPolynomial, facetCoordinates, referenceCxyz, algebraMap_eq, pow_add, mul_assoc,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem facetPolynomial_two_Cxyz (r : ℝ) (a b c : ℕ) :
    facetPolynomial 2 (referenceCxyz r a b c) = referenceCxyz r a (b+c) 0 := by
  simp [facetPolynomial, facetCoordinates, referenceCxyz, algebraMap_eq, pow_add, mul_assoc,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem facetPolynomial_three_Cxyz (r : ℝ) (a b c : ℕ) :
    facetPolynomial 3 (referenceCxyz r a b c) =
      if c = 0 then referenceCxyz r a b 0 else 0 := by
  cases c <;> simp [facetPolynomial, facetCoordinates, referenceCxyz, algebraMap_eq,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

theorem linearMap_ext_Cxyz (F G : Poly →ₗ[ℝ] ℝ)
    (h : ∀ (r : ℝ) (a b c : ℕ), F (referenceCxyz r a b c) = G (referenceCxyz r a b c)) :
    F = G := by
  exact MvPolynomial.linearMap_ext (fun d => LinearMap.ext (fun r => by
    simpa only [LinearMap.comp_apply, monomial_eq_referenceCxyz] using h r (d 0) (d 1) (d 2)))

theorem pderiv_referenceCxyz_zero (r : ℝ) (a b c : ℕ) :
    pderiv 0 (referenceCxyz r a b c) = referenceCxyz (r*a) (a-1) b c := by
  norm_num [referenceCxyz, pderiv_mul, pderiv_pow, pderiv_C_mul, Fin.ext_iff,
    -Fin.val_eq_zero_iff, map_mul, map_natCast]
  ring

theorem pderiv_referenceCxyz_one (r : ℝ) (a b c : ℕ) :
    pderiv 1 (referenceCxyz r a b c) = referenceCxyz (r*b) a (b-1) c := by
  norm_num [referenceCxyz, pderiv_mul, pderiv_pow, pderiv_C_mul, Fin.ext_iff,
    -Fin.val_eq_zero_iff, map_mul, map_natCast]
  ring

theorem pderiv_referenceCxyz_two (r : ℝ) (a b c : ℕ) :
    pderiv 2 (referenceCxyz r a b c) = referenceCxyz (r*c) a b (c-1) := by
  norm_num [referenceCxyz, pderiv_mul, pderiv_pow, pderiv_C_mul, Fin.ext_iff,
    -Fin.val_eq_zero_iff, map_mul, map_natCast]
  ring

theorem facetMoment_zero_Cxyz (r : ℝ) (a b c : ℕ) :
    facetMoment 0 (referenceCxyz r a b c) =
      r * (1 / ((b+c+2 : ℕ) : ℝ) / ((c+1 : ℕ) : ℝ)) := by
  change triangleMoment (facetPolynomial 0 (referenceCxyz r a b c)) = _
  rw [facetPolynomial_zero_Cxyz, triangleMoment_Cxyz, if_pos rfl]

theorem facetMoment_one_Cxyz (r : ℝ) (a b c : ℕ) :
    facetMoment 1 (referenceCxyz r a b c) =
      r * (1 / ((a+b+c+2 : ℕ) : ℝ) / ((c+1 : ℕ) : ℝ)) := by
  change triangleMoment (facetPolynomial 1 (referenceCxyz r a b c)) = _
  rw [facetPolynomial_one_Cxyz, triangleMoment_Cxyz, if_pos rfl]

theorem facetMoment_two_Cxyz (r : ℝ) (a b c : ℕ) :
    facetMoment 2 (referenceCxyz r a b c) =
      r * (1 / ((a+b+c+2 : ℕ) : ℝ) / ((b+c+1 : ℕ) : ℝ)) := by
  change triangleMoment (facetPolynomial 2 (referenceCxyz r a b c)) = _
  rw [facetPolynomial_two_Cxyz]
  simpa only [Nat.add_assoc, if_pos rfl] using triangleMoment_Cxyz r a (b+c) 0

theorem facetMoment_three_Cxyz (r : ℝ) (a b c : ℕ) :
    facetMoment 3 (referenceCxyz r a b c) =
      if c = 0 then r * (1 / ((a+b+2 : ℕ) : ℝ) / ((b+1 : ℕ) : ℝ)) else 0 := by
  change triangleMoment (facetPolynomial 3 (referenceCxyz r a b c)) = _
  rw [facetPolynomial_three_Cxyz]
  split_ifs <;> simp [triangleMoment_Cxyz]

#print axioms triangleMoment_Cxyz

end LeanProject.Algebraic
