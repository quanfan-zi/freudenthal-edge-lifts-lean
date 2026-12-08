import LeanProject.QuarticProof.Integrals
import LeanProject.QuarticProof.BodyGeometry
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section

open MeasureTheory

namespace LeanProject.Quartic

def orderedMonomial (a b c : ℕ) (p : Point) : ℝ :=
  p 0 ^ a * p 1 ^ b * p 2 ^ c

theorem isCompact_orderedRegion : IsCompact orderedRegion := by
  simpa only [cell0_eq_ordered, orderedRegion] using isCompact_cell bodyCapPatch 0

theorem iterated_orderedMonomial (a b c : ℕ) :
    iteratedOrderedIntegral (orderedMonomial a b c) =
      1 / ((a + b + c + 3 : ℕ) : ℝ) /
        ((b + c + 2 : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ) := by
  norm_num [orderedMonomial, iteratedOrderedIntegral,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    integral_pow, ← mul_div_assoc, ← pow_add, mul_assoc, Nat.add_assoc, Nat.cast_add,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  ring

theorem orderedMonomial_integrableOn (a b c : ℕ) :
    IntegrableOn (orderedMonomial a b c) orderedRegion := by
  exact ((((continuous_apply (0 : Fin 3)).pow a).mul
    ((continuous_apply (1 : Fin 3)).pow b)).mul
      ((continuous_apply (2 : Fin 3)).pow c)).continuousOn.integrableOn_compact
        isCompact_orderedRegion

theorem integral_orderedMonomial (a b c : ℕ) :
    (∫ p in orderedRegion, orderedMonomial a b c p) =
      1 / ((a + b + c + 3 : ℕ) : ℝ) /
        ((b + c + 2 : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ) := by
  exact (integral_orderedRegion_eq_iterated (orderedMonomial a b c)
    (orderedMonomial_integrableOn a b c)).trans (iterated_orderedMonomial a b c)

theorem integral_cell0_orderedMonomial (a b c : ℕ) :
    (∫ p in cell bodyCapPatch 0, orderedMonomial a b c p) =
      1 / ((a + b + c + 3 : ℕ) : ℝ) /
        ((b + c + 2 : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ) := by
  simpa only [cell0_eq_ordered, orderedRegion] using integral_orderedMonomial a b c

def orderedWeight (d : Fin 3 →₀ ℕ) : ℝ :=
  1 / ((d 0 + d 1 + d 2 + 3 : ℕ) : ℝ) /
    ((d 1 + d 2 + 2 : ℕ) : ℝ) / ((d 2 + 1 : ℕ) : ℝ)

def polynomialMomentFormula : Poly →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ orderedWeight

theorem polynomialMomentFormula_monomial (d : Fin 3 →₀ ℕ) (r : ℝ) :
    polynomialMomentFormula (MvPolynomial.monomial d r) = r * orderedWeight d := by
  exact Finsupp.linearCombination_single ℝ r d

def orderedPolynomialIntegral : Poly →ₗ[ℝ] ℝ where
  toFun p := ∫ x in orderedRegion, MvPolynomial.eval x p
  map_add' p q := by
    simpa only [map_add] using
      integral_add (p.continuous_eval.continuousOn.integrableOn_compact isCompact_orderedRegion)
        (q.continuous_eval.continuousOn.integrableOn_compact isCompact_orderedRegion)
  map_smul' r p := by
    simpa only [MvPolynomial.smul_eval, smul_eq_mul, RingHom.id_apply] using
      (integral_smul (μ := volume.restrict orderedRegion) r
        (fun x : Point => MvPolynomial.eval x p))

theorem eval_monomial_ordered (d : Fin 3 →₀ ℕ) (r : ℝ) (x : Point) :
    MvPolynomial.eval x (MvPolynomial.monomial d r) =
      r * orderedMonomial (d 0) (d 1) (d 2) x := by
  simpa only [MvPolynomial.eval_monomial, orderedMonomial, Fin.prod_univ_three] using
    congrArg (fun z : ℝ => r * z)
      (Finsupp.prod_fintype d (fun i e => x i ^ e) (fun _ => pow_zero _))

theorem orderedPolynomialIntegral_monomial (d : Fin 3 →₀ ℕ) (r : ℝ) :
    orderedPolynomialIntegral (MvPolynomial.monomial d r) = r * orderedWeight d := by
  exact (integral_congr_ae (ae_of_all _ (fun x => eval_monomial_ordered d r x))).trans
    ((integral_const_mul (μ := volume.restrict orderedRegion) r
      (orderedMonomial (d 0) (d 1) (d 2))).trans
        (congrArg (fun z : ℝ => r * z) (integral_orderedMonomial (d 0) (d 1) (d 2))))

theorem orderedPolynomialIntegral_eq_formula :
    orderedPolynomialIntegral = polynomialMomentFormula := by
  exact MvPolynomial.linearMap_ext (fun d => LinearMap.ext (fun r =>
    (orderedPolynomialIntegral_monomial d r).trans
      (polynomialMomentFormula_monomial d r).symm))

theorem integral_ordered_polynomial (p : Poly) :
    (∫ x in orderedRegion, MvPolynomial.eval x p) = polynomialMomentFormula p := by
  exact congrArg (fun F : Poly →ₗ[ℝ] ℝ => F p) orderedPolynomialIntegral_eq_formula

theorem integral_cell0_polynomial (p : Poly) :
    (∫ x in cell bodyCapPatch 0, MvPolynomial.eval x p) = polynomialMomentFormula p := by
  simpa only [cell0_eq_ordered, orderedRegion] using integral_ordered_polynomial p

#print axioms integral_cell0_polynomial
#print axioms integral_orderedMonomial

end LeanProject.Quartic
