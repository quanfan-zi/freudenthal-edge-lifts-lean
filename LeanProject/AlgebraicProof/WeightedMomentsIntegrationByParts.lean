import LeanProject.AlgebraicProof.WeightedMomentsReference
import LeanProject.AlgebraicProof.WeightedMomentsArithmetic

noncomputable section
open MvPolynomial MeasureTheory
open scoped BigOperators
namespace LeanProject.Algebraic
open LeanProject.Quartic

def referenceDerivativeMoment (j : Fin 3) : Poly →ₗ[ℝ] ℝ :=
  polynomialMomentFormula.comp (pderiv j).toLinearMap

theorem moment_referenceCxyz (r : ℝ) (a b c : ℕ) :
    polynomialMomentFormula (referenceCxyz r a b c) =
      r * (1 / ((a+b+c+3 : ℕ) : ℝ) /
        ((b+c+2 : ℕ) : ℝ) / ((c+1 : ℕ) : ℝ)) :=
  polynomialMomentFormula_Cxyz r a b c

theorem referenceDerivativeMoment_zero :
    referenceDerivativeMoment 0 = facetMoment 0 - facetMoment 1 := by
  apply linearMap_ext_Cxyz
  intro r a b c
  change polynomialMomentFormula (pderiv 0 (referenceCxyz r a b c)) =
    facetMoment 0 (referenceCxyz r a b c) - facetMoment 1 (referenceCxyz r a b c)
  rw [pderiv_referenceCxyz_zero, moment_referenceCxyz,
    facetMoment_zero_Cxyz, facetMoment_one_Cxyz]
  simpa only [mul_assoc, mul_sub] using
    congrArg (fun z : ℝ => r*z) (orderedWeight_difference_zero a b c)

theorem referenceDerivativeMoment_one :
    referenceDerivativeMoment 1 = facetMoment 1 - facetMoment 2 := by
  apply linearMap_ext_Cxyz
  intro r a b c
  change polynomialMomentFormula (pderiv 1 (referenceCxyz r a b c)) =
    facetMoment 1 (referenceCxyz r a b c) - facetMoment 2 (referenceCxyz r a b c)
  rw [pderiv_referenceCxyz_one, moment_referenceCxyz,
    facetMoment_one_Cxyz, facetMoment_two_Cxyz]
  simpa only [mul_assoc, mul_sub] using
    congrArg (fun z : ℝ => r*z) (orderedWeight_difference_one a b c)

theorem referenceDerivativeMoment_two :
    referenceDerivativeMoment 2 = facetMoment 2 - facetMoment 3 := by
  apply linearMap_ext_Cxyz
  intro r a b c
  change polynomialMomentFormula (pderiv 2 (referenceCxyz r a b c)) =
    facetMoment 2 (referenceCxyz r a b c) - facetMoment 3 (referenceCxyz r a b c)
  rw [pderiv_referenceCxyz_two, moment_referenceCxyz,
    facetMoment_two_Cxyz, facetMoment_three_Cxyz]
  simpa only [mul_assoc, mul_sub, mul_ite, mul_zero] using
    congrArg (fun z : ℝ => r*z) (orderedWeight_difference_two a b c)

theorem reference_pderiv_zero (p : Poly) :
    polynomialMomentFormula (pderiv 0 p) = facetMoment 0 p - facetMoment 1 p :=
  congrArg (fun F : Poly →ₗ[ℝ] ℝ => F p) referenceDerivativeMoment_zero

theorem reference_pderiv_one (p : Poly) :
    polynomialMomentFormula (pderiv 1 p) = facetMoment 1 p - facetMoment 2 p :=
  congrArg (fun F : Poly →ₗ[ℝ] ℝ => F p) referenceDerivativeMoment_one

theorem reference_pderiv_two (p : Poly) :
    polynomialMomentFormula (pderiv 2 p) = facetMoment 2 p - facetMoment 3 p :=
  congrArg (fun F : Poly →ₗ[ℝ] ℝ => F p) referenceDerivativeMoment_two

theorem integral_pderiv_zero (p : Poly) :
    (∫ x in orderedRegion, MvPolynomial.eval x (pderiv 0 p)) =
      facetMoment 0 p - facetMoment 1 p :=
  (integral_ordered_polynomial (pderiv 0 p)).trans (reference_pderiv_zero p)

theorem integral_pderiv_one (p : Poly) :
    (∫ x in orderedRegion, MvPolynomial.eval x (pderiv 1 p)) =
      facetMoment 1 p - facetMoment 2 p :=
  (integral_ordered_polynomial (pderiv 1 p)).trans (reference_pderiv_one p)

theorem integral_pderiv_two (p : Poly) :
    (∫ x in orderedRegion, MvPolynomial.eval x (pderiv 2 p)) =
      facetMoment 2 p - facetMoment 3 p :=
  (integral_ordered_polynomial (pderiv 2 p)).trans (reference_pderiv_two p)

def polyDirectional (d : Point) (p : Poly) : Poly :=
  ∑ j : Fin 3, C (d j) * pderiv j p

theorem moment_C_mul (r : ℝ) (p : Poly) :
    polynomialMomentFormula (C r*p) = r*polynomialMomentFormula p := by
  simp only [MvPolynomial.C_mul', map_smul, smul_eq_mul]

theorem reference_directional_moment (d : Point) (p : Poly) :
    polynomialMomentFormula (polyDirectional d p) =
      d 0*(facetMoment 0 p-facetMoment 1 p) +
      d 1*(facetMoment 1 p-facetMoment 2 p) +
      d 2*(facetMoment 2 p-facetMoment 3 p) := by
  simp only [polyDirectional, Fin.sum_univ_three, map_add, moment_C_mul,
    reference_pderiv_zero, reference_pderiv_one, reference_pderiv_two]

#print axioms integral_pderiv_zero
#print axioms integral_pderiv_one
#print axioms integral_pderiv_two
#print axioms reference_directional_moment

end LeanProject.Algebraic
