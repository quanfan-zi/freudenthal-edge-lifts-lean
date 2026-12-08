import LeanProject.QuarticProof.IntegralMonomials

noncomputable section

open MvPolynomial

namespace LeanProject.Quartic

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem polynomialMomentFormula_Cxyz (r : ℝ) (a b c : ℕ) :
    polynomialMomentFormula (C r * X 0 ^ a * X 1 ^ b * X 2 ^ c) =
      r * (1 / ((a + b + c + 3 : ℕ) : ℝ) /
        ((b + c + 2 : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ)) := by
  simp only [MvPolynomial.C_apply, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul, polynomialMomentFormula_monomial,
    mul_one]
  norm_num [orderedWeight, Finsupp.add_apply, Finsupp.single_apply, Fin.ext_iff]

end LeanProject.Quartic
