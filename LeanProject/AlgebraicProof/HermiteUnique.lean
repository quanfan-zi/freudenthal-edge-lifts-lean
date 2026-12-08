import LeanProject.AlgebraicProof.Decomposition

noncomputable section
open Polynomial
namespace LeanProject.Algebraic

theorem mode_derivative_zero (a b : ℝ) (r : Polynomial ℝ) :
    (corePolynomial a b + betaPolynomial * r).derivative.eval 0 = a := by
  norm_num [corePolynomial, coreAPolynomial, coreBPolynomial, betaPolynomial,
    Polynomial.derivative_mul, Polynomial.derivative_pow]

theorem mode_derivative_one (a b : ℝ) (r : Polynomial ℝ) :
    (corePolynomial a b + betaPolynomial * r).derivative.eval 1 = -b := by
  norm_num [corePolynomial, coreAPolynomial, coreBPolynomial, betaPolynomial,
    Polynomial.derivative_mul, Polynomial.derivative_pow]

theorem scalar_mode_unique (a b a' b' : ℝ) (r r' : Polynomial ℝ)
    (h : corePolynomial a b + betaPolynomial*r = corePolynomial a' b' + betaPolynomial*r') :
    a = a' ∧ b = b' ∧ r = r' :=
  let ha : a = a' := (mode_derivative_zero a b r).symm.trans
    ((congrArg (fun p : Polynomial ℝ => p.derivative.eval 0) h).trans (mode_derivative_zero a' b' r'))
  let hb : b = b' := neg_injective ((mode_derivative_one a b r).symm.trans
    ((congrArg (fun p : Polynomial ℝ => p.derivative.eval 1) h).trans (mode_derivative_one a' b' r')))
  ⟨ha, hb, mul_left_cancel₀ betaPolynomial_monic.ne_zero
    (add_left_cancel (h.trans (congrArg (fun p : Polynomial ℝ => p + betaPolynomial*r')
      (congrArg₂ corePolynomial ha hb)).symm))⟩

#print axioms scalar_mode_unique

theorem assemble_injective {m : ℕ} (k : ℕ) (S : Submodule ℝ (Fin m → ℝ)) :
    Function.Injective (assemble k S) :=
  fun g h heq =>
    let hp := fun i : Fin m => scalar_mode_unique
      ((endpointA k S g : Fin m → ℝ) i) ((endpointB k S g : Fin m → ℝ) i)
      ((endpointA k S h : Fin m → ℝ) i) ((endpointB k S h : Fin m → ℝ) i)
      (coordinatePolynomial S i (remainderCoefficients k S g))
      (coordinatePolynomial S i (remainderCoefficients k S h))
      ((edgeTracePolynomial_formula k S g i).symm.trans
        ((congrArg (coordinatePolynomial S i) heq).trans (edgeTracePolynomial_formula k S h i)))
    Prod.ext
      (Prod.ext (Subtype.ext (funext fun i => (hp i).1))
        (Subtype.ext (funext fun i => (hp i).2.1)))
      (Subtype.ext (Finsupp.ext (fun d => Subtype.ext (funext fun i =>
        (coordinatePolynomial_coeff S (remainderCoefficients k S g) i d).symm.trans
          ((congrArg (fun p : Polynomial ℝ => p.coeff d) (hp i).2.2).trans
            (coordinatePolynomial_coeff S (remainderCoefficients k S h) i d))))))

#print axioms assemble_injective
end LeanProject.Algebraic
