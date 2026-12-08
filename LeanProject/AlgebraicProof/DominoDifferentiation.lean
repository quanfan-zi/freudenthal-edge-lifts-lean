import LeanProject.AlgebraicProof.WeightedMomentsPair
import LeanProject.AlgebraicProof.NodalEdgeValues

noncomputable section
open MvPolynomial
open scoped BigOperators
namespace LeanProject.Algebraic
open LeanProject.Quartic

theorem domino_directional_formula (d : Point) (p q r : Poly) :
    polyDirectional d (p*q^2*r^2) =
      polyDirectional d p*q^2*r^2 +
      2*polyDirectional d q*p*q*r^2 +
      2*polyDirectional d r*p*q^2*r := by
  simp only [polyDirectional, Fin.sum_univ_three, pderiv_mul, pderiv_pow]
  ring

theorem domino_directional_eval_zero (d : Point) (p q r : Poly) (x : Point)
    (htan : polyDirectional d p = 0)
    (hz : MvPolynomial.eval x p = 0 ∨ MvPolynomial.eval x q = 0 ∨
      MvPolynomial.eval x r = 0) :
    MvPolynomial.eval x (polyDirectional d (p*q^2*r^2)) = 0 :=
  hz.elim (fun h => by simp [domino_directional_formula, htan, h])
    (fun h => h.elim (fun h => by simp [domino_directional_formula, htan, h])
      (fun h => by simp [domino_directional_formula, htan, h]))

#print axioms domino_directional_eval_zero
end LeanProject.Algebraic
