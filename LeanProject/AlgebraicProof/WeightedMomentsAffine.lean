import LeanProject.AlgebraicProof.WeightedMomentsIntegrationByParts
import LeanProject.QuarticProof.Piola
import LeanProject.QuarticProof.IntegralAffine

noncomputable section
open MvPolynomial MeasureTheory
open scoped BigOperators
namespace LeanProject.Algebraic
open LeanProject.Quartic

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem affine_direction_coefficients (f : Point →ᵃ[ℝ] Point) (c : Point) (k : Fin 3) :
    (∑ j : Fin 3, C (c j)*pderiv j (affineCoordinatePolynomial f k) : Poly) = C (f.linear c k) := by
  simp only [pderiv_affineCoordinatePolynomial, ← map_mul, ← map_sum]
  apply congrArg C
  calc
    _ = ∑ j : Fin 3, f.linear (Pi.single j 1) k*c j :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    _ = _ := affine_linear_coordinates f.linear c k

theorem affine_polyDirectional (f : Point →ᵃ[ℝ] Point) (c d : Point) (p : Poly)
    (hc : f.linear c = d) :
    polyDirectional c (aeval (affineCoordinatePolynomial f) p) =
      aeval (affineCoordinatePolynomial f) (polyDirectional d p) := by
  calc
    _ = ∑ k : Fin 3, aeval (affineCoordinatePolynomial f) (pderiv k p) *
        (∑ j : Fin 3, C (c j)*pderiv j (affineCoordinatePolynomial f k)) := by
      simp only [polyDirectional, polynomial_substitution_chain, Fin.sum_univ_three]
      ring
    _ = ∑ k : Fin 3, aeval (affineCoordinatePolynomial f) (pderiv k p)*C (d k) := by
      simp only [affine_direction_coefficients, hc]
    _ = _ := by
      simp only [polyDirectional, map_sum, map_mul, aeval_C, algebraMap_eq]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem tetraCoordinatePolynomial_eq_affine (v : Fin 4 → Point) (j : Fin 3) :
    tetraCoordinatePolynomial v j = affineCoordinatePolynomial (tetraAffine v) j := by
  norm_num [tetraCoordinatePolynomial, affineCoordinatePolynomial, tetraAffine,
    Fin.sum_univ_three, Pi.single_apply, Fin.ext_iff, -Fin.val_eq_zero_iff, smul_eq_mul]
  ring

theorem tetraPullback_eq_affine_aeval (v : Fin 4 → Point) (p : Poly) :
    tetraPullback v p = aeval (affineCoordinatePolynomial (tetraAffine v)) p := by
  simpa only [tetraPullback, aeval_def, algebraMap_eq] using
    congrArg (fun s : Fin 3 → Poly => MvPolynomial.eval₂ C s p)
      (funext (tetraCoordinatePolynomial_eq_affine v))

theorem tetraPullback_mul (v : Fin 4 → Point) (p q : Poly) :
    tetraPullback v (p*q) = tetraPullback v p * tetraPullback v q := by
  simp [tetraPullback]

theorem tetraPullback_pow (v : Fin 4 → Point) (p : Poly) (r : ℕ) :
    tetraPullback v (p^r) = tetraPullback v p ^ r := by
  simp [tetraPullback]

theorem tetraPullback_directional (v : Fin 4 → Point) (c d : Point) (p : Poly)
    (hc : (tetraAffine v).linear c = d) :
    tetraPullback v (polyDirectional d p) = polyDirectional c (tetraPullback v p) := by
  rw [tetraPullback_eq_affine_aeval, tetraPullback_eq_affine_aeval]
  exact (affine_polyDirectional (tetraAffine v) c d p hc).symm

theorem integral_tetra_directional (v : Fin 4 → Point) (c d : Point) (p : Poly)
    (hdet : |LinearMap.det (tetraAffine v).linear| = 1)
    (hc : (tetraAffine v).linear c = d) :
    (∫ x in convexHull ℝ (Set.range v), MvPolynomial.eval x (polyDirectional d p)) =
      polynomialMomentFormula (polyDirectional c (tetraPullback v p)) :=
  (integral_tetra_polynomial v (polyDirectional d p) hdet).trans
    (congrArg polynomialMomentFormula (tetraPullback_directional v c d p hc))

#print axioms tetraPullback_directional
#print axioms integral_tetra_directional

end LeanProject.Algebraic
