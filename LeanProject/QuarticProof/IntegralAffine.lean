import LeanProject.QuarticProof.IntegralMonomials
import LeanProject.QuarticProof.AffineMeasure

noncomputable section

open MeasureTheory
open MvPolynomial
open scoped BigOperators

namespace LeanProject.Quartic

def tetraCoordinatePolynomial (v : Fin 4 → Point) (j : Fin 3) : Poly :=
  X 0 * C (v 2 j - v 0 j) + X 1 * C (v 3 j - v 2 j) +
    X 2 * C (v 1 j - v 3 j) + C (v 0 j)

def tetraPullback (v : Fin 4 → Point) (p : Poly) : Poly :=
  MvPolynomial.eval₂ MvPolynomial.C (tetraCoordinatePolynomial v) p

theorem eval_tetraCoordinatePolynomial (v : Fin 4 → Point) (x : Point) (j : Fin 3) :
    MvPolynomial.eval x (tetraCoordinatePolynomial v j) = tetraAffine v x j := by
  simp [tetraCoordinatePolynomial, tetraAffine, smul_eq_mul]

theorem polynomial_eval_comp_C (x : Point) :
    (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id ℝ := by
  exact RingHom.ext (fun r => MvPolynomial.eval_C r)

theorem eval_tetraPullback (v : Fin 4 → Point) (p : Poly) (x : Point) :
    MvPolynomial.eval x (tetraPullback v p) = MvPolynomial.eval (tetraAffine v x) p := by
  simp only [tetraPullback, MvPolynomial.eval_eval₂, polynomial_eval_comp_C,
    eval_tetraCoordinatePolynomial, MvPolynomial.eval₂_id]

theorem integral_tetraAffine_image (v : Fin 4 → Point) (f : Point → ℝ)
    (hdet : |LinearMap.det (tetraAffine v).linear| = 1) :
    (∫ x in convexHull ℝ (Set.range v), f x) =
      ∫ x in orderedRegion, f (tetraAffine v x) := by
  simpa only [orderedRegion, tetraAffine_image_ordered] using
    (affine_measurePreserving_of_abs_det_one (tetraAffine v) hdet).setIntegral_image_emb
      (affine_measurableEmbedding_of_det_ne_zero (tetraAffine v)
        (fun hz => by simp [hz] at hdet)) f orderedRegion

theorem integral_tetra_polynomial (v : Fin 4 → Point) (p : Poly)
    (hdet : |LinearMap.det (tetraAffine v).linear| = 1) :
    (∫ x in convexHull ℝ (Set.range v), MvPolynomial.eval x p) =
      polynomialMomentFormula (tetraPullback v p) := by
  exact (integral_tetraAffine_image v (fun x => MvPolynomial.eval x p) hdet).trans
    ((setIntegral_congr_fun measurableSet_orderedRegion
      (fun x _ => (eval_tetraPullback v p x).symm)).trans
        (integral_ordered_polynomial (tetraPullback v p)))

theorem moments_eq_formula_of_abs_det_one {n m : ℕ} (P : Patch n m)
    (v : Field n) (K : Fin n)
    (hdet : |LinearMap.det (tetraAffine (P.vertices K)).linear| = 1) :
    moments P v K = polynomialMomentFormula
      (tetraPullback (P.vertices K) (divergence v K)) := by
  exact integral_tetra_polynomial (P.vertices K) (divergence v K) hdet

theorem bodyCap_abs_det :
    ∀ K : Fin 8, |LinearMap.det (tetraAffine (bodyCapVertices K)).linear| = 1 := by
  norm_num [Fin.forall_fin_succ, ← LinearMap.det_toMatrix', tetraAffine,
    LinearMap.toMatrix'_apply, Matrix.det_fin_three, bodyCapVertices, bodyA, bodyB,
    ringVertices, smul_eq_mul, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Pi.single_apply,
    Fin.ext_iff]

theorem bodyCap_moments_eq_formula (v : Field 8) (K : Fin 8) :
    moments bodyCapPatch v K = polynomialMomentFormula
      (tetraPullback (bodyCapVertices K) (divergence v K)) := by
  exact moments_eq_formula_of_abs_det_one bodyCapPatch v K (bodyCap_abs_det K)

#print axioms integral_tetra_polynomial
#print axioms bodyCap_moments_eq_formula

end LeanProject.Quartic
