import LeanProject.QuarticProof.AffinePatch
import LeanProject.QuarticProof.PolynomialTransform
import LeanProject.QuarticProof.FieldStructure

noncomputable section
open MvPolynomial
open scoped BigOperators
namespace LeanProject.Quartic

variable {n m : ℕ}

theorem affine_inverse_apply (e : Point ≃ᵃ[ℝ] Point) (x : Point) :
    e.symm.toAffineMap (e x) = x := e.symm_apply_apply x

def piolaField (e : Point ≃ᵃ[ℝ] Point) (v : Field n) : Field n :=
  fun K i => ∑ j : Fin 3, C (e.linear (Pi.single j 1) i) *
    aeval (affineCoordinatePolynomial e.symm.toAffineMap) (v K j)

def piolaMap (e : Point ≃ᵃ[ℝ] Point) : Field n →ₗ[ℝ] Field n where
  toFun := piolaField e
  map_add' v w := by
    ext K i
    simp [piolaField, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext K i
    simp [piolaField, Algebra.smul_def, mul_left_comm, ← Finset.mul_sum]

theorem piola_value (e : Point ≃ᵃ[ℝ] Point) (v : Field n) (K : Fin n) (x : Point) :
    value (piolaField e v) K (e x) = e.linear (value v K x) := by
  ext i
  simp only [value, piolaField, map_sum, map_mul, eval_C,
    eval_affine_substitution, affine_inverse_apply]
  exact affine_linear_coordinates e.linear.toLinearMap (fun j => eval x (v K j)) i

theorem piola_degree (e : Point ≃ᵃ[ℝ] Point) (v : Field n)
    (hv : HasDegreeAtMostFour v) : HasDegreeAtMostFour (piolaField e v) := by
  exact fun K i => totalDegree_finsetSum_le (fun j _ =>
    (totalDegree_mul _ _).trans
      ((Nat.add_le_add (totalDegree_C _).le
        ((polynomial_substitution_degree _ (affineCoordinatePolynomial_degree _) _).trans
          (hv K j))).trans (by simp)))

theorem piola_agrees (P : Patch n m) (e : Point ≃ᵃ[ℝ] Point) (v : Field n)
    (hv : AgreesOnIntersections P v) :
    AgreesOnIntersections (affinePatch P e) (piolaField e v) := by
  intro K L y hK hL
  have he : e (e.symm y) = y := e.apply_symm_apply y
  rw [← he] at hK hL ⊢
  exact (piola_value e v K (e.symm y)).trans
    ((congrArg e.linear (hv K L (e.symm y)
      ((affinePatch_mem_cell P e K _).mp hK)
      ((affinePatch_mem_cell P e L _).mp hL))).trans
        (piola_value e v L (e.symm y)).symm)

theorem piola_outer_zero (P : Patch n m) (e : Point ≃ᵃ[ℝ] Point) (v : Field n)
    (hv : VanishesOnOuterBoundary P v) :
    VanishesOnOuterBoundary (affinePatch P e) (piolaField e v) := by
  intro K y hK hf
  have he : e (e.symm y) = y := e.apply_symm_apply y
  rw [← he] at hK hf ⊢
  exact (piola_value e v K (e.symm y)).trans
    ((congrArg e.linear (hv K (e.symm y)
      ((affinePatch_mem_cell P e K _).mp hK)
      ((affinePatch_mem_frontier P e _).mp hf))).trans e.linear.map_zero)

theorem piola_admissible (P : Patch n m) (e : Point ≃ᵃ[ℝ] Point) (v : Field n)
    (hv : IsAdmissibleQuarticField P v) :
    IsAdmissibleQuarticField (affinePatch P e) (piolaField e v) :=
  ⟨piola_degree e v hv.1, piola_agrees P e v hv.2.1, piola_outer_zero P e v hv.2.2⟩

theorem pderiv_affineCoordinatePolynomial (f : Point →ᵃ[ℝ] Point) (j k : Fin 3) :
    pderiv j (affineCoordinatePolynomial f k) = C (f.linear (Pi.single j 1) k) := by
  simp [affineCoordinatePolynomial, pderiv_C_mul, Pi.single_apply]

theorem piola_inverse_coefficients (e : Point ≃ᵃ[ℝ] Point) (j k : Fin 3) :
    ∑ i : Fin 3, e.linear (Pi.single j 1) i * e.symm.linear (Pi.single i 1) k =
      if k = j then 1 else 0 := by
  calc
    _ = ∑ i : Fin 3, e.symm.linear (Pi.single i 1) k * e.linear (Pi.single j 1) i :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    _ = e.symm.linear (e.linear (Pi.single j 1)) k :=
      affine_linear_coordinates e.symm.linear.toLinearMap _ k
    _ = if k = j then 1 else 0 := by
      simp [Pi.single_apply, eq_comm]

theorem piola_inverse_polynomial_coefficients (e : Point ≃ᵃ[ℝ] Point) (j k : Fin 3) :
    (∑ i : Fin 3, C (e.linear (Pi.single j 1) i) *
      C (e.symm.linear (Pi.single i 1) k) : Poly) = if k = j then 1 else 0 := by
  simpa only [map_sum, map_mul, apply_ite, map_one, map_zero] using
    congrArg (C : ℝ →+* Poly) (piola_inverse_coefficients e j k)

set_option maxHeartbeats 800000 in
theorem piola_divergence (e : Point ≃ᵃ[ℝ] Point) (v : Field n) (K : Fin n) :
    divergence (piolaField e v) K =
      aeval (affineCoordinatePolynomial e.symm.toAffineMap) (divergence v K) := by
  calc
    _ = ∑ j : Fin 3, ∑ k : Fin 3,
        aeval (affineCoordinatePolynomial e.symm.toAffineMap) (pderiv k (v K j)) *
          ∑ i : Fin 3, C (e.linear (Pi.single j 1) i) *
            C (e.symm.linear (Pi.single i 1) k) := by
      simp only [divergence, piolaField, map_sum, map_add, map_zero, pderiv_C_mul,
        polynomial_substitution_chain, pderiv_affineCoordinatePolynomial,
        AffineEquiv.coe_linear, LinearEquiv.coe_coe, Fin.sum_univ_succ, Fin.sum_univ_zero,
        add_zero, mul_zero, zero_mul]
      ring
    _ = _ := by
      simp only [piola_inverse_polynomial_coefficients, divergence, map_sum,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem piola_divergenceValue (e : Point ≃ᵃ[ℝ] Point) (v : Field n)
    (K : Fin n) (x : Point) :
    divergenceValue (piolaField e v) K (e x) = divergenceValue v K x := by
  simp only [divergenceValue, piola_divergence, eval_affine_substitution,
    affine_inverse_apply]

#print axioms piola_admissible

end LeanProject.Quartic
