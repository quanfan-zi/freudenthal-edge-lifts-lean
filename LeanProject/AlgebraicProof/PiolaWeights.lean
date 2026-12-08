import LeanProject.AlgebraicProof.ReferenceWeightData
import LeanProject.AlgebraicProof.MomentControl
import LeanProject.QuarticProof.PiolaStatements

noncomputable section
open scoped BigOperators
namespace LeanProject.Algebraic
open LeanProject.Quartic

variable {n m : ℕ}

def pullbackScalar (e : Point ≃ᵃ[ℝ] Point) (b : Fin n → Poly) : Fin n → Poly :=
  fun K => MvPolynomial.aeval (affineCoordinatePolynomial e.symm.toAffineMap) (b K)

theorem pullbackScalar_eval (e : Point ≃ᵃ[ℝ] Point) (b : Fin n → Poly)
    (K : Fin n) (y : Point) :
    MvPolynomial.eval y (pullbackScalar e b K) = MvPolynomial.eval (e.symm y) (b K) :=
  eval_affine_substitution _ _ _

theorem pullbackScalar_image (e : Point ≃ᵃ[ℝ] Point) (b : Fin n → Poly)
    (K : Fin n) (x : Point) :
    MvPolynomial.eval (e x) (pullbackScalar e b K) = MvPolynomial.eval x (b K) :=
  (pullbackScalar_eval e b K (e x)).trans
    (congrArg (fun y => MvPolynomial.eval y (b K)) (e.symm_apply_apply x))

theorem inverse_mem_cell (P : Patch n m) (e : Point ≃ᵃ[ℝ] Point) (K : Fin n)
    (y : Point) (hy : y ∈ cell (affinePatch P e) K) : e.symm y ∈ cell P K :=
  (affinePatch_mem_cell P e K _).mp ((e.apply_symm_apply y).symm ▸ hy)

theorem piola_vector_edges (P : Patch n m) (e : Point ≃ᵃ[ℝ] Point)
    (v : Field n) (hv : VanishesVectorOnEdges P v) :
    VanishesVectorOnEdges (affinePatch P e) (piolaField e v) :=
  fun K i j hij t ht =>
    (congrArg (value (piolaField e v) K)
      (affine_segment e (P.vertices K i) (P.vertices K j) t).symm).trans
        ((piola_value e v K _).trans
          ((congrArg e.linear (hv K i j hij t ht)).trans e.linear.map_zero))

theorem piola_target_support (P : Patch n m) (e : Point ≃ᵃ[ℝ] Point)
    (v : Field n) (hv : SupportedOnTargetStar P v) :
    SupportedOnTargetStar (affinePatch P e) (piolaField e v) :=
  fun K hK => funext fun j => by simp [piolaField, hv K hK]

theorem piola_mulPower (e : Point ≃ᵃ[ℝ] Point) (b : Fin n → Poly)
    (r : ℕ) (v : Field n) :
    piolaField e (mulField (fun K => b K ^ r) v) =
      mulField (fun K => pullbackScalar e b K ^ r) (piolaField e v) :=
  funext fun K => funext fun j => by
    simp [piolaField, mulField, pullbackScalar, Finset.mul_sum, mul_left_comm, mul_assoc]

def piolaWeightData {P : Patch n m} {S : Submodule ℝ (Fin m → ℝ)}
    {L : EdgeData S →ₗ[ℝ] Field n} (e : Point ≃ᵃ[ℝ] Point)
    (W : ReferenceWeightData P S L) :
    ReferenceWeightData (affinePatch P e) S ((piolaMap e).comp L) where
  b := pullbackScalar e W.b
  degree K := (polynomial_substitution_degree _ (affineCoordinatePolynomial_degree _) _).trans
    (W.degree K)
  agrees K J y hK hJ := (pullbackScalar_eval e W.b K y).trans
    ((W.agrees K J (e.symm y) (inverse_mem_cell P e K y hK)
      (inverse_mem_cell P e J y hJ)).trans (pullbackScalar_eval e W.b J y).symm)
  target i t ht :=
    (congrArg (fun x => MvPolynomial.eval x (pullbackScalar e W.b (P.targetCells i)))
      (affine_segment e P.A P.B t).symm).trans
        ((pullbackScalar_image e W.b _ _).trans (W.target i t ht))
  edges g := piola_vector_edges P e (L g) (W.edges g)
  support r hr a := (piola_mulPower e W.b r (L (a,0))) ▸
    piola_target_support P e _ (W.support r hr a)
  hpre := W.hpre
  target_vertices a := match W.target_vertices a with
    | ⟨i,j,hij,hi,hj⟩ => ⟨i,j,hij,congrArg e hi,congrArg e hj⟩

theorem piola_weighted_moments (P : Patch n m) (S : Submodule ℝ (Fin m → ℝ))
    (L : EdgeData S →ₗ[ℝ] Field n) (b : Fin n → Poly) (e : Point ≃ᵃ[ℝ] Point)
    (hdet : |LinearMap.det e.toAffineMap.linear| = 1) (h : WeightedMomentsZero P L b) :
    WeightedMomentsZero (affinePatch P e) ((piolaMap e).comp L) (pullbackScalar e b) := by
  intro r g
  change totalMoments (affinePatch P e)
    (mulField (fun K => pullbackScalar e b K ^ r) (piolaField e (L g))) = 0
  rw [← piola_mulPower, totalMoments_apply, piola_moments P e hdet]
  simpa only [totalMoments_apply] using h r g

#print axioms piolaWeightData
#print axioms piola_weighted_moments
end LeanProject.Algebraic
