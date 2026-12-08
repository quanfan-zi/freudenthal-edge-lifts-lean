import LeanProject.AlgebraicProof.Decomposition
import LeanProject.AlgebraicProof.HermiteUnique
import Mathlib.Tactic.Abel

noncomputable section
open scoped BigOperators
namespace LeanProject.Algebraic
open Polynomial
variable {m : ℕ}
set_option backward.isDefEq.respectTransparency false
theorem extendPolynomialOperator_coordinate (S : Submodule ℝ (Fin m → ℝ))
    (T : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ) (u : ℕ →₀ S) (i : Fin m) :
    coordinatePolynomial S i (extendPolynomialOperator S T u) = T (coordinatePolynomial S i u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single d s =>
    simp only [extendPolynomialOperator, Finsupp.lsum_single]
    rw [coordinatePolynomial_scalarPolynomial, coordinatePolynomial_single,
      ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul,
      map_smul, Polynomial.smul_eq_C_mul, mul_comm]

def coefficientDerivativeAt (S : Submodule ℝ (Fin m → ℝ)) (t : ℝ) :
    (ℕ →₀ S) →ₗ[ℝ] S :=
  (coefficientEval S t).comp (extendPolynomialOperator S Polynomial.derivative)

theorem coefficientDerivativeAt_component (S : Submodule ℝ (Fin m → ℝ))
    (u : ℕ →₀ S) (i : Fin m) (t : ℝ) :
    (coefficientDerivativeAt S t u : Fin m → ℝ) i =
      (coordinatePolynomial S i u).derivative.eval t :=
  (coordinatePolynomial_eval S (extendPolynomialOperator S Polynomial.derivative u) i t).symm.trans
    (congrArg (Polynomial.eval t) (extendPolynomialOperator_coordinate S Polynomial.derivative u i))

def residualCoefficients (S : Submodule ℝ (Fin m → ℝ)) :
    (ℕ →₀ S) →ₗ[ℝ] (ℕ →₀ S) where
  toFun u := u -
    (scalarPolynomial S coreAPolynomial (coefficientDerivativeAt S 0 u) +
      scalarPolynomial S coreBPolynomial (-coefficientDerivativeAt S 1 u))
  map_add' u v := by
    simp only [map_add, map_neg]
    abel
  map_smul' r u := by
    simp [smul_sub, smul_add]
    exact (congrArg (r • u - ·)
      ((smul_add r
        (scalarPolynomial S coreAPolynomial (coefficientDerivativeAt S 0 u))
        (-(scalarPolynomial S coreBPolynomial (coefficientDerivativeAt S 1 u)))).trans
        (congrArg (r • scalarPolynomial S coreAPolynomial (coefficientDerivativeAt S 0 u) + ·)
          (smul_neg r (scalarPolynomial S coreBPolynomial (coefficientDerivativeAt S 1 u))))).symm).trans
      (smul_sub r u
        (scalarPolynomial S coreAPolynomial (coefficientDerivativeAt S 0 u) +
          -(scalarPolynomial S coreBPolynomial (coefficientDerivativeAt S 1 u)))).symm
theorem coordinatePolynomial_residual (S : Submodule ℝ (Fin m → ℝ))
    (u : ℕ →₀ S) (i : Fin m) :
    coordinatePolynomial S i (residualCoefficients S u) = scalarResidual (coordinatePolynomial S i u) :=
  ((coordinatePolynomial S i).map_sub u
    (scalarPolynomial S coreAPolynomial (coefficientDerivativeAt S 0 u) +
      scalarPolynomial S coreBPolynomial (-coefficientDerivativeAt S 1 u))).trans
    ((congrArg (coordinatePolynomial S i u - ·)
      ((coordinatePolynomial S i).map_add
        (scalarPolynomial S coreAPolynomial (coefficientDerivativeAt S 0 u))
        (scalarPolynomial S coreBPolynomial (-coefficientDerivativeAt S 1 u)))).trans
      (by simp [coordinatePolynomial_scalarPolynomial, coefficientDerivativeAt_component,
        scalarResidual, corePolynomial]))
def quotientCoefficients (S : Submodule ℝ (Fin m → ℝ)) :
    (ℕ →₀ S) →ₗ[ℝ] (ℕ →₀ S) :=
  (extendPolynomialOperator S quotientLinearMap).comp (residualCoefficients S)

theorem coordinatePolynomial_quotient (S : Submodule ℝ (Fin m → ℝ))
    (u : ℕ →₀ S) (i : Fin m) :
    coordinatePolynomial S i (quotientCoefficients S u) =
      quotientLinearMap (scalarResidual (coordinatePolynomial S i u)) :=
  (extendPolynomialOperator_coordinate S quotientLinearMap (residualCoefficients S u) i).trans
    (congrArg quotientLinearMap (coordinatePolynomial_residual S u i))


theorem corePolynomial_natDegree (a b : ℝ) : (corePolynomial a b).natDegree ≤ 3 :=
  (Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_mul_C_le _ _).trans coreAPolynomial_natDegree)
    ((Polynomial.natDegree_mul_C_le _ _).trans coreBPolynomial_natDegree))

theorem scalarResidual_natDegree_lt (k : ℕ) (hk : 4 ≤ k) (p : Polynomial ℝ)
    (hp : p.degree < k) : (scalarResidual p).natDegree < k :=
  (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt
    (natDegree_lt_of_degree_lt_of_pos p k (by omega) hp)
    ((corePolynomial_natDegree _ _).trans_lt (by omega)))

theorem scalarQuotient_degree_lt (k : ℕ) (hk : 4 ≤ k) (p : Polynomial ℝ)
    (hp : p.degree < k) (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 0) :
    (quotientLinearMap (scalarResidual p)).degree < ((k-4 : ℕ) : WithBot ℕ) :=
  if hq : quotientLinearMap (scalarResidual p) = 0 then
    (congrArg Polynomial.degree hq).trans_lt (by simp)
  else
    let hdeg : 4 + (quotientLinearMap (scalarResidual p)).natDegree = (scalarResidual p).natDegree :=
      (congrArg (· + (quotientLinearMap (scalarResidual p)).natDegree) betaPolynomial_natDegree.symm).trans
        ((Polynomial.natDegree_mul betaPolynomial_monic.ne_zero hq).symm.trans
          (congrArg Polynomial.natDegree (beta_mul_scalarQuotient p h0 h1)))
    let hres := scalarResidual_natDegree_lt k hk p hp
    let hqdeg : (quotientLinearMap (scalarResidual p)).natDegree < k-4 := by omega
    Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hqdeg)

/-- All S-valued polynomials of degree at most k-1 with zero endpoint values. -/
def AdmissiblePolynomials (k : ℕ) (S : Submodule ℝ (Fin m → ℝ)) :
    Submodule ℝ (ℕ →₀ S) :=
  Finsupp.supported S ℝ {d | d < k} ⊓
    (LinearMap.ker (coefficientEval S 0) ⊓ LinearMap.ker (coefficientEval S 1))

theorem admissible_coordinate_zero (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (u : AdmissiblePolynomials k S) (i : Fin m) :
    (coordinatePolynomial S i (u : ℕ →₀ S)).eval 0 = 0 :=
  (coordinatePolynomial_eval S (u : ℕ →₀ S) i 0).trans
    (congrArg (fun s : S => (s : Fin m → ℝ) i) u.property.2.1)

theorem admissible_coordinate_one (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (u : AdmissiblePolynomials k S) (i : Fin m) :
    (coordinatePolynomial S i (u : ℕ →₀ S)).eval 1 = 0 :=
  (coordinatePolynomial_eval S (u : ℕ →₀ S) i 1).trans
    (congrArg (fun s : S => (s : Fin m → ℝ) i) u.property.2.2)

theorem quotientCoefficients_supported (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (hk : 4 ≤ k) (u : AdmissiblePolynomials k S) :
    quotientCoefficients S (u : ℕ →₀ S) ∈ RemainderSpace k S :=
  (Finsupp.mem_supported' ℝ _).mpr (fun d hd =>
    Subtype.ext (funext (fun i =>
      (coordinatePolynomial_coeff S (quotientCoefficients S (u : ℕ →₀ S)) i d).symm.trans
        ((congrArg (fun p : Polynomial ℝ => p.coeff d)
          (coordinatePolynomial_quotient S (u : ℕ →₀ S) i)).trans
          ((Polynomial.degree_lt_iff_coeff_zero _ (k-4)).mp
            (scalarQuotient_degree_lt k hk (coordinatePolynomial S i (u : ℕ →₀ S))
              (coordinatePolynomial_degree_lt S (u : ℕ →₀ S) i k u.property.1)
              (admissible_coordinate_zero k S u i) (admissible_coordinate_one k S u i))
            d (Nat.le_of_not_gt hd))))))

theorem coordinatePolynomial_jointly_injective (S : Submodule ℝ (Fin m → ℝ))
    {u v : ℕ →₀ S} (h : ∀ i, coordinatePolynomial S i u = coordinatePolynomial S i v) : u = v :=
  Finsupp.ext (fun d => Subtype.ext (funext (fun i =>
    (coordinatePolynomial_coeff S u i d).symm.trans
      ((congrArg (fun p : Polynomial ℝ => p.coeff d) (h i)).trans
        (coordinatePolynomial_coeff S v i d)))))

/-- Endpoint derivatives and the genuine polynomial quotient give the canonical data. -/
def decompositionCandidate (k : ℕ) (S : Submodule ℝ (Fin m → ℝ)) (hk : 4 ≤ k)
    (u : AdmissiblePolynomials k S) : EdgePolynomialData k S :=
  ((coefficientDerivativeAt S 0 (u : ℕ →₀ S), -coefficientDerivativeAt S 1 (u : ℕ →₀ S)),
    ⟨quotientCoefficients S (u : ℕ →₀ S), quotientCoefficients_supported k S hk u⟩)

theorem decompositionCandidate_assemble (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (hk : 4 ≤ k) (u : AdmissiblePolynomials k S) :
    assemble k S (decompositionCandidate k S hk u) = (u : ℕ →₀ S) :=
  coordinatePolynomial_jointly_injective S (fun i =>
    (edgeTracePolynomial_formula k S (decompositionCandidate k S hk u) i).trans (by
      simpa [decompositionCandidate, endpointA, endpointB, projQuartic, remainderCoefficients,
        coefficientDerivativeAt_component, coordinatePolynomial_quotient, corePolynomial] using
        (scalar_decomposition (coordinatePolynomial S i (u : ℕ →₀ S))
          (admissible_coordinate_zero k S u i) (admissible_coordinate_one k S u i)).symm))

theorem assemble_mem_admissible (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (hk : 4 ≤ k) (g : EdgePolynomialData k S) : assemble k S g ∈ AdmissiblePolynomials k S :=
  ⟨(Finsupp.mem_supported' ℝ _).mpr (fun d hd =>
    Subtype.ext (funext (fun i =>
      (coordinatePolynomial_coeff S (assemble k S g) i d).symm.trans
        (Polynomial.coeff_eq_zero_of_natDegree_lt
          ((edgeTracePolynomial_natDegree_le k S hk g i).trans_lt
            ((show k-1 < k from by omega).trans_le (Nat.le_of_not_gt hd))))))),
    (assemble_eval k S g 0).trans (edgeTrace_zero k S g),
    (assemble_eval k S g 1).trans (edgeTrace_one k S g)⟩

def assembleAdmissible (k : ℕ) (S : Submodule ℝ (Fin m → ℝ)) (hk : 4 ≤ k) :
    EdgePolynomialData k S →ₗ[ℝ] AdmissiblePolynomials k S :=
  (assemble k S).codRestrict (AdmissiblePolynomials k S) (assemble_mem_admissible k S hk)

theorem assembleAdmissible_surjective (k : ℕ) (S : Submodule ℝ (Fin m → ℝ)) (hk : 4 ≤ k) :
    Function.Surjective (assembleAdmissible k S hk) :=
  fun u => ⟨decompositionCandidate k S hk u, Subtype.ext (decompositionCandidate_assemble k S hk u)⟩

theorem assembleAdmissible_injective (k : ℕ) (S : Submodule ℝ (Fin m → ℝ)) (hk : 4 ≤ k) :
    Function.Injective (assembleAdmissible k S hk) :=
  fun g h heq => assemble_injective k S
    (congrArg (fun p : AdmissiblePolynomials k S => (p : ℕ →₀ S)) heq)

/-- The complete Hermite decomposition of all compatible endpoint-zero polynomials. -/
def edgePolynomialEquiv (k : ℕ) (S : Submodule ℝ (Fin m → ℝ)) (hk : 4 ≤ k) :
    EdgePolynomialData k S ≃ₗ[ℝ] AdmissiblePolynomials k S :=
  LinearEquiv.ofBijective (assembleAdmissible k S hk)
    ⟨assembleAdmissible_injective k S hk, assembleAdmissible_surjective k S hk⟩

theorem existsUnique_decomposition (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (hk : 4 ≤ k) (u : AdmissiblePolynomials k S) :
    ∃! g : EdgePolynomialData k S, assemble k S g = (u : ℕ →₀ S) :=
  ⟨decompositionCandidate k S hk u, decompositionCandidate_assemble k S hk u,
    fun g hg => assemble_injective k S (hg.trans (decompositionCandidate_assemble k S hk u).symm)⟩

theorem edgePolynomialEquiv_symm_eq_candidate (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (hk : 4 ≤ k) (u : AdmissiblePolynomials k S) :
    (edgePolynomialEquiv k S hk).symm u = decompositionCandidate k S hk u :=
  (edgePolynomialEquiv k S hk).injective
    (((edgePolynomialEquiv k S hk).apply_symm_apply u).trans
      (Subtype.ext (decompositionCandidate_assemble k S hk u)).symm)

/-- Linear coefficient extraction on the full admissible polynomial space. -/
def edgePolynomialDecomposition (k : ℕ) (S : Submodule ℝ (Fin m → ℝ)) (hk : 4 ≤ k) :
    AdmissiblePolynomials k S →ₗ[ℝ] EdgePolynomialData k S :=
  (edgePolynomialEquiv k S hk).symm.toLinearMap

theorem assemble_decompose (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (hk : 4 ≤ k) (u : AdmissiblePolynomials k S) :
    assemble k S (edgePolynomialDecomposition k S hk u) = (u : ℕ →₀ S) :=
  congrArg (fun v : AdmissiblePolynomials k S => (v : ℕ →₀ S))
    ((edgePolynomialEquiv k S hk).apply_symm_apply u)

theorem decompose_endpointA (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (hk : 4 ≤ k) (u : AdmissiblePolynomials k S) :
    endpointA k S (edgePolynomialDecomposition k S hk u) =
      coefficientDerivativeAt S 0 (u : ℕ →₀ S) :=
  congrArg (endpointA k S) (edgePolynomialEquiv_symm_eq_candidate k S hk u)

theorem decompose_endpointB (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (hk : 4 ≤ k) (u : AdmissiblePolynomials k S) :
    endpointB k S (edgePolynomialDecomposition k S hk u) =
      -coefficientDerivativeAt S 1 (u : ℕ →₀ S) :=
  congrArg (endpointB k S) (edgePolynomialEquiv_symm_eq_candidate k S hk u)

theorem decompose_remainder (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (hk : 4 ≤ k) (u : AdmissiblePolynomials k S) :
    remainderCoefficients k S (edgePolynomialDecomposition k S hk u) =
      quotientCoefficients S (u : ℕ →₀ S) :=
  congrArg (remainderCoefficients k S) (edgePolynomialEquiv_symm_eq_candidate k S hk u)

theorem decompose_eval (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (hk : 4 ≤ k) (u : AdmissiblePolynomials k S) (t : ℝ) :
    edgeTrace k S t (edgePolynomialDecomposition k S hk u) =
      coefficientEval S t (u : ℕ →₀ S) :=
  (assemble_eval k S (edgePolynomialDecomposition k S hk u) t).symm.trans
    (congrArg (coefficientEval S t) (assemble_decompose k S hk u))

#print axioms edgePolynomialDecomposition
#print axioms decompose_eval
#print axioms edgePolynomialEquiv
#print axioms existsUnique_decomposition
#print axioms quotientCoefficients_supported
#print axioms decompositionCandidate_assemble
#print axioms assembleAdmissible_surjective
end LeanProject.Algebraic









