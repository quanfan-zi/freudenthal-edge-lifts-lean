import LeanProject.AlgebraicProof.EdgeData
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

noncomputable section
open scoped BigOperators
namespace LeanProject.Algebraic
open Polynomial

variable {m : ℕ}

local instance (S : Submodule ℝ (Fin m → ℝ)) : Module (Polynomial ℝ) (ℕ →₀ S) :=
  PolynomialModule.polynomialModule

local instance (S : Submodule ℝ (Fin m → ℝ)) :
    IsScalarTower ℝ (Polynomial ℝ) (ℕ →₀ S) :=
  PolynomialModule.isScalarTower' (R := ℝ) (S := ℝ) S

/-- A genuine real polynomial obtained by selecting one component of S-valued coefficients. -/
def coordinatePolynomial (S : Submodule ℝ (Fin m → ℝ)) (i : Fin m) :
    (ℕ →₀ S) →ₗ[ℝ] Polynomial ℝ :=
  (PolynomialModule.equivPolynomial (R := ℝ) :
    PolynomialModule ℝ ℝ ≃ₗ[ℝ] Polynomial ℝ).toLinearMap.comp
      (PolynomialModule.map ℝ ((LinearMap.proj i).comp S.subtype))

def multiplyPolynomial (S : Submodule ℝ (Fin m → ℝ)) (p : Polynomial ℝ) :
    (ℕ →₀ S) →ₗ[ℝ] (ℕ →₀ S) where
  toFun u := p • u
  map_add' u v := smul_add p u v
  map_smul' r u := smul_comm p r u

/-- Multiply a constant S-valued polynomial by a real polynomial. -/
def scalarPolynomial (S : Submodule ℝ (Fin m → ℝ)) (p : Polynomial ℝ) :
    S →ₗ[ℝ] (ℕ →₀ S) :=
  (multiplyPolynomial S p).comp (Finsupp.lsingle 0)
def coreAPolynomial : Polynomial ℝ := (1-X)^2*X

def coreBPolynomial : Polynomial ℝ := (1-X)*X^2

def betaPolynomial : Polynomial ℝ := X^2*(X-1)^2

/-- Assemble the formal S-valued polynomial, independently of any field or mesh. -/
def assemble (k : ℕ) (S : Submodule ℝ (Fin m → ℝ)) :
    EdgePolynomialData k S →ₗ[ℝ] (ℕ →₀ S) :=
  (scalarPolynomial S coreAPolynomial).comp (endpointA k S) +
  (scalarPolynomial S coreBPolynomial).comp (endpointB k S) +
  (multiplyPolynomial S betaPolynomial).comp (remainderCoefficients k S)

def edgeTracePolynomial (k : ℕ) (S : Submodule ℝ (Fin m → ℝ)) (i : Fin m) :
    EdgePolynomialData k S →ₗ[ℝ] Polynomial ℝ :=
  (coordinatePolynomial S i).comp (assemble k S)

theorem coordinatePolynomial_coeff (S : Submodule ℝ (Fin m → ℝ))
    (u : ℕ →₀ S) (i : Fin m) (d : ℕ) :
    (coordinatePolynomial S i u).coeff d = (u d : Fin m → ℝ) i := by
  rfl

theorem coordinatePolynomial_single (S : Submodule ℝ (Fin m → ℝ)) (i : Fin m)
    (d : ℕ) (s : S) :
    coordinatePolynomial S i (Finsupp.single d s) = monomial d ((s : Fin m → ℝ) i) :=
  Polynomial.ext (fun n => by
    simp [coordinatePolynomial_coeff, Polynomial.coeff_monomial, Finsupp.single_apply, ite_apply]
    split_ifs <;> rfl)

theorem coordinatePolynomial_eval (S : Submodule ℝ (Fin m → ℝ))
    (u : ℕ →₀ S) (i : Fin m) (t : ℝ) :
    (coordinatePolynomial S i u).eval t = (coefficientEval S t u : Fin m → ℝ) i := by
  induction u using Finsupp.induction_linear with
  | zero => simp [coefficientEval]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq, Submodule.coe_add, Pi.add_apply]
  | single d s =>
    simpa only [coordinatePolynomial_single, coefficientEval, PolynomialModule.single,
      Polynomial.eval_monomial, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm] using
      congrArg (fun x : S => (x : Fin m → ℝ) i) (PolynomialModule.eval_single t d s).symm

theorem coordinatePolynomial_multiply (S : Submodule ℝ (Fin m → ℝ))
    (i : Fin m) (p : Polynomial ℝ) (u : ℕ →₀ S) :
    coordinatePolynomial S i (multiplyPolynomial S p u) = p * coordinatePolynomial S i u := by
  simp [coordinatePolynomial, multiplyPolynomial, PolynomialModule.map_smul,
    LinearMap.smul_apply, LinearMap.id_apply, map_smul,
    ← PolynomialModule.equivPolynomialSelf_apply_eq]
  erw [PolynomialModule.map_smul ℝ ((LinearMap.proj i).comp S.subtype) p u]
  erw [map_smul]
  simp [smul_eq_mul]
  exact Or.inl rfl


theorem coordinatePolynomial_degree_lt (S : Submodule ℝ (Fin m → ℝ))
    (u : ℕ →₀ S) (i : Fin m) (n : ℕ)
    (hu : u ∈ Finsupp.supported S ℝ {d | d < n}) :
    (coordinatePolynomial S i u).degree < n :=
  (Polynomial.degree_lt_iff_coeff_zero _ n).mpr (fun d hd =>
    (coordinatePolynomial_coeff S u i d).trans
      (congrArg (fun s : S => (s : Fin m → ℝ) i)
        ((Finsupp.mem_supported' ℝ u).mp hu d (not_lt.mpr hd))))

theorem remainderPolynomial_degree_lt (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (g : EdgePolynomialData k S) (i : Fin m) :
    (coordinatePolynomial S i (remainderCoefficients k S g)).degree < ((k - 4 : ℕ) : WithBot ℕ) :=
  coordinatePolynomial_degree_lt S (g.2 : ℕ →₀ S) i (k-4) g.2.property

theorem coreAPolynomial_natDegree : coreAPolynomial.natDegree ≤ 3 :=
  show (((1-X)^2*X : Polynomial ℝ).natDegree ≤ 3) from by compute_degree

theorem coreBPolynomial_natDegree : coreBPolynomial.natDegree ≤ 3 :=
  show (((1-X)*X^2 : Polynomial ℝ).natDegree ≤ 3) from by compute_degree

theorem betaPolynomial_monic : betaPolynomial.Monic :=
  (Polynomial.monic_X.pow 2).mul ((Polynomial.monic_X_sub_C (1 : ℝ)).pow 2)

theorem betaPolynomial_natDegree : betaPolynomial.natDegree = 4 :=
  show ((X^2*(X-1)^2 : Polynomial ℝ).natDegree = 4) from by compute_degree!

theorem core_endpoint_values (a b : ℝ) :
    (coreAPolynomial*C a+coreBPolynomial*C b).eval 0 = 0 ∧
    (coreAPolynomial*C a+coreBPolynomial*C b).eval 1 = 0 := by
  norm_num [coreAPolynomial, coreBPolynomial]

theorem core_endpoint_derivatives (a b : ℝ) :
    (coreAPolynomial*C a+coreBPolynomial*C b).derivative.eval 0 = a ∧
    (coreAPolynomial*C a+coreBPolynomial*C b).derivative.eval 1 = -b := by
  norm_num [coreAPolynomial, coreBPolynomial, Polynomial.derivative_mul,
    Polynomial.derivative_pow]

theorem coordinatePolynomial_scalarPolynomial (S : Submodule ℝ (Fin m → ℝ))
    (i : Fin m) (p : Polynomial ℝ) (s : S) :
    coordinatePolynomial S i (scalarPolynomial S p s) = p * C ((s : Fin m → ℝ) i) :=
  (coordinatePolynomial_multiply S i p (Finsupp.single 0 s)).trans
    (congrArg (p * ·) (by simpa using coordinatePolynomial_single S i 0 s))

theorem edgeTracePolynomial_formula (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (g : EdgePolynomialData k S) (i : Fin m) :
    edgeTracePolynomial k S i g =
      coreAPolynomial * C ((endpointA k S g : Fin m → ℝ) i) +
      coreBPolynomial * C ((endpointB k S g : Fin m → ℝ) i) +
      betaPolynomial * coordinatePolynomial S i (remainderCoefficients k S g) := by
  simp [edgeTracePolynomial, assemble, coordinatePolynomial_scalarPolynomial,
    coordinatePolynomial_multiply]

theorem assemble_eval (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (g : EdgePolynomialData k S) (t : ℝ) :
    coefficientEval S t (assemble k S g) = edgeTrace k S t g := by
  simp [assemble, coefficientEval, edgeTrace, scalarPolynomial, multiplyPolynomial,
    PolynomialModule.eval_smul, coreAPolynomial, coreBPolynomial, betaPolynomial, beta]
  erw [PolynomialModule.eval_smul, PolynomialModule.eval_smul,
    PolynomialModule.eval_smul]
  erw [PolynomialModule.eval_single, PolynomialModule.eval_single]
  simp [remainderEval, coefficientEval]
  exact congrArg (fun r : ℝ => r • (PolynomialModule.eval t (remainderCoefficients k S g))) (by ring)

theorem square_dvd_of_double_root (p : Polynomial ℝ) (a : ℝ)
    (h0 : p.eval a = 0) (h1 : p.derivative.eval a = 0) :
    (X-C a)^2 ∣ p :=
  if hp : p = 0 then hp ▸ dvd_zero _ else
    (Polynomial.le_rootMultiplicity_iff hp).mp
      (Nat.succ_le_of_lt ((Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).mpr ⟨h0,h1⟩))

theorem beta_dvd_of_double_roots (p : Polynomial ℝ)
    (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 0)
    (hd0 : p.derivative.eval 0 = 0) (hd1 : p.derivative.eval 1 = 0) :
    betaPolynomial ∣ p := by
  simpa only [Polynomial.C_0, Polynomial.C_1, sub_zero, betaPolynomial] using
    ((Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (zero_ne_one : (0:ℝ) ≠ 1)))).pow
        (m := 2) (n := 2)).mul_dvd
      (square_dvd_of_double_root p 0 h0 hd0) (square_dvd_of_double_root p 1 h1 hd1)

def corePolynomial (a b : ℝ) : Polynomial ℝ :=
  coreAPolynomial*C a + coreBPolynomial*C b

def scalarResidual (p : Polynomial ℝ) : Polynomial ℝ :=
  p - corePolynomial (p.derivative.eval 0) (-p.derivative.eval 1)

theorem scalarResidual_beta_dvd (p : Polynomial ℝ)
    (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 0) : betaPolynomial ∣ scalarResidual p :=
  beta_dvd_of_double_roots (scalarResidual p)
    (by simp only [scalarResidual, corePolynomial, Polynomial.eval_sub,
      (core_endpoint_values _ _).1, h0, sub_self])
    (by simp only [scalarResidual, corePolynomial, Polynomial.eval_sub,
      (core_endpoint_values _ _).2, h1, sub_self])
    (by simp only [scalarResidual, map_sub, corePolynomial, Polynomial.eval_sub,
      (core_endpoint_derivatives _ _).1, sub_self])
    (by simp only [scalarResidual, map_sub, corePolynomial, Polynomial.eval_sub,
      (core_endpoint_derivatives _ _).2, neg_neg, sub_self])

theorem beta_mul_quotient (p : Polynomial ℝ) :
    betaPolynomial * (p /ₘ betaPolynomial) = p - p %ₘ betaPolynomial :=
  eq_sub_of_add_eq ((add_comm _ _).trans (Polynomial.modByMonic_add_div p betaPolynomial))

theorem betaDivide_add (p q : Polynomial ℝ) :
    (p+q) /ₘ betaPolynomial = p /ₘ betaPolynomial + q /ₘ betaPolynomial := by
  apply mul_left_cancel₀ betaPolynomial_monic.ne_zero
  rw [mul_add, beta_mul_quotient, beta_mul_quotient, beta_mul_quotient,
    Polynomial.add_modByMonic]
  ring

theorem betaDivide_smul (r : ℝ) (p : Polynomial ℝ) :
    (r • p) /ₘ betaPolynomial = r • (p /ₘ betaPolynomial) := by
  apply mul_left_cancel₀ betaPolynomial_monic.ne_zero
  rw [mul_smul_comm, beta_mul_quotient, beta_mul_quotient,
    Polynomial.smul_modByMonic, smul_sub]

def quotientLinearMap : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ where
  toFun p := p /ₘ betaPolynomial
  map_add' := betaDivide_add
  map_smul' := betaDivide_smul

theorem beta_mul_scalarQuotient (p : Polynomial ℝ)
    (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 0) :
    betaPolynomial * quotientLinearMap (scalarResidual p) = scalarResidual p :=
  (beta_mul_quotient (scalarResidual p)).trans
    ((congrArg (scalarResidual p - ·)
      ((Polynomial.modByMonic_eq_zero_iff_dvd betaPolynomial_monic).mpr
        (scalarResidual_beta_dvd p h0 h1))).trans (sub_zero _))

theorem scalar_decomposition (p : Polynomial ℝ)
    (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 0) :
    p = corePolynomial (p.derivative.eval 0) (-p.derivative.eval 1) +
      betaPolynomial * quotientLinearMap (scalarResidual p) :=
  (sub_eq_iff_eq_add.mp (beta_mul_scalarQuotient p h0 h1).symm).trans (add_comm _ _)

def extendPolynomialOperator (S : Submodule ℝ (Fin m → ℝ))
    (T : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ) : (ℕ →₀ S) →ₗ[ℝ] (ℕ →₀ S) :=
  Finsupp.lsum ℝ (fun d => scalarPolynomial S (T (X^d)))

theorem edgeTracePolynomial_eval (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (g : EdgePolynomialData k S) (i : Fin m) (t : ℝ) :
    (edgeTracePolynomial k S i g).eval t = edgeTraceComponent k S i t g :=
  (coordinatePolynomial_eval S (assemble k S g) i t).trans
    (congrArg (fun s : S => (s : Fin m → ℝ) i) (assemble_eval k S g t))

theorem edgeTrace_zero (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (g : EdgePolynomialData k S) : edgeTrace k S 0 g = 0 := by
  simp [edgeTrace, beta]

theorem edgeTrace_one (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (g : EdgePolynomialData k S) : edgeTrace k S 1 g = 0 := by
  simp [edgeTrace, beta]

theorem natDegree_lt_of_degree_lt_of_pos (p : Polynomial ℝ) (n : ℕ)
    (hn : 0 < n) (hp : p.degree < n) : p.natDegree < n :=
  if h : p = 0 then (congrArg Polynomial.natDegree h).symm ▸ hn
  else (Polynomial.natDegree_lt_iff_degree_lt h).mpr hp

theorem remainderPolynomial_natDegree_le (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (hk : 5 ≤ k) (g : EdgePolynomialData k S) (i : Fin m) :
    (coordinatePolynomial S i (remainderCoefficients k S g)).natDegree ≤ k - 5 := by
  simpa only [Nat.sub_sub] using Nat.le_pred_of_lt
    (natDegree_lt_of_degree_lt_of_pos _ (k-4) (by omega)
      (remainderPolynomial_degree_lt k S g i))

theorem beta_remainder_natDegree_le (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (g : EdgePolynomialData k S) (i : Fin m) :
    (betaPolynomial * coordinatePolynomial S i (remainderCoefficients k S g)).natDegree ≤ k-1 :=
  if hk : 5 ≤ k then
    Polynomial.natDegree_mul_le.trans
      ((Nat.add_le_add betaPolynomial_natDegree.le
        (remainderPolynomial_natDegree_le k S hk g i)).trans (by omega))
  else
    let hr : remainderCoefficients k S g = 0 :=
      Finsupp.ext (fun d => remainderCoeff_eq_zero_of_le k S g d (by omega))
    (congrArg (fun r : ℕ →₀ S => (betaPolynomial * coordinatePolynomial S i r).natDegree) hr).trans_le
      (by simp)

theorem edgeTracePolynomial_natDegree_le (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (hk : 4 ≤ k) (g : EdgePolynomialData k S) (i : Fin m) :
    (edgeTracePolynomial k S i g).natDegree ≤ k-1 :=
  (congrArg Polynomial.natDegree (edgeTracePolynomial_formula k S g i)).trans_le
    ((Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_mul_C_le _ _).trans (coreAPolynomial_natDegree.trans (by omega)))
        ((Polynomial.natDegree_mul_C_le _ _).trans (coreBPolynomial_natDegree.trans (by omega)))))
      (beta_remainder_natDegree_le k S g i)))

theorem edgeTracePolynomial_degree_le (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (hk : 4 ≤ k) (g : EdgePolynomialData k S) (i : Fin m) :
    (edgeTracePolynomial k S i g).degree ≤ ((k-1 : ℕ) : WithBot ℕ) :=
  Polynomial.degree_le_of_natDegree_le (edgeTracePolynomial_natDegree_le k S hk g i)

#print axioms edgeTracePolynomial_degree_le
#print axioms scalar_decomposition
#print axioms edgeTracePolynomial_eval
end LeanProject.Algebraic




















