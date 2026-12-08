import LeanProject.QuarticLiftRepair
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations

noncomputable section
open scoped BigOperators
namespace LeanProject.Algebraic
open Quartic

variable {m : ℕ}

/-- Coefficients of the higher edge mode; this space is zero for k = 4. -/
def RemainderSpace (k : ℕ) (S : Submodule ℝ (Fin m → ℝ)) :
    Submodule ℝ (ℕ →₀ S) :=
  Finsupp.supported S ℝ {d | d < k - 4}

/-- The two cubic endpoint coefficients and the coefficients of the beta remainder. -/
abbrev EdgePolynomialData (k : ℕ) (S : Submodule ℝ (Fin m → ℝ)) :=
  EdgeData S × RemainderSpace k S

def projQuartic (k : ℕ) (S : Submodule ℝ (Fin m → ℝ)) :
    EdgePolynomialData k S →ₗ[ℝ] EdgeData S := LinearMap.fst ℝ _ _

def endpointA (k : ℕ) (S : Submodule ℝ (Fin m → ℝ)) :
    EdgePolynomialData k S →ₗ[ℝ] S :=
  (LinearMap.fst ℝ S S).comp (projQuartic k S)

def endpointB (k : ℕ) (S : Submodule ℝ (Fin m → ℝ)) :
    EdgePolynomialData k S →ₗ[ℝ] S :=
  (LinearMap.snd ℝ S S).comp (projQuartic k S)

def remainderCoefficients (k : ℕ) (S : Submodule ℝ (Fin m → ℝ)) :
    EdgePolynomialData k S →ₗ[ℝ] (ℕ →₀ S) :=
  (RemainderSpace k S).subtype.comp (LinearMap.snd ℝ _ _)

def remainderCoeff (k : ℕ) (S : Submodule ℝ (Fin m → ℝ)) (d : ℕ) :
    EdgePolynomialData k S →ₗ[ℝ] S :=
  (Finsupp.lapply d).comp (remainderCoefficients k S)

def coefficientEval (S : Submodule ℝ (Fin m → ℝ)) (t : ℝ) :
    (ℕ →₀ S) →ₗ[ℝ] S := PolynomialModule.eval t

def remainderEval (k : ℕ) (S : Submodule ℝ (Fin m → ℝ)) (t : ℝ) :
    EdgePolynomialData k S →ₗ[ℝ] S :=
  (coefficientEval S t).comp (remainderCoefficients k S)

def beta (t : ℝ) : ℝ := t ^ 2 * (1 - t) ^ 2

/-- Actual S-valued evaluation of the compatible edge polynomial. -/
def edgeTrace (k : ℕ) (S : Submodule ℝ (Fin m → ℝ)) (t : ℝ) :
    EdgePolynomialData k S →ₗ[ℝ] S :=
  ((1 - t) ^ 2 * t) • endpointA k S +
    ((1 - t) * t ^ 2) • endpointB k S + beta t • remainderEval k S t

def edgeTraceComponent (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (i : Fin m) (t : ℝ) : EdgePolynomialData k S →ₗ[ℝ] ℝ :=
  ((LinearMap.proj i).comp S.subtype).comp (edgeTrace k S t)

theorem remainderCoeff_eq_zero_of_le (k : ℕ) (S : Submodule ℝ (Fin m → ℝ))
    (g : EdgePolynomialData k S) (d : ℕ) (hd : k - 4 ≤ d) :
    remainderCoeff k S d g = 0 :=
  (Finsupp.mem_supported' ℝ (g.2 : ℕ →₀ S)).mp g.2.property d (not_lt.mpr hd)

theorem remainder_four_zero (S : Submodule ℝ (Fin m → ℝ)) (g : EdgePolynomialData 4 S) :
    (g.2 : ℕ →₀ S) = 0 :=
  Finsupp.ext (fun d => remainderCoeff_eq_zero_of_le 4 S g d (Nat.zero_le d))

#print axioms remainder_four_zero
end LeanProject.Algebraic
