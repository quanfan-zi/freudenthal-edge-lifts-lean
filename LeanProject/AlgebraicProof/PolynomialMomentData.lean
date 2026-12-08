import LeanProject.AlgebraicProof.PolynomialOperators

noncomputable section
open scoped BigOperators
namespace LeanProject.Algebraic
open LeanProject.Quartic

variable {n m k : ℕ} {P : Patch n m} {S : Submodule ℝ (Fin m → ℝ)}
variable {Lraw : AdmissiblePolynomials k S →ₗ[ℝ] Field n}

theorem supported_field_moments (v : Field n)
    (hv : SupportedOnPreliminaryPatch P v) (K : Fin n) (hK : K ∉ P.preliminaryCells) :
    moments P v K = 0 := moment_zero_of_zero_cell P v K (hv K hK)

theorem IsPolynomialPreliminaryLift.total_moments_zero
    (hL : IsPolynomialPreliminaryLift P S k Lraw) (u : AdmissiblePolynomials k S) :
    (∑ K, moments P (Lraw u) K) = 0 :=
  (totalMoments_apply P (Lraw u)).symm.trans
    ((totalMoments_eq_preliminary P (Lraw u) (hL u).2.1).trans (hL u).2.2.2.2)

#print axioms IsPolynomialPreliminaryLift.total_moments_zero
end LeanProject.Algebraic
