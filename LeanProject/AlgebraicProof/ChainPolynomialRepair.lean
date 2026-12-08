import LeanProject.AlgebraicProof.DominoChain
import LeanProject.AlgebraicProof.PolynomialCorrection
import LeanProject.AlgebraicProof.PolynomialMomentData

noncomputable section
namespace LeanProject.Algebraic
open LeanProject.Quartic

variable {n m k N : ℕ} {P : Patch n m} {S : Submodule ℝ (Fin m → ℝ)}

/-- Apply the prefix-sum domino repair to the actual moments of a preliminary lift. -/
def chainPolynomialRepair (C : DominoChain P N)
    (Lraw : AdmissiblePolynomials k S →ₗ[ℝ] Field n) :
    AdmissiblePolynomials k S →ₗ[ℝ] Field n :=
  (chainRepair C).comp ((momentsLinearMap P).comp Lraw)

theorem chainPolynomialRepair_spec (C : DominoChain P N)
    (Lraw : AdmissiblePolynomials k S →ₗ[ℝ] Field n)
    (hL : IsPolynomialPreliminaryLift P S k Lraw) :
    IsPolynomialMomentRepair P S k Lraw (chainPolynomialRepair C Lraw) :=
  fun u =>
    ⟨chainRepair_admissible C _, chainRepair_supported C _, chainRepair_edges C _,
      chainRepair_moments C _
        (supported_field_moments (Lraw u) (hL u).2.1)
        (hL.total_moments_zero u)⟩

#print axioms chainPolynomialRepair_spec
end LeanProject.Algebraic
