import LeanProject.AlgebraicProof.PreliminaryLift

noncomputable section
open scoped BigOperators
namespace LeanProject.Algebraic
open LeanProject.Quartic

variable {n m : ℕ}

theorem moment_zero_of_zero_cell (P : Patch n m) (v : Field n) (K : Fin n)
    (hv : v K = 0) : moments P v K = 0 := by
  simp [moments, divergenceValue, divergence, hv]

theorem totalMoments_eq_preliminary (P : Patch n m) (v : Field n)
    (hv : SupportedOnPreliminaryPatch P v) :
    totalMoments P v = ∑ K ∈ P.preliminaryCells, moments P v K :=
  (totalMoments_apply P v).trans
    (Finset.sum_subset (Finset.subset_univ P.preliminaryCells)
      (fun K _ hK => moment_zero_of_zero_cell P v K (hv K hK))).symm

theorem IsPreliminaryLift.preliminary_moments_zero (P : Patch n m)
    (S : Submodule ℝ (Fin m → ℝ)) (k : ℕ)
    (Lk : EdgePolynomialData k S →ₗ[ℝ] Field n) (h : IsPreliminaryLift P S k Lk)
    (g : EdgePolynomialData k S) :
    (∑ K ∈ P.preliminaryCells, moments P (Lk g) K) = 0 :=
  (totalMoments_eq_preliminary P (Lk g) (h g).2.1).symm.trans (h g).2.2.2.2

#print axioms IsPreliminaryLift.preliminary_moments_zero
end LeanProject.Algebraic
