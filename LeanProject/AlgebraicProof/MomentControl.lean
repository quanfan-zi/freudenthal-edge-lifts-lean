import LeanProject.AlgebraicProof.Fields

noncomputable section
open scoped BigOperators
namespace LeanProject.Algebraic
open LeanProject.Quartic

variable {n m : ℕ}

def totalMoments (P : Patch n m) : Field n →ₗ[ℝ] ℝ :=
  ∑ K : Fin n, (LinearMap.proj K).comp (momentsLinearMap P)

theorem totalMoments_apply (P : Patch n m) (v : Field n) :
    totalMoments P v = ∑ K : Fin n, moments P v K := by simp [totalMoments, momentsLinearMap]

def WeightedMomentsZero (P : Patch n m) {S : Submodule ℝ (Fin m → ℝ)}
    (L : EdgeData S →ₗ[ℝ] Field n) (b : Fin n → Poly) : Prop :=
  ∀ r : ℕ, ∀ g, totalMoments P (mulField (fun K => b K ^ r) (L g)) = 0

theorem mulField_one (v : Field n) : mulField (fun _ => (1 : Poly)) v = v :=
  funext fun _ => funext fun _ => one_mul _

theorem WeightedMomentsZero.unweighted (P : Patch n m)
    {S : Submodule ℝ (Fin m → ℝ)} {L : EdgeData S →ₗ[ℝ] Field n} {b : Fin n → Poly}
    (h : WeightedMomentsZero P L b) (g : EdgeData S) : totalMoments P (L g) = 0 := by
  simpa only [pow_zero, mulField_one] using h 0 g

end LeanProject.Algebraic
