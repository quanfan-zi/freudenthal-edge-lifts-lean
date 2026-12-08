import LeanProject.AlgebraicProof.MomentControl

noncomputable section
namespace LeanProject.Algebraic
open LeanProject.Quartic

variable {n m : ℕ}

def weightedMomentKernel (P : Patch n m) (b : Fin n → Poly) : Submodule ℝ (Field n) where
  carrier := {v | ∀ r : ℕ, totalMoments P (mulField (fun K => b K ^ r) v) = 0}
  zero_mem' r := ((totalMoments P).comp (mulFieldMap (fun K => b K ^ r))).map_zero
  add_mem' hv hw r :=
    (((totalMoments P).comp (mulFieldMap (fun K => b K ^ r))).map_add _ _).trans
      ((congrArg₂ (· + ·) (hv r) (hw r)).trans (add_zero 0))
  smul_mem' c _ hv r :=
    (((totalMoments P).comp (mulFieldMap (fun K => b K ^ r))).map_smul c _).trans
      ((congrArg (c • ·) (hv r)).trans (smul_zero c))

theorem weightedMomentKernel_iff (P : Patch n m) (b : Fin n → Poly) (v : Field n) :
    v ∈ weightedMomentKernel P b ↔
      ∀ r : ℕ, totalMoments P (mulField (fun K => b K ^ r) v) = 0 := Iff.rfl

theorem weightedMomentsZero_of_mem (P : Patch n m)
    (S : Submodule ℝ (Fin m → ℝ)) (L : EdgeData S →ₗ[ℝ] Field n) (b : Fin n → Poly)
    (h : ∀ g, L g ∈ weightedMomentKernel P b) : WeightedMomentsZero P L b :=
  fun r g => h g r

#print axioms weightedMomentKernel
end LeanProject.Algebraic
