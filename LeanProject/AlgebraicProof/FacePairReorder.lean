import LeanProject.AlgebraicProof.WeightedMomentsPairData

noncomputable section
open LeanProject.Quartic

namespace LeanProject.Algebraic

theorem range_reordered (v : Fin 4 → Point) (o : Fin 4 → Fin 4)
    (ho : Function.Surjective o) : Set.range (fun j => v (o j)) = Set.range v :=
  Set.ext fun x => ⟨fun ⟨j,hj⟩ => ⟨o j,hj⟩,
    fun ⟨i,hi⟩ => let ⟨j,hj⟩ := ho i
      ⟨j,(congrArg v hj).trans hi⟩⟩

theorem reordered_cell {n m : ℕ} (P : Patch n m) (K : Fin n)
    (o : Fin 4 → Fin 4) (ho : Function.Surjective o) :
    cell P K = convexHull ℝ (Set.range (fun j => P.vertices K (o j))) :=
  congrArg (convexHull ℝ) (range_reordered (P.vertices K) o ho).symm

end LeanProject.Algebraic
