import LeanProject.AlgebraicProof.Fields

noncomputable section
open LeanProject.Quartic

namespace LeanProject.Algebraic

structure ReferenceWeightData {n m : ℕ} (P : Patch n m)
    (S : Submodule ℝ (Fin m → ℝ)) (L : EdgeData S →ₗ[ℝ] Field n) where
  b : Fin n → Poly
  degree : ∀ K, (b K).totalDegree ≤ 1
  agrees : ∀ K J x, x ∈ cell P K → x ∈ cell P J →
    MvPolynomial.eval x (b K) = MvPolynomial.eval x (b J)
  target : ∀ i t, t ∈ Set.Icc (0 : ℝ) 1 →
    MvPolynomial.eval (segmentPoint P.A P.B t) (b (P.targetCells i)) = t
  edges : ∀ g, VanishesVectorOnEdges P (L g)
  support : ∀ r : ℕ, 0 < r → ∀ a : S,
    SupportedOnTargetStar P (mulField (fun K => b K ^ r) (L (a, 0)))
  hpre : ∀ i, P.targetCells i ∈ P.preliminaryCells
  target_vertices : ∀ a, ∃ i j : Fin 4, i ≠ j ∧
    P.vertices (P.targetCells a) i = P.A ∧ P.vertices (P.targetCells a) j = P.B

end LeanProject.Algebraic
