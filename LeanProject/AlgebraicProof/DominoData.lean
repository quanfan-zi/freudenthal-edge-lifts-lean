import LeanProject.AlgebraicProof.Fields

noncomputable section
namespace LeanProject.Algebraic
open LeanProject.Quartic

/-- A normalized, genuine polynomial moment transfer between two cells. -/
structure DominoCertificate {n m : ℕ} (P : Patch n m) (K L : Fin n) where
  field : Field n
  admissible : IsAdmissiblePolynomialField P 5 field
  edges : HasZeroAllEdgeTraces P field
  outside : ∀ J, J ≠ K → J ≠ L → field J = 0
  moment : moments P field = Pi.single K 1 - Pi.single L 1

/-- A chain covering exactly the preliminary patch, with one domino per adjacency. -/
structure DominoChain {n m : ℕ} (P : Patch n m) (N : ℕ) where
  order : Fin (N+1) ↪ Fin n
  covers : ∀ K, K ∈ P.preliminaryCells ↔ K ∈ Set.range order
  transfer : ∀ i : Fin N, DominoCertificate P (order i.castSucc) (order i.succ)

end LeanProject.Algebraic
