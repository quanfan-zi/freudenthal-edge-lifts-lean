import LeanProject.AlgebraicProof.DominoData
import LeanProject.AlgebraicProof.ReferenceCases

noncomputable section
namespace LeanProject.Algebraic
open LeanProject.Quartic

def singleRidgeDominoChain : DominoChain Boundary.singleRidgePatch 0 where
  order := Function.Embedding.refl _
  covers K := by simp [Boundary.singleRidgePatch, Subsingleton.elim K (0 : Fin 1)]
  transfer i := Fin.elim0 i

#print axioms singleRidgeDominoChain
end LeanProject.Algebraic
