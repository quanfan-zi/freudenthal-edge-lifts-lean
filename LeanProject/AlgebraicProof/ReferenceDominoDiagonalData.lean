import LeanProject.AlgebraicProof.DominoFieldCore
import LeanProject.AlgebraicProof.ReferenceDiagonalWeight

noncomputable section
open MvPolynomial
namespace LeanProject.Algebraic
open LeanProject.Quartic LeanProject.Quartic.Boundary

theorem diagonal_domino_cross (x : Point)
    (hx : x ∈ cell boundaryDiagonalPatch 0) (hy : x ∈ cell boundaryDiagonalPatch 1)
    (a : Fin 5) :
    MvPolynomial.eval x (diagonalLambda 0 a) = MvPolynomial.eval x (diagonalLambda 1 a) := by
  fin_cases a
  all_goals simp [diagonalLambda, diagonal_intersection_yz x hx hy]

theorem diagonal_domino_agrees : CoordinatesAgree boundaryDiagonalPatch diagonalLambda :=
  fun K L a x hx hy =>
    congrFun (agrees_two_of_cross boundaryDiagonalPatch (fun I _ => diagonalLambda I a)
      (fun y h0 h1 => funext fun _ => diagonal_domino_cross y h0 h1 a) K L x hx hy) 0

theorem diagonal_domino_boundary (K : Fin 2) (x : Point)
    (hx : x ∈ cell boundaryDiagonalPatch K) (hf : x ∈ frontier (region boundaryDiagonalPatch)) :
    MvPolynomial.eval x (diagonalLambda K 0)*MvPolynomial.eval x (diagonalLambda K 1)*
      MvPolynomial.eval x (diagonalLambda K 4) = 0 := by
  fin_cases K
  · exact (diagonal0_frontier_factor x hx hf).elim
      (fun h => by simp [diagonalLambda, h])
      (fun h => h.elim (fun h => by simp [diagonalLambda, h])
        (fun h => by simp [diagonalLambda, h]))
  · exact (diagonal1_frontier_factor x hx hf).elim
      (fun h => by simp [diagonalLambda, h])
      (fun h => h.elim (fun h => by simp [diagonalLambda, h])
        (fun h => by simp [diagonalLambda, h]))

def diagonalDominoNodalData : DominoNodalData boundaryDiagonalPatch diagonalLambda 0 1 4 where
  degree := diagonalLambda_degree
  agrees := diagonal_domino_agrees
  ids := diagonalVertexIds
  edge_value := diagonalLambda_nodal_edge
  ab := by decide
  ac := by decide
  bc := by decide
  boundary := diagonal_domino_boundary

#print axioms diagonalDominoNodalData

end LeanProject.Algebraic
