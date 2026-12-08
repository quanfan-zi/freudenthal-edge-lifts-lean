import LeanProject.AlgebraicProof.ReferenceWeightData
import LeanProject.AlgebraicProof.NodalReferenceCoordinates
import LeanProject.QuarticProof.BoundaryDiagonalProof

noncomputable section
open scoped BigOperators
open LeanProject.Quartic
open LeanProject.Quartic.Boundary

namespace LeanProject.Algebraic

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def diagonalPolynomialData : Fin 2 → Fin 5 → Fin 4 → ℝ :=
  ![![![1,0,0,-1], ![0,-1,1,0], ![0,0,-1,1], ![0,0,0,0], ![0,1,0,0]],
    ![![1,0,-1,0], ![0,-1,0,1], ![0,0,0,0], ![0,0,1,-1], ![0,1,0,0]]]

theorem diagonalLambda_eq_affinePolynomial : ∀ K a,
    diagonalLambda K a = affinePolynomial (diagonalPolynomialData K a) := by
  intro K a
  fin_cases K <;> fin_cases a
  all_goals norm_num [diagonalLambda, affinePolynomial, diagonalPolynomialData,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

theorem diagonalLambda_on_segment (K : Fin 2) (a : Fin 5) (x y : Point) (t : ℝ) :
    MvPolynomial.eval (segmentPoint x y t) (diagonalLambda K a) =
      (1-t) * MvPolynomial.eval x (diagonalLambda K a) +
        t * MvPolynomial.eval y (diagonalLambda K a) := by
  simpa only [diagonalLambda_eq_affinePolynomial] using
    affinePolynomial_on_segment (diagonalPolynomialData K a) x y t

theorem diagonalLambda_nodal_edge (K : Fin 2) (i j : Fin 4) (a : Fin 5) (t : ℝ) :
    MvPolynomial.eval (segmentPoint (boundaryDiagonalPatch.vertices K i)
      (boundaryDiagonalPatch.vertices K j) t) (diagonalLambda K a) =
      nodalEdgeValue (diagonalVertexIds K i) (diagonalVertexIds K j) a t := by
  simp only [diagonalLambda_on_segment, diagonalLambda_vertex, nodalEdgeValue]

theorem diagonalAField_vector_edges : VanishesVectorOnEdges boundaryDiagonalPatch diagonalAField :=
  fun K i j _ t _ => faceField_vector_zero_on_edge boundaryDiagonalPatch diagonalLambda
    diagonalVertexIds diagonalLambda_nodal_edge 0 1 4 (dirX+dirY+dirZ)
    (by decide) (by decide) (by decide) K i j t

theorem diagonalBField_vector_edges : VanishesVectorOnEdges boundaryDiagonalPatch diagonalBField :=
  fun K i j _ t _ => faceField_vector_zero_on_edge boundaryDiagonalPatch diagonalLambda
    diagonalVertexIds diagonalLambda_nodal_edge 1 0 4 dirX
    (by decide) (by decide) (by decide) K i j t

theorem diagonalLift_vector_edges (g : EdgeData diagonalCompatibility) :
    VanishesVectorOnEdges boundaryDiagonalPatch (boundaryDiagonalLift g) :=
  (vectorEdgeZeroSubmodule boundaryDiagonalPatch).add_mem
    ((vectorEdgeZeroSubmodule boundaryDiagonalPatch).smul_mem (diagonalCoeffA g)
      diagonalAField_vector_edges)
    ((vectorEdgeZeroSubmodule boundaryDiagonalPatch).smul_mem (diagonalCoeffB g)
      diagonalBField_vector_edges)

theorem diagonal_weight_target : ∀ i t,
    MvPolynomial.eval (segmentPoint boundaryDiagonalPatch.A boundaryDiagonalPatch.B t)
      (diagonalLambda (boundaryDiagonalPatch.targetCells i) 1) = t := by
  norm_num [Fin.forall_fin_succ, boundaryDiagonalPatch, diagonalLambda, segmentPoint,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

theorem diagonal_weight_cross (x : Point)
    (hx : x ∈ cell boundaryDiagonalPatch 0) (hy : x ∈ cell boundaryDiagonalPatch 1) :
    MvPolynomial.eval x (diagonalLambda 0 1) = MvPolynomial.eval x (diagonalLambda 1 1) := by
  simpa [diagonalLambda] using
    congrArg (fun r : ℝ => r-x 0) (diagonal_intersection_yz x hx hy)

theorem diagonal_weight_agrees (K J : Fin 2) (x : Point)
    (hx : x ∈ cell boundaryDiagonalPatch K) (hy : x ∈ cell boundaryDiagonalPatch J) :
    MvPolynomial.eval x (diagonalLambda K 1) = MvPolynomial.eval x (diagonalLambda J 1) :=
  congrFun (agrees_two_of_cross boundaryDiagonalPatch (fun I _ => diagonalLambda I 1)
    (fun y h0 h1 => funext fun _ => diagonal_weight_cross y h0 h1) K J x hx hy) 0

theorem diagonal_target_vertices : ∀ a, ∃ i j : Fin 4, i ≠ j ∧
    boundaryDiagonalPatch.vertices (boundaryDiagonalPatch.targetCells a) i =
      boundaryDiagonalPatch.A ∧
    boundaryDiagonalPatch.vertices (boundaryDiagonalPatch.targetCells a) j =
      boundaryDiagonalPatch.B := by
  norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, boundaryDiagonalPatch,
    Fin.ext_iff, -Fin.val_eq_zero_iff, funext_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

def diagonalReferenceWeight :
    ReferenceWeightData boundaryDiagonalPatch diagonalCompatibility boundaryDiagonalLift where
  b := fun K => diagonalLambda K 1
  degree := fun K => diagonalLambda_degree K 1
  agrees := diagonal_weight_agrees
  target := fun i t _ => diagonal_weight_target i t
  edges := diagonalLift_vector_edges
  support := fun _ _ _ K hK => False.elim (hK ⟨K,rfl⟩)
  hpre := diagonal_all_preliminary
  target_vertices := diagonal_target_vertices

#print axioms diagonalReferenceWeight

end LeanProject.Algebraic
