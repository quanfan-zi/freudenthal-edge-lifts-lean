import LeanProject.AlgebraicProof.ReferenceWeightData
import LeanProject.AlgebraicProof.NodalReferenceCoordinates
import LeanProject.QuarticProof.BoundaryCoordinateProof

noncomputable section
open scoped BigOperators
open LeanProject.Quartic
open LeanProject.Quartic.Boundary

namespace LeanProject.Algebraic

set_option maxRecDepth 10000

theorem coordinateFace_vector_edges (a b c : Fin 8) (d : Point)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    VanishesVectorOnEdges boundaryCoordinatePatch (faceField coordinateLambda a b c d) :=
  fun K p q _ t _ => faceField_vector_zero_on_edge boundaryCoordinatePatch coordinateLambda
    coordinateVertexIds coordinateLambda_nodal_edge a b c d hab hac hbc K p q t

theorem coordinateEndpointA_vector_edges : ∀ i : Fin 3,
    VanishesVectorOnEdges boundaryCoordinatePatch (coordinateEndpointA i) :=
  let h3 := fun d => coordinateFace_vector_edges 0 1 3 d (by decide) (by decide) (by decide)
  let h4 := fun d => coordinateFace_vector_edges 0 1 4 d (by decide) (by decide) (by decide)
  Fin.cases (h3 (dirX+dirY+dirZ))
    (Fin.cases ((vectorEdgeZeroSubmodule boundaryCoordinatePatch).neg_mem (h3 dirX))
      (Fin.cases ((vectorEdgeZeroSubmodule boundaryCoordinatePatch).add_mem
        (h4 (dirX+dirY+dirZ)) (h3 dirX)) (fun i => Fin.elim0 i)))

theorem coordinateEndpointB_vector_edges : ∀ i : Fin 3,
    VanishesVectorOnEdges boundaryCoordinatePatch (coordinateEndpointB i) :=
  let h3 := fun d => coordinateFace_vector_edges 1 0 3 d (by decide) (by decide) (by decide)
  let h4 := fun d => coordinateFace_vector_edges 1 0 4 d (by decide) (by decide) (by decide)
  Fin.cases ((vectorEdgeZeroSubmodule boundaryCoordinatePatch).sub_mem (h3 dirY) (h4 dirX))
    (Fin.cases (h4 dirX) (Fin.cases (h4 dirY) (fun i => Fin.elim0 i)))

theorem coordinateLift_vector_edges (g : EdgeData (⊤ : Submodule ℝ (Fin 3 → ℝ))) :
    VanishesVectorOnEdges boundaryCoordinatePatch (boundaryCoordinateLift g) :=
  (boundaryCoordinateLift_apply g).symm ▸
    (vectorEdgeZeroSubmodule boundaryCoordinatePatch).sum_mem (fun i _ =>
      (vectorEdgeZeroSubmodule boundaryCoordinatePatch).add_mem
        ((vectorEdgeZeroSubmodule boundaryCoordinatePatch).smul_mem (coordinateCoeffA i g)
          (coordinateEndpointA_vector_edges i))
        ((vectorEdgeZeroSubmodule boundaryCoordinatePatch).smul_mem (coordinateCoeffB i g)
          (coordinateEndpointB_vector_edges i)))

theorem coordinate_weight_target : ∀ i t,
    MvPolynomial.eval (segmentPoint boundaryCoordinatePatch.A boundaryCoordinatePatch.B t)
      (coordinateLambda (boundaryCoordinatePatch.targetCells i) 1) = t := by
  norm_num [Fin.forall_fin_succ, boundaryCoordinatePatch, coordinateLambda_expanded,
    coordinateLambdaExpanded, affinePolynomial, segmentPoint, Fin.castLE,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]
  intro t
  ring

theorem coordinate_weight_cut : ∀ K,
    K ∉ Set.range boundaryCoordinatePatch.targetCells →
      coordinateLambda K 1 = 0 ∨ K ∉ boundaryCoordinatePatch.preliminaryCells := by
  norm_num [Fin.forall_fin_succ, Set.mem_range, Fin.exists_fin_succ, boundaryCoordinatePatch,
    Fin.castLE, Fin.ext_iff, -Fin.val_eq_zero_iff]

theorem coordinate_target_preliminary :
    ∀ i, boundaryCoordinatePatch.targetCells i ∈ boundaryCoordinatePatch.preliminaryCells := by
  norm_num [Fin.forall_fin_succ, boundaryCoordinatePatch,
    Fin.castLE, Fin.ext_iff, -Fin.val_eq_zero_iff]

theorem coordinate_target_vertices : ∀ a, ∃ i j : Fin 4, i ≠ j ∧
    boundaryCoordinatePatch.vertices (boundaryCoordinatePatch.targetCells a) i =
      boundaryCoordinatePatch.A ∧
    boundaryCoordinatePatch.vertices (boundaryCoordinatePatch.targetCells a) j =
      boundaryCoordinatePatch.B := by
  norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, boundaryCoordinatePatch,
    Fin.castLE, Fin.ext_iff, -Fin.val_eq_zero_iff, funext_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

def coordinateReferenceWeight :
    ReferenceWeightData boundaryCoordinatePatch ⊤ boundaryCoordinateLift where
  b := fun K => coordinateLambda K 1
  degree := fun K => coordinateLambda_degree K 1
  agrees := fun K J x hK hJ => coordinateLambda_eval_agrees K J 1 x hK hJ
  target := fun i t _ => coordinate_weight_target i t
  edges := coordinateLift_vector_edges
  support := fun r hr a => weighted_support_of_cut boundaryCoordinatePatch _
    (boundaryCoordinateLift (a,0)) (boundaryCoordinateLift_support _) coordinate_weight_cut r hr
  hpre := coordinate_target_preliminary
  target_vertices := coordinate_target_vertices

#print axioms coordinateReferenceWeight

end LeanProject.Algebraic
