import LeanProject.AlgebraicProof.ReferenceBodyWeight
import LeanProject.QuarticProof.BoundaryRidgeTraces

noncomputable section
open scoped BigOperators
open LeanProject.Quartic
open LeanProject.Quartic.Boundary

namespace LeanProject.Algebraic

set_option maxRecDepth 10000

theorem ridgeSourceVstar_vector_edges :
    VanishesVectorOnEdges ridgeSourcePatch ridgeSourceVstar :=
  (vectorEdgeZeroSubmodule ridgeSourcePatch).sub_mem
    (bodyFaceA_vector_edges 2 (dirX+dirY)) (bodyFaceA_vector_edges 3 dirZ)

theorem ridgeSourceCommonA_vector_edges :
    VanishesVectorOnEdges ridgeSourcePatch ridgeSourceCommonA :=
  bodyFaceA_vector_edges 2 (dirX+dirY+dirZ)

theorem ridgeSourceEndpointB0_vector_edges :
    VanishesVectorOnEdges ridgeSourcePatch ridgeSourceEndpointB0 :=
  fun K i j _ t _ => faceField_vector_zero_on_edge ridgeSourcePatch bodyLambda bodyVertexIds
    bodyLambda_nodal_edge 4 0 1 dirX (by decide) (by decide) (by decide) K i j t

theorem ridgeSourceEndpointB1_vector_edges :
    VanishesVectorOnEdges ridgeSourcePatch ridgeSourceEndpointB1 :=
  fun K i j _ t _ => faceField_vector_zero_on_edge ridgeSourcePatch bodyLambda bodyVertexIds
    bodyLambda_nodal_edge 4 0 1 dirZ (by decide) (by decide) (by decide) K i j t

theorem ridgeSourceLift_vector_edges (g : EdgeData (⊤ : Submodule ℝ (Fin 2 → ℝ))) :
    VanishesVectorOnEdges ridgeSourcePatch (ridgeSourceLift g) :=
  let Z := vectorEdgeZeroSubmodule ridgeSourcePatch
  Z.add_mem
    (Z.add_mem
      (Z.add_mem (Z.smul_mem ((ridgeCoefficientA 0-ridgeCoefficientA 1) g)
        ridgeSourceVstar_vector_edges)
        (Z.smul_mem (ridgeCoefficientA 1 g) ridgeSourceCommonA_vector_edges))
      (Z.smul_mem (ridgeCoefficientB 0 g) ridgeSourceEndpointB0_vector_edges))
    (Z.smul_mem (ridgeCoefficientB 1 g) ridgeSourceEndpointB1_vector_edges)

theorem ridge_weight_target : ∀ i t,
    MvPolynomial.eval (segmentPoint ridgeSourcePatch.A ridgeSourcePatch.B t)
      (bodyLambda (ridgeSourcePatch.targetCells i) 4) = t := by
  norm_num [Fin.forall_fin_succ, ridgeSourcePatch, bodyLambda_expanded, bodyLambdaExpanded,
    bodyLocalLambda, bodyA, ringVertices, segmentPoint,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

theorem ridge_weight_zero_outside : ∀ K,
    K ∉ Set.range ridgeSourcePatch.targetCells → bodyLambda K 4 = 0 := by
  norm_num [Fin.forall_fin_succ, Set.mem_range, Fin.exists_fin_succ, ridgeSourcePatch,
    bodyLambda_expanded, bodyLambdaExpanded, Fin.ext_iff, -Fin.val_eq_zero_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, body_cons_val_six, body_cons_val_seven,
    Matrix.head_cons, Matrix.tail_cons]

theorem ridge_target_preliminary :
    ∀ i, ridgeSourcePatch.targetCells i ∈ ridgeSourcePatch.preliminaryCells := by
  norm_num [Fin.forall_fin_succ, ridgeSourcePatch, Fin.ext_iff, -Fin.val_eq_zero_iff,
    Matrix.head_cons, Matrix.tail_cons]

theorem ridge_target_vertices : ∀ a, ∃ i j : Fin 4, i ≠ j ∧
    ridgeSourcePatch.vertices (ridgeSourcePatch.targetCells a) i = ridgeSourcePatch.A ∧
      ridgeSourcePatch.vertices (ridgeSourcePatch.targetCells a) j = ridgeSourcePatch.B := by
  norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, ridgeSourcePatch, bodyCapVertices,
    bodyA, bodyB, ringVertices, Fin.ext_iff, -Fin.val_eq_zero_iff, funext_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

def ridgeSourceReferenceWeight : ReferenceWeightData ridgeSourcePatch ⊤ ridgeSourceLift where
  b := fun K => bodyLambda K 4
  degree := fun K => bodyLambda_degree K 4
  agrees := fun K J x hK hJ => bodyLambda_eval_agrees K J 4 x hK hJ
  target := fun i t _ => ridge_weight_target i t
  edges := ridgeSourceLift_vector_edges
  support := fun r hr a => weighted_support_of_cut ridgeSourcePatch _
    (ridgeSourceLift (a,0)) (ridgeSourceLift_support _) (fun K hK =>
      Or.inl (ridge_weight_zero_outside K hK)) r hr
  hpre := ridge_target_preliminary
  target_vertices := ridge_target_vertices

#print axioms ridgeSourceReferenceWeight

end LeanProject.Algebraic
