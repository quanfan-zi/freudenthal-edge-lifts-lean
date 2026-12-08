import LeanProject.AlgebraicProof.ReferenceWeightData
import LeanProject.AlgebraicProof.NodalReferenceCoordinates
import LeanProject.QuarticProof.BodyTheorem

noncomputable section
open scoped BigOperators
open LeanProject.Quartic

namespace LeanProject.Algebraic

set_option maxRecDepth 10000

theorem bodyFaceA_vector_edges (i : Fin 6) (d : Point) :
    VanishesVectorOnEdges bodyCapPatch (bodyFaceA i d) :=
  fun K p q _ t _ => faceField_vector_zero_on_edge bodyCapPatch bodyLambda bodyVertexIds
    bodyLambda_nodal_edge 0 1 (⟨i.val+2, by omega⟩ : Fin 9) d
    (by decide)
    (fun h => (by omega : (0 : ℕ) ≠ i.val+2) (congrArg Fin.val h))
    (fun h => (by omega : (1 : ℕ) ≠ i.val+2) (congrArg Fin.val h)) K p q t

theorem bodyFaceB_vector_edges (i : Fin 6) (d : Point) :
    VanishesVectorOnEdges bodyCapPatch (bodyFaceB i d) :=
  fun K p q _ t _ => faceField_vector_zero_on_edge bodyCapPatch bodyLambda bodyVertexIds
    bodyLambda_nodal_edge 1 0 (⟨i.val+2, by omega⟩ : Fin 9) d
    (by decide)
    (fun h => (by omega : (1 : ℕ) ≠ i.val+2) (congrArg Fin.val h))
    (fun h => (by omega : (0 : ℕ) ≠ i.val+2) (congrArg Fin.val h)) K p q t

theorem bodyEndpointA_vector_edges : ∀ i : Fin 6,
    VanishesVectorOnEdges bodyCapPatch (bodyEndpointA i) :=
  let Z := vectorEdgeZeroSubmodule bodyCapPatch
  Fin.cases (Z.sub_mem (bodyFaceA_vector_edges 0 dirX) (bodyFaceA_vector_edges 5 dirZ))
    (Fin.cases (Z.sub_mem (bodyFaceA_vector_edges 2 dirY) (bodyFaceA_vector_edges 3 dirZ))
      (Fin.cases (bodyFaceA_vector_edges 3 dirZ)
        (Fin.cases (bodyFaceA_vector_edges 3 dirY)
          (Fin.cases (Z.sub_mem (bodyFaceA_vector_edges 4 dirZ) (bodyFaceA_vector_edges 3 dirY))
            (Fin.cases (bodyFaceA_vector_edges 5 dirZ) (fun i => Fin.elim0 i))))))

theorem bodyEndpointB_vector_edges : ∀ i : Fin 6,
    VanishesVectorOnEdges bodyCapPatch (bodyEndpointB i) :=
  let Z := vectorEdgeZeroSubmodule bodyCapPatch
  Fin.cases (Z.neg_mem (bodyFaceB_vector_edges 0 dirY))
    (Fin.cases (Z.neg_mem (bodyFaceB_vector_edges 2 dirX))
      (Fin.cases (Z.neg_mem (bodyFaceB_vector_edges 2 dirZ))
        (Fin.cases (Z.neg_mem (bodyFaceB_vector_edges 4 dirY))
          (Fin.cases (Z.neg_mem (bodyFaceB_vector_edges 4 dirX))
            (Fin.cases (Z.neg_mem (bodyFaceB_vector_edges 0 dirZ)) (fun i => Fin.elim0 i))))))

theorem bodyLift_vector_edges (g : BodyData) : VanishesVectorOnEdges bodyCapPatch (bodyLift g) :=
  (bodyLift_apply g).symm ▸
    (vectorEdgeZeroSubmodule bodyCapPatch).sum_mem (fun i _ =>
      (vectorEdgeZeroSubmodule bodyCapPatch).add_mem
        ((vectorEdgeZeroSubmodule bodyCapPatch).smul_mem ((g.1 : Fin 6 → ℝ) i)
          (bodyEndpointA_vector_edges i))
        ((vectorEdgeZeroSubmodule bodyCapPatch).smul_mem ((g.2 : Fin 6 → ℝ) i)
          (bodyEndpointB_vector_edges i)))

theorem body_weight_target : ∀ i t,
    MvPolynomial.eval (segmentPoint bodyCapPatch.A bodyCapPatch.B t)
      (bodyLambda (bodyCapPatch.targetCells i) 1) = t := by
  norm_num [Fin.forall_fin_succ, bodyCapPatch, bodyLambda_expanded, bodyLambdaExpanded,
    bodyLocalLambda, bodyA, bodyB, segmentPoint, Fin.castLE,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]

theorem body_weight_cut : ∀ K,
    K ∉ Set.range bodyCapPatch.targetCells →
      bodyLambda K 1 = 0 ∨ K ∉ bodyCapPatch.preliminaryCells := by
  norm_num [Fin.forall_fin_succ, Set.mem_range, Fin.exists_fin_succ, bodyCapPatch,
    Fin.castLE, Fin.ext_iff, -Fin.val_eq_zero_iff]

theorem body_target_preliminary :
    ∀ i, bodyCapPatch.targetCells i ∈ bodyCapPatch.preliminaryCells := by
  norm_num [Fin.forall_fin_succ, bodyCapPatch, Fin.castLE, Fin.ext_iff, -Fin.val_eq_zero_iff]

theorem body_target_vertices : ∀ a, ∃ i j : Fin 4, i ≠ j ∧
    bodyCapPatch.vertices (bodyCapPatch.targetCells a) i = bodyCapPatch.A ∧
      bodyCapPatch.vertices (bodyCapPatch.targetCells a) j = bodyCapPatch.B := by
  norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, bodyCapPatch, bodyCapVertices,
    bodyA, bodyB, ringVertices, Fin.castLE, Fin.ext_iff, -Fin.val_eq_zero_iff,
    funext_iff, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]

def bodyReferenceWeight : ReferenceWeightData bodyCapPatch ⊤ bodyLift where
  b := fun K => bodyLambda K 1
  degree := fun K => bodyLambda_degree K 1
  agrees := fun K J x hK hJ => bodyLambda_eval_agrees K J 1 x hK hJ
  target := fun i t _ => body_weight_target i t
  edges := bodyLift_vector_edges
  support := fun r hr a => weighted_support_of_cut bodyCapPatch _ (bodyLift (a,0))
    (bodyLift_supported _) body_weight_cut r hr
  hpre := body_target_preliminary
  target_vertices := body_target_vertices

#print axioms bodyReferenceWeight

end LeanProject.Algebraic
