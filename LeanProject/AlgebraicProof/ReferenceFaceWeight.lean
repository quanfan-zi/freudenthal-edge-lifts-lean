import LeanProject.AlgebraicProof.ReferenceWeightData
import LeanProject.AlgebraicProof.NodalReferenceCoordinates
import LeanProject.QuarticProof.InteriorFaceProof

noncomputable section
open scoped BigOperators
open LeanProject.Quartic
open LeanProject.Quartic.InteriorFace

namespace LeanProject.Algebraic

set_option maxRecDepth 10000

theorem faceEndpointA_vector_edges (i : Fin 4) :
    VanishesVectorOnEdges facePatch (faceEndpointA i) :=
  fun K p q _ t _ => faceField_vector_zero_on_edge facePatch faceLambda faceVertexIds
    faceLambda_nodal_edge 0 1 (Fin.natAdd 2 i) (faceRing i-faceA) (by decide)
    (fun h => (by omega : (0 : ℕ) ≠ 2+i.val) (congrArg Fin.val h))
    (fun h => (by omega : (1 : ℕ) ≠ 2+i.val) (congrArg Fin.val h)) K p q t

theorem faceEndpointB_vector_edges (i : Fin 4) :
    VanishesVectorOnEdges facePatch (faceEndpointB i) :=
  fun K p q _ t _ => faceField_vector_zero_on_edge facePatch faceLambda faceVertexIds
    faceLambda_nodal_edge 1 0 (Fin.natAdd 2 i) (faceRing i-faceB) (by decide)
    (fun h => (by omega : (1 : ℕ) ≠ 2+i.val) (congrArg Fin.val h))
    (fun h => (by omega : (0 : ℕ) ≠ 2+i.val) (congrArg Fin.val h)) K p q t

theorem faceLift_vector_edges (g : EdgeData faceCompatibility) :
    VanishesVectorOnEdges facePatch (faceLift g) := by
  simpa only [faceLift, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.smulRight_apply] using
    ((vectorEdgeZeroSubmodule facePatch).sum_mem (fun (i : Fin 4) _ =>
      (vectorEdgeZeroSubmodule facePatch).add_mem
        ((vectorEdgeZeroSubmodule facePatch).smul_mem (faceCoeffA i g)
          (faceEndpointA_vector_edges i))
        ((vectorEdgeZeroSubmodule facePatch).smul_mem (faceCoeffB i g)
          (faceEndpointB_vector_edges i))))

theorem face_weight_target : ∀ i t,
    MvPolynomial.eval (segmentPoint facePatch.A facePatch.B t)
      (faceLambda (facePatch.targetCells i) 1) = t := by
  norm_num [Fin.forall_fin_succ, facePatch, faceLambda, faceA, faceB,
    Boundary.affinePolynomial, segmentPoint,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]

theorem face_target_vertices : ∀ a, ∃ i j : Fin 4, i ≠ j ∧
    facePatch.vertices (facePatch.targetCells a) i = facePatch.A ∧
      facePatch.vertices (facePatch.targetCells a) j = facePatch.B := by
  norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, facePatch,
    faceA, faceB, faceRing, Fin.ext_iff, -Fin.val_eq_zero_iff, funext_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

def faceReferenceWeight : ReferenceWeightData facePatch faceCompatibility faceLift where
  b := fun K => faceLambda K 1
  degree := fun K => faceLambda_degree K 1
  agrees := fun K J x hK hJ => faceLambda_agrees K J 1 x hK hJ
  target := fun i t _ => face_weight_target i t
  edges := faceLift_vector_edges
  support := fun _ _ _ K hK => False.elim (hK ⟨K,rfl⟩)
  hpre := fun i => Finset.mem_univ i
  target_vertices := face_target_vertices

#print axioms faceReferenceWeight

end LeanProject.Algebraic
