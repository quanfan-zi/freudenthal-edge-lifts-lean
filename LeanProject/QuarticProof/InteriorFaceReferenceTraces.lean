import LeanProject.QuarticProof.InteriorFaceMorePullbacks
import LeanProject.QuarticProof.BodyReferenceEdges

noncomputable section
open MvPolynomial
namespace LeanProject.Quartic.InteriorFace

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem face_target_iff : ∀ K p q,
    IsTargetEdge facePatch K p q ↔ (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by
  norm_num [Fin.forall_fin_succ, IsTargetEdge, facePatch, faceA, faceB, faceRing,
    funext_iff, Fin.ext_iff, -Fin.val_eq_zero_iff, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

theorem face_reference_factor_other (p q : Fin 4) (t : ℝ)
    (h : ¬ ((p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0))) :
    (1 - segmentPoint (bodyCapVertices 0 p) (bodyCapVertices 0 q) t 0) *
      segmentPoint (bodyCapVertices 0 p) (bodyCapVertices 0 q) t 2 = 0 := by
  fin_cases p <;> fin_cases q
  all_goals norm_num [Fin.ext_iff, -Fin.val_eq_zero_iff] at h
  all_goals norm_num [segmentPoint, bodyCapVertices, bodyA, bodyB, ringVertices,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

theorem face_reference_product_other (p q : Fin 4) (t : ℝ)
    (h : ¬ ((p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0))) (f : Poly) :
    MvPolynomial.eval (segmentPoint (bodyCapVertices 0 p) (bodyCapVertices 0 q) t)
      ((1-X 0)*X 2*f) = 0 := by
  simp only [map_mul, map_sub, map_one, MvPolynomial.eval_X,
    face_reference_factor_other p q t h, zero_mul]

theorem facePatch_first (K : Fin 4) : facePatch.vertices K 0 = faceA := by
  fin_cases K <;> rfl
theorem facePatch_second (K : Fin 4) : facePatch.vertices K 1 = faceB := by
  fin_cases K <;> rfl

theorem faceEndpointA_target (i K : Fin 4) (t : ℝ) :
    divergenceValue (faceEndpointA i) K (segmentPoint faceA faceB t) =
      if i = K then (1-t)^2*t else if i = faceNext K then (1-t)^2*t else 0 := by
  have he := eval_tetraPullback_edge (facePatch.vertices K) (divergence (faceEndpointA i) K) 0 1 t
  rw [facePatch_first, facePatch_second, faceEndpointA_pullback] at he
  rw [divergenceValue, ← he]
  split_ifs
  all_goals norm_num [faceReferenceA2, faceReferenceA3,
    segmentPoint, bodyCapVertices, bodyA, bodyB, ringVertices,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

theorem faceEndpointB_target (i K : Fin 4) (t : ℝ) :
    divergenceValue (faceEndpointB i) K (segmentPoint faceA faceB t) =
      if i = K then (1-t)*t^2 else if i = faceNext K then (1-t)*t^2 else 0 := by
  have he := eval_tetraPullback_edge (facePatch.vertices K) (divergence (faceEndpointB i) K) 0 1 t
  rw [facePatch_first, facePatch_second, faceEndpointB_pullback] at he
  rw [divergenceValue, ← he]
  split_ifs
  all_goals norm_num [faceReferenceB2, faceReferenceB3,
    segmentPoint, bodyCapVertices, bodyA, bodyB, ringVertices,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

theorem faceEndpointA_other (i : Fin 4) : HasZeroOtherEdgeTraces facePatch (faceEndpointA i) := by
  intro K p q _ hother t _
  have ho : ¬ ((p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)) :=
    fun h => hother ((face_target_iff K p q).2 h)
  change MvPolynomial.eval (segmentPoint (facePatch.vertices K p) (facePatch.vertices K q) t)
    (divergence (faceEndpointA i) K) = 0
  rw [← eval_tetraPullback_edge, faceEndpointA_pullback]
  split_ifs
  · exact face_reference_product_other p q t ho ((1-X 0)-2*(X 0-X 1))
  · exact face_reference_product_other p q t ho ((1-X 0)-2*(X 1-X 2))
  · exact map_zero _

theorem faceEndpointB_other (i : Fin 4) : HasZeroOtherEdgeTraces facePatch (faceEndpointB i) := by
  intro K p q _ hother t _
  have ho : ¬ ((p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)) :=
    fun h => hother ((face_target_iff K p q).2 h)
  change MvPolynomial.eval (segmentPoint (facePatch.vertices K p) (facePatch.vertices K q) t)
    (divergence (faceEndpointB i) K) = 0
  rw [← eval_tetraPullback_edge, faceEndpointB_pullback]
  split_ifs
  · exact face_reference_product_other p q t ho (X 2-2*(X 0-X 1))
  · exact face_reference_product_other p q t ho (X 2-2*(X 1-X 2))
  · exact map_zero _

#print axioms faceEndpointA_target
#print axioms faceEndpointB_target
#print axioms faceEndpointA_other
#print axioms faceEndpointB_other

end LeanProject.Quartic.InteriorFace
