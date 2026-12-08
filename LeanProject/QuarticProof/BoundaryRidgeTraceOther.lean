import LeanProject.QuarticProof.BoundaryRidgeTraceShapes
import LeanProject.QuarticProof.BoundaryRidgeTraceTarget

noncomputable section
namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem ridge_target_one : ∀ p q,
    IsTargetEdge ridgeSourcePatch 1 p q ↔ (p = 0 ∧ q = 3) ∨ (p = 3 ∧ q = 0) := by
  norm_num [Fin.forall_fin_succ, IsTargetEdge, ridgeSourcePatch, bodyCapVertices,
    bodyA, bodyB, ringVertices, funext_iff, Fin.ext_iff, -Fin.val_eq_zero_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

theorem ridge_target_two : ∀ p q,
    IsTargetEdge ridgeSourcePatch 2 p q ↔ (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) := by
  norm_num [Fin.forall_fin_succ, IsTargetEdge, ridgeSourcePatch, bodyCapVertices,
    bodyA, bodyB, ringVertices, funext_iff, Fin.ext_iff, -Fin.val_eq_zero_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

theorem ridgeReferenceData_other (i : Fin 4) (K : Fin 8) (p q : Fin 4) (t : ℝ)
    (h : ¬ IsTargetEdge ridgeSourcePatch K p q) :
    MvPolynomial.eval (segmentPoint (bodyCapVertices 0 p) (bodyCapVertices 0 q) t)
      (ridgeReferenceData i K) = 0 := by
  by_cases hK1 : K = 1
  · subst K
    have ho : ¬ ((p = 0 ∧ q = 3) ∨ (p = 3 ∧ q = 0)) :=
      fun hp => h ((ridge_target_one p q).2 hp)
    fin_cases i
    all_goals simp [ridgeReferenceData, referenceBubble_on_edge,
      ridgeReferenceEdgeA_other 1 p q t ho, ridgeReferenceEdgeB_other 1 p q t ho,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  · by_cases hK2 : K = 2
    · subst K
      have ho : ¬ ((p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0)) :=
        fun hp => h ((ridge_target_two p q).2 hp)
      fin_cases i
      all_goals simp [ridgeReferenceData, referenceBubble_on_edge,
        ridgeReferenceEdgeA_other 0 p q t ho, ridgeReferenceEdgeB_other 0 p q t ho,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    · fin_cases K <;> fin_cases i
      all_goals norm_num [Fin.ext_iff, -Fin.val_eq_zero_iff] at hK1
      all_goals norm_num [Fin.ext_iff, -Fin.val_eq_zero_iff] at hK2
      all_goals simp [ridgeReferenceData, referenceBubble_on_edge,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
        body_cons_val_five, body_cons_val_six, body_cons_val_seven,
        Matrix.head_cons, Matrix.tail_cons]

theorem ridgeMomentField_other (i : Fin 4) :
    HasZeroOtherEdgeTraces ridgeSourcePatch (ridgeMomentField i) := by
  intro K p q _ hother t _
  rw [divergenceValue_edge_eq_pullback, ridgeSource_trace_vertices,
    ridgeSource_pullback, ridgeSourcePullbackData_shape]
  exact ridgeReferenceData_other i K p q t hother

theorem ridgeSourceLift_other
    (g : EdgeData (⊤ : Submodule ℝ (Fin 2 → ℝ))) :
    HasZeroOtherEdgeTraces ridgeSourcePatch (ridgeSourceLift g) := by
  intro K p q hpq hother t ht
  have hz : ∀ i, divergenceValue (ridgeMomentField i) K
      (segmentPoint (ridgeSourcePatch.vertices K p) (ridgeSourcePatch.vertices K q) t) = 0 :=
    fun i => ridgeMomentField_other i K p q hpq hother t ht
  change (divergenceValueLinearMap K
    (segmentPoint (ridgeSourcePatch.vertices K p) (ridgeSourcePatch.vertices K q) t))
      (ridgeSourceLift g) = 0
  simp only [ridgeSourceLift, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul]
  change (ridgeCoefficientA 0 g-ridgeCoefficientA 1 g) * divergenceValue (ridgeMomentField 0) K
    (segmentPoint (ridgeSourcePatch.vertices K p) (ridgeSourcePatch.vertices K q) t) +
    ridgeCoefficientA 1 g * divergenceValue (ridgeMomentField 1) K
    (segmentPoint (ridgeSourcePatch.vertices K p) (ridgeSourcePatch.vertices K q) t) +
    ridgeCoefficientB 0 g * divergenceValue (ridgeMomentField 2) K
    (segmentPoint (ridgeSourcePatch.vertices K p) (ridgeSourcePatch.vertices K q) t) +
    ridgeCoefficientB 1 g * divergenceValue (ridgeMomentField 3) K
    (segmentPoint (ridgeSourcePatch.vertices K p) (ridgeSourcePatch.vertices K q) t) = 0
  simp only [hz, mul_zero, add_zero]

#print axioms ridgeMomentField_other
#print axioms ridgeSourceLift_other

end LeanProject.Quartic.Boundary
