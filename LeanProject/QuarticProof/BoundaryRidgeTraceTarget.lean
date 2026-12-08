import LeanProject.QuarticProof.RidgeMomentIdentities
import LeanProject.QuarticProof.BoundaryPullbackEdges
import LeanProject.QuarticProof.BodyTraceLinear

noncomputable section
namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def ridgeATraceData : Fin 4 → Fin 2 → ℝ := ![![1,0], ![1,1], ![0,0], ![0,0]]
def ridgeBTraceData : Fin 4 → Fin 2 → ℝ := ![![0,0], ![0,0], ![1,0], ![0,1]]

theorem ridgeSource_trace_vertices : ridgeSourcePatch.vertices = bodyCapVertices := rfl

theorem ridgeMomentField_target (i : Fin 4) (a : Fin 2) (t : ℝ) :
    divergenceValue (ridgeMomentField i) (ridgeSourcePatch.targetCells a)
      (segmentPoint ridgeSourcePatch.A ridgeSourcePatch.B t) =
      ridgeATraceData i a * (1-t)^2*t + ridgeBTraceData i a * (1-t)*t^2 := by
  have hseg : segmentPoint ridgeSourcePatch.A ridgeSourcePatch.B t =
      segmentPoint (ridgeSourcePatch.vertices (ridgeSourcePatch.targetCells a) 0)
        (ridgeSourcePatch.vertices (ridgeSourcePatch.targetCells a) (![2,3] a)) t := by
    fin_cases a <;> rfl
  rw [hseg, divergenceValue_edge_eq_pullback, ridgeSource_trace_vertices, ridgeSource_pullback]
  fin_cases i <;> fin_cases a
  all_goals norm_num [ridgeATraceData, ridgeBTraceData, ridgeSourcePatch,
    ridgeSourcePullbackData, bodyCxyz, segmentPoint, bodyCapVertices, bodyA, bodyB,
    ringVertices, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, body_cons_val_six, body_cons_val_seven,
    Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

theorem ridgeSourceLift_target
    (g : EdgeData (⊤ : Submodule ℝ (Fin 2 → ℝ))) :
    HasTargetTrace ridgeSourcePatch (ridgeSourceLift g) g := by
  intro a t _
  change (divergenceValueLinearMap (ridgeSourcePatch.targetCells a)
    (segmentPoint ridgeSourcePatch.A ridgeSourcePatch.B t)) (ridgeSourceLift g) =
    prescribedTrace g a t
  simp only [ridgeSourceLift, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul]
  change (ridgeCoefficientA 0 g-ridgeCoefficientA 1 g) * divergenceValue (ridgeMomentField 0)
    (ridgeSourcePatch.targetCells a) (segmentPoint ridgeSourcePatch.A ridgeSourcePatch.B t) +
    ridgeCoefficientA 1 g * divergenceValue (ridgeMomentField 1)
    (ridgeSourcePatch.targetCells a) (segmentPoint ridgeSourcePatch.A ridgeSourcePatch.B t) +
    ridgeCoefficientB 0 g * divergenceValue (ridgeMomentField 2)
    (ridgeSourcePatch.targetCells a) (segmentPoint ridgeSourcePatch.A ridgeSourcePatch.B t) +
    ridgeCoefficientB 1 g * divergenceValue (ridgeMomentField 3)
    (ridgeSourcePatch.targetCells a) (segmentPoint ridgeSourcePatch.A ridgeSourcePatch.B t) =
    prescribedTrace g a t
  rw [ridgeMomentField_target, ridgeMomentField_target,
    ridgeMomentField_target, ridgeMomentField_target]
  fin_cases a
  all_goals norm_num [ridgeATraceData, ridgeBTraceData, ridgeCoefficientA,
    ridgeCoefficientB, prescribedTrace, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

#print axioms ridgeMomentField_target
#print axioms ridgeSourceLift_target

end LeanProject.Quartic.Boundary
