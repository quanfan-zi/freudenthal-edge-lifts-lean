import LeanProject.QuarticProof.BodyLiftMoments
import LeanProject.QuarticProof.BodyOperators
import LeanProject.QuarticProof.BodyTraceSum
import LeanProject.QuarticProof.BodyLiftEdges
import LeanProject.QuarticProof.BodyTrace
import LeanProject.QuarticProof.BodyTraceB

noncomputable section
open scoped BigOperators
namespace LeanProject.Quartic

theorem bodyLift_target_trace (g : BodyData) : HasTargetTrace bodyCapPatch (bodyLift g) g := by
  intro k t ht
  change divergenceValue (bodyLift g) (Fin.castLE (by decide : 6 ≤ 8) k)
    (segmentPoint bodyA bodyB t) = prescribedTrace g k t
  simp [bodyLift_apply, bodyPreliminary, body_trace_sum, body_trace_add,
    body_trace_smul, bodyEndpointA_target, bodyEndpointB_target, prescribedTrace,
    Finset.sum_add_distrib, mul_assoc]

theorem bodyLift_other_edge_trace (g : BodyData) :
    HasZeroOtherEdgeTraces bodyCapPatch (bodyLift g) := by
  rw [bodyLift_apply]
  exact (otherEdgeZeroSubmodule bodyCapPatch).sum_mem (fun i _ =>
    (otherEdgeZeroSubmodule bodyCapPatch).add_mem
      ((otherEdgeZeroSubmodule bodyCapPatch).smul_mem _ (bodyEndpointA_other_edge_traces i))
      ((otherEdgeZeroSubmodule bodyCapPatch).smul_mem _ (bodyEndpointB_other_edge_traces i)))

#print axioms bodyLift_target_trace
#print axioms bodyLift_other_edge_trace

end LeanProject.Quartic



