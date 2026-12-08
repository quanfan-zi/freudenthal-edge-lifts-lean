import LeanProject.QuarticProof.BodyMomentIdentities
import LeanProject.QuarticProof.BodyBubbleShape
import LeanProject.QuarticProof.BodyBubbleEdges
import LeanProject.QuarticProof.BodyReferenceEdges
import LeanProject.QuarticProof.BodyBubbleWShape
import LeanProject.QuarticProof.BodyMomentW
import LeanProject.QuarticProof.BodyTraceLinear
import LeanProject.QuarticProof.BodyOperators

noncomputable section
namespace LeanProject.Quartic

theorem bodyPhi_all_edge_traces (i : Fin 4) :
    HasZeroAllEdgeTraces bodyCapPatch (bodyPhi i) := by
  intro K a b hab t ht
  change MvPolynomial.eval (segmentPoint (bodyCapVertices K a) (bodyCapVertices K b) t) (divergence (bodyPhi i) K) = 0

  rw [← eval_tetraPullback_edge (bodyCapVertices K) (divergence (bodyPhi i) K) a b t,
    bodyFan_pullback, bodyFan_data_is_bubble, MvPolynomial.smul_eval,
    referenceBubble_on_edge, mul_zero]

theorem bodyW_all_edge_traces : HasZeroAllEdgeTraces bodyCapPatch bodyW := by
  intro K a b hab t ht
  change MvPolynomial.eval (segmentPoint (bodyCapVertices K a) (bodyCapVertices K b) t) (divergence bodyW K) = 0
  rw [← eval_tetraPullback_edge (bodyCapVertices K) (divergence bodyW K) a b t,
    bodyW_pullback, bodyW_data_is_bubble, MvPolynomial.smul_eval,
    referenceBubble_on_edge, mul_zero]

theorem bodyWChi_all_edge_traces : HasZeroAllEdgeTraces bodyCapPatch bodyWChi :=
  (allEdgeZeroSubmodule bodyCapPatch).add_mem
    ((allEdgeZeroSubmodule bodyCapPatch).smul_mem (-270) bodyW_all_edge_traces)
    ((allEdgeZeroSubmodule bodyCapPatch).smul_mem 180
      ((allEdgeZeroSubmodule bodyCapPatch).add_mem
        ((allEdgeZeroSubmodule bodyCapPatch).sub_mem
          ((allEdgeZeroSubmodule bodyCapPatch).sub_mem
            (bodyPhi_all_edge_traces 0) (bodyPhi_all_edge_traces 1))
          (bodyPhi_all_edge_traces 2)) (bodyPhi_all_edge_traces 3)))

#print axioms bodyPhi_all_edge_traces
#print axioms bodyW_all_edge_traces
#print axioms bodyWChi_all_edge_traces
end LeanProject.Quartic



