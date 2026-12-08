import LeanProject.QuarticProof.BodyLiftIdentitiesA
import LeanProject.QuarticProof.BodyLiftIdentitiesB
import LeanProject.QuarticProof.BodyLiftReference
import LeanProject.QuarticProof.BodyBubbleEdges
import LeanProject.QuarticProof.BodyReferenceEdges

noncomputable section
namespace LeanProject.Quartic

theorem body_non_target_pair {K : Fin 8} {a b : Fin 4}
    (hK : K.val < 6) (hn : ¬ IsTargetEdge bodyCapPatch K a b) :
    ¬ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) :=
  fun hp => hn (hp.elim
    (fun h => Or.inl
      ⟨(congrArg (bodyCapVertices K) h.1).trans (body_original_endpoints K hK).1,
       (congrArg (bodyCapVertices K) h.2).trans (body_original_endpoints K hK).2⟩)
    (fun h => Or.inr
      ⟨(congrArg (bodyCapVertices K) h.1).trans (body_original_endpoints K hK).2,
       (congrArg (bodyCapVertices K) h.2).trans (body_original_endpoints K hK).1⟩))

theorem bodyEndpointA_other_edge_traces (i : Fin 6) :
    HasZeroOtherEdgeTraces bodyCapPatch (bodyEndpointA i) := by
  intro K a b hab hnot t ht
  change MvPolynomial.eval (segmentPoint (bodyCapVertices K a) (bodyCapVertices K b) t)
    (divergence (bodyEndpointA i) K) = 0
  rw [← eval_tetraPullback_edge (bodyCapVertices K) (divergence (bodyEndpointA i) K) a b t,
    bodyEndpointA_pullback]
  by_cases hKi : K.val = i.val
  · have hp := body_non_target_pair (lt_of_eq_of_lt hKi i.isLt) hnot
    simp [bodyLiftAPullbackData, hKi, referenceLiftA_other_edge t a b hp,
      referenceBubble_on_edge, MvPolynomial.smul_eval]
  · simp [bodyLiftAPullbackData, hKi, referenceBubble_on_edge, MvPolynomial.smul_eval]

theorem bodyEndpointB_other_edge_traces (i : Fin 6) :
    HasZeroOtherEdgeTraces bodyCapPatch (bodyEndpointB i) := by
  intro K a b hab hnot t ht
  change MvPolynomial.eval (segmentPoint (bodyCapVertices K a) (bodyCapVertices K b) t)
    (divergence (bodyEndpointB i) K) = 0
  rw [← eval_tetraPullback_edge (bodyCapVertices K) (divergence (bodyEndpointB i) K) a b t,
    bodyEndpointB_pullback]
  by_cases hKi : K.val = i.val
  · have hp := body_non_target_pair (lt_of_eq_of_lt hKi i.isLt) hnot
    simp [bodyLiftBPullbackData, hKi, referenceLiftB_other_edge t a b hp,
      referenceBubble_on_edge, MvPolynomial.smul_eval]
  · simp [bodyLiftBPullbackData, hKi, referenceBubble_on_edge, MvPolynomial.smul_eval]

#print axioms bodyEndpointA_other_edge_traces
#print axioms bodyEndpointB_other_edge_traces
end LeanProject.Quartic

