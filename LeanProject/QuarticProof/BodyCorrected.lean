import LeanProject.QuarticProof.BodyTheorem

noncomputable section
namespace LeanProject.Quartic

/-- The explicit corrected field U = L - R on the six-star with its cap. -/
def bodyCorrected : BodyData →ₗ[ℝ] Field 8 := bodyLift - bodyRepair

theorem bodyCorrected_apply (g : BodyData) :
    bodyCorrected g = bodyLift g - bodyRepair g := rfl

theorem bodyCorrected_admissible (g : BodyData) :
    IsAdmissibleQuarticField bodyCapPatch (bodyCorrected g) :=
  admissible_sub bodyCapPatch (bodyLift_admissible g)
    (bodyMomentRepair_admissible (bodyLiftZeroSumMoments g))

theorem bodyRepair_target_trace_zero (g : BodyData) (k : Fin 6) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    divergenceValue (bodyRepair g) (bodyCapPatch.targetCells k)
      (segmentPoint bodyCapPatch.A bodyCapPatch.B t) = 0 :=
  ((congrArg (divergenceValue (bodyRepair g) (Fin.castLE (by decide : 6 ≤ 8) k))
      (congrArg₂ (fun a b => segmentPoint a b t)
        (body_original_endpoints (Fin.castLE (by decide : 6 ≤ 8) k) k.isLt).1
        (body_original_endpoints (Fin.castLE (by decide : 6 ≤ 8) k) k.isLt).2)).symm).trans
    (bodyMomentRepair_all_edge_traces (bodyLiftZeroSumMoments g)
      (Fin.castLE (by decide : 6 ≤ 8) k) 0 1 (by decide) t ht)

theorem bodyCorrected_target_trace (g : BodyData) :
    HasTargetTrace bodyCapPatch (bodyCorrected g) g :=
  fun k t ht =>
    ((divergenceValueLinearMap (bodyCapPatch.targetCells k)
      (segmentPoint bodyCapPatch.A bodyCapPatch.B t)).map_sub
        (bodyLift g) (bodyRepair g)).trans
      ((congrArg₂ (· - ·) (bodyLift_target_trace g k t ht)
        (bodyRepair_target_trace_zero g k t ht)).trans (sub_zero _))

theorem bodyCorrected_other_edge_traces (g : BodyData) :
    HasZeroOtherEdgeTraces bodyCapPatch (bodyCorrected g) :=
  (otherEdgeZeroSubmodule bodyCapPatch).sub_mem (bodyLift_other_edge_trace g)
    (fun K i j hij _hn t ht =>
      bodyMomentRepair_all_edge_traces (bodyLiftZeroSumMoments g) K i j hij t ht)

theorem bodyCorrected_moments_zero (g : BodyData) :
    moments bodyCapPatch (bodyCorrected g) = 0 :=
  ((momentsLinearMap bodyCapPatch).map_sub (bodyLift g) (bodyRepair g)).trans
    ((congrArg (fun m => moments bodyCapPatch (bodyLift g) - m)
      (bodyRepair_moments g)).trans (sub_self _))

theorem bodyCorrected_moments_zero_apply (g : BodyData) (K : Fin 8) :
    moments bodyCapPatch (bodyCorrected g) K = 0 :=
  congrFun (bodyCorrected_moments_zero g) K

/-- U preserves the prescribed target trace and has zero moments in every cell. -/
theorem bodyCorrected_properties (g : BodyData) :
    IsAdmissibleQuarticField bodyCapPatch (bodyCorrected g) ∧
    HasTargetTrace bodyCapPatch (bodyCorrected g) g ∧
    HasZeroOtherEdgeTraces bodyCapPatch (bodyCorrected g) ∧
    moments bodyCapPatch (bodyCorrected g) = 0 :=
  ⟨bodyCorrected_admissible g, bodyCorrected_target_trace g,
    bodyCorrected_other_edge_traces g, bodyCorrected_moments_zero g⟩

#print axioms bodyCorrected_properties
#print axioms bodyCorrected_moments_zero_apply
end LeanProject.Quartic

