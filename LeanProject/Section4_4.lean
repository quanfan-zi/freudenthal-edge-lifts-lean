import LeanProject.AlgebraicProof.ReferenceCases
import LeanProject.QuarticProof.BodyCorrected
import LeanProject.AlgebraicProof.CaseWeights
import LeanProject.AlgebraicProof.QuarticConsequences

/-!
# Section 4.4: the constructive quartic moment repair

This entry point proves the quartic repair, including the four fan fields,
the alternating closer, the stronger zero-sum right inverse and all seven
reference cases. All moments below are the actual Lebesgue integrals.
-/
namespace LeanProject
open Quartic Algebraic

theorem section4_4_fan_edges (i : Fin 4) :
    HasZeroAllEdgeTraces bodyCapPatch (bodyPhi i) := bodyPhi_all_edge_traces i

theorem section4_4_fan_moments (i : Fin 4) (K : Fin 8) :
    moments bodyCapPatch (bodyPhi i) K = bodyFanMomentData i K / 360 :=
  bodyPhi_moments i K

theorem section4_4_closer_edges : HasZeroAllEdgeTraces bodyCapPatch bodyWChi :=
  bodyWChi_all_edge_traces

theorem section4_4_closer_moments (K : Fin 8) :
    moments bodyCapPatch bodyWChi K = bodyWChiMomentData K := bodyWChi_moments K

/-- Every zero-sum six-vector is repaired, with zero moments on both cap cells. -/
theorem section4_4_zero_sum_repair : BodyDiagonalMomentRepairStatement :=
  bodyDiagonalMomentRepair

/-- The actual chosen repair preserves every edge trace and matches all lift moments. -/
theorem section4_4_explicit (c : ReferenceGeometry) :
    IsQuarticRepair (referencePatch c) (referenceCompatibility c)
      (referenceLift c) (referenceRepair c) := referenceRepair_spec c

theorem section4_4 (c : ReferenceGeometry) :
    QuarticLiftRepairStatement (referencePatch c) (referenceCompatibility c) :=
  ⟨referenceLift c, referenceRepair c, referenceLift_spec c, section4_4_explicit c⟩

theorem section4_4_corrected_body (g : BodyData) :
    IsAdmissibleQuarticField bodyCapPatch (bodyCorrected g) ∧
    HasTargetTrace bodyCapPatch (bodyCorrected g) g ∧
    HasZeroOtherEdgeTraces bodyCapPatch (bodyCorrected g) ∧
    moments bodyCapPatch (bodyCorrected g) = 0 := bodyCorrected_properties g

/-- The corrected lift U=L-R has the required edge traces and zero moments in all seven cases. -/
theorem section4_4_corrected (c : ReferenceGeometry) (g : EdgeData (referenceCompatibility c)) :
    IsAdmissibleQuarticField (referencePatch c)
      (correctedLift (referenceLift c) (referenceRepair c) g) ∧
    HasTargetTrace (referencePatch c) (correctedLift (referenceLift c) (referenceRepair c) g) g ∧
    HasZeroOtherEdgeTraces (referencePatch c) (correctedLift (referenceLift c) (referenceRepair c) g) ∧
    moments (referencePatch c) (correctedLift (referenceLift c) (referenceRepair c) g) = 0 :=
  corrected_quartic_properties (referenceWeight c) (referenceLift_spec c) (referenceRepair_spec c) g

#print axioms section4_4
#print axioms section4_4_zero_sum_repair
#print axioms section4_4_corrected_body
#print axioms section4_4_corrected
end LeanProject
