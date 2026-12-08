import LeanProject.QuarticProof.BodyRepair
import LeanProject.QuarticProof.BodySupport
import LeanProject.QuarticProof.BodyLiftProperties
import LeanProject.QuarticProof.BodyLiftMomentMap

noncomputable section
namespace LeanProject.Quartic

/-- The six-star plus cap repair, proved for actual Cartesian fields and Lebesgue moments. -/
theorem bodyDiagonalMomentRepair : BodyDiagonalMomentRepairStatement :=
  ⟨bodyMomentRepair, fun z =>
    ⟨bodyMomentRepair_admissible z, bodyMomentRepair_all_edge_traces z,
      bodyMomentRepair_moments_target z,
      (bodyMomentRepair_moments_cap z).1, (bodyMomentRepair_moments_cap z).2⟩⟩

/-- The explicit quartic lift and its edge-invisible moment repair on the capped six-star. -/
theorem bodyDiagonalQuartic : BodyDiagonalQuarticStatement :=
  ⟨bodyLift, bodyRepair,
    (fun g => ⟨bodyLift_admissible g, bodyLift_supported g,
      bodyLift_target_trace g, bodyLift_other_edge_trace g⟩),
    (fun g => ⟨bodyMomentRepair_admissible (bodyLiftZeroSumMoments g),
      bodyMomentRepair_all_edge_traces (bodyLiftZeroSumMoments g), bodyRepair_moments g⟩)⟩

#print axioms bodyDiagonalMomentRepair
#print axioms bodyDiagonalQuartic
end LeanProject.Quartic

