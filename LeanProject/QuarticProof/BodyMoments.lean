import LeanProject.QuarticProof.BodyMomentIdentities
import LeanProject.QuarticProof.BodyMomentWeights

noncomputable section
namespace LeanProject.Quartic

/-- The four fan moment rows, for the actual Lebesgue integrals. -/
theorem bodyPhi_moments (i : Fin 4) (K : Fin 8) :
    moments bodyCapPatch (bodyPhi i) K = bodyFanMomentData i K / 360 :=
  (bodyCap_moments_eq_formula (bodyPhi i) K).trans
    ((congrArg polynomialMomentFormula (bodyFan_pullback i K)).trans
      (bodyFanPullbackData_weight i K))

#print axioms bodyPhi_moments

end LeanProject.Quartic
