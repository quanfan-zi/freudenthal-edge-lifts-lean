import LeanProject.QuarticProof.BodyLiftIdentitiesA
import LeanProject.QuarticProof.BodyLiftIdentitiesB
import LeanProject.QuarticProof.BodyLiftWeights

noncomputable section
namespace LeanProject.Quartic

theorem bodyEndpointA_moments (i : Fin 6) (K : Fin 8) :
    moments bodyCapPatch (bodyEndpointA i) K = bodyLiftAMomentData i K / 360 :=
  (bodyCap_moments_eq_formula (bodyEndpointA i) K).trans
    ((congrArg polynomialMomentFormula (bodyEndpointA_pullback i K)).trans
      (bodyLiftAPullbackData_weight i K))

theorem bodyEndpointB_moments (i : Fin 6) (K : Fin 8) :
    moments bodyCapPatch (bodyEndpointB i) K = bodyLiftBMomentData i K / 360 :=
  (bodyCap_moments_eq_formula (bodyEndpointB i) K).trans
    ((congrArg polynomialMomentFormula (bodyEndpointB_pullback i K)).trans
      (bodyLiftBPullbackData_weight i K))

#print axioms bodyEndpointA_moments
#print axioms bodyEndpointB_moments
end LeanProject.Quartic
