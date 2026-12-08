import LeanProject.QuarticProof.RidgeMomentIdentities
import LeanProject.QuarticProof.RidgeMomentWeights

noncomputable section
namespace LeanProject.Quartic.Boundary

theorem ridgeMomentField_moments (i : Fin 4) (K : Fin 8) :
    moments ridgeSourcePatch (ridgeMomentField i) K = ridgeSourceMomentData i K / 360 :=
  (bodyCap_moments_eq_formula (ridgeMomentField i) K).trans
    ((congrArg polynomialMomentFormula (ridgeSource_pullback i K)).trans
      (ridgeSourcePullbackData_weight i K))

theorem ridgeSourceVstar_moments (K : Fin 8) :
    moments ridgeSourcePatch ridgeSourceVstar K = ridgeSourceMomentData 0 K / 360 :=
  ridgeMomentField_moments 0 K

theorem ridgeSourceCommonA_moments (K : Fin 8) :
    moments ridgeSourcePatch ridgeSourceCommonA K = ridgeSourceMomentData 1 K / 360 :=
  ridgeMomentField_moments 1 K

theorem ridgeSourceEndpointB0_moments (K : Fin 8) :
    moments ridgeSourcePatch ridgeSourceEndpointB0 K = ridgeSourceMomentData 2 K / 360 :=
  ridgeMomentField_moments 2 K

theorem ridgeSourceEndpointB1_moments (K : Fin 8) :
    moments ridgeSourcePatch ridgeSourceEndpointB1 K = ridgeSourceMomentData 3 K / 360 :=
  ridgeMomentField_moments 3 K

#print axioms ridgeMomentField_moments
end LeanProject.Quartic.Boundary
