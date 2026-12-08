import LeanProject.QuarticProof.RidgeMomentData
import LeanProject.QuarticProof.BodyGlobalCoordinates

noncomputable section
namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem ridgeMomentField_support (i : Fin 4) :
    SupportedOnPreliminaryPatch ridgeSourcePatch (ridgeMomentField i) := by
  intro K h
  fin_cases i <;> fin_cases K
  all_goals norm_num [ridgeSourcePatch, Fin.ext_iff, -Fin.val_eq_zero_iff] at h
  all_goals funext j
  all_goals simp [ridgeMomentField, ridgeSourceVstar, ridgeSourceCommonA,
    ridgeSourceEndpointB0, ridgeSourceEndpointB1, bodyFaceA, faceField,
    bodyLambda_expanded, bodyLambdaExpanded, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, body_cons_val_five, body_cons_val_six, body_cons_val_seven,
    Matrix.head_cons, Matrix.tail_cons]

theorem ridgeSourceLift_support
    (g : EdgeData (⊤ : Submodule ℝ (Fin 2 → ℝ))) :
    SupportedOnPreliminaryPatch ridgeSourcePatch (ridgeSourceLift g) := by
  intro K h
  have hV : ridgeSourceVstar K = 0 := ridgeMomentField_support 0 K h
  have hA : ridgeSourceCommonA K = 0 := ridgeMomentField_support 1 K h
  have hB0 : ridgeSourceEndpointB0 K = 0 := ridgeMomentField_support 2 K h
  have hB1 : ridgeSourceEndpointB1 K = 0 := ridgeMomentField_support 3 K h
  simp [ridgeSourceLift, Pi.add_apply, Pi.smul_apply, hV, hA, hB0, hB1]

#print axioms ridgeMomentField_support
#print axioms ridgeSourceLift_support

end LeanProject.Quartic.Boundary
