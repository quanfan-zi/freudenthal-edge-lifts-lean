import LeanProject.QuarticProof.InteriorFaceGeometry

noncomputable section
open MvPolynomial
namespace LeanProject.Quartic.InteriorFace

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem faceLambda_agrees : CoordinatesAgree facePatch faceLambda := by
  intro K L a x hx hy
  have hK0 := face_local_eval_nonneg K 0 x hx
  have hK1 := face_local_eval_nonneg K 1 x hx
  have hK2 := face_local_eval_nonneg K 2 x hx
  have hK3 := face_local_eval_nonneg K 3 x hx
  have hL0 := face_local_eval_nonneg L 0 x hy
  have hL1 := face_local_eval_nonneg L 1 x hy
  have hL2 := face_local_eval_nonneg L 2 x hy
  have hL3 := face_local_eval_nonneg L 3 x hy
  clear hx hy
  fin_cases K <;> fin_cases L <;> fin_cases a
  all_goals norm_num [faceLocalLambda_eq_data, Boundary.affinePolynomial_eval,
    faceLocalData, faceLambda, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, body_cons_val_five, Matrix.head_cons, Matrix.tail_cons] at *
  all_goals linarith

theorem faceEndpointA_agrees (i : Fin 4) :
    AgreesOnIntersections facePatch (faceEndpointA i) :=
  faceField_agrees_of_coordinates facePatch faceLambda faceLambda_agrees _ _ _ _

theorem faceEndpointB_agrees (i : Fin 4) :
    AgreesOnIntersections facePatch (faceEndpointB i) :=
  faceField_agrees_of_coordinates facePatch faceLambda faceLambda_agrees _ _ _ _

#print axioms faceLambda_agrees

end LeanProject.Quartic.InteriorFace
