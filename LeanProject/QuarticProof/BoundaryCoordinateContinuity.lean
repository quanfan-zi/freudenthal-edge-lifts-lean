import LeanProject.QuarticProof.BoundaryCoordinateGeometry
import LeanProject.QuarticProof.FieldStructure

noncomputable section
open MvPolynomial

namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem coordinateLambda_eval_agrees_of_nonneg (K L : Fin 6) (a : Fin 8) (x : Point)
    (hK : ∀ i, 0 ≤ MvPolynomial.eval x (coordinateLocalLambda K i))
    (hL : ∀ i, 0 ≤ MvPolynomial.eval x (coordinateLocalLambda L i)) :
    MvPolynomial.eval x (coordinateLambda K a) =
      MvPolynomial.eval x (coordinateLambda L a) := by
  rw [coordinateLambda_expanded, coordinateLambda_expanded]
  fin_cases K <;> fin_cases L
  all_goals norm_num [coordinateLocalLambda, affinePolynomial_eval, coordinateLocalData,
    Fin.forall_fin_succ, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at hK hL
  all_goals fin_cases a
  all_goals norm_num [coordinateLambdaExpanded, affinePolynomial_eval,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  all_goals linarith only [hK.1, hK.2.1, hK.2.2.1, hK.2.2.2,
    hL.1, hL.2.1, hL.2.2.1, hL.2.2.2]

theorem coordinateLambda_eval_agrees :
    CoordinatesAgree boundaryCoordinatePatch coordinateLambda :=
  fun K L a x hK hL => coordinateLambda_eval_agrees_of_nonneg K L a x
    (fun i => coordinate_local_eval_nonneg K i x hK)
    (fun i => coordinate_local_eval_nonneg L i x hL)

theorem coordinate_faceField_agrees (a b c : Fin 8) (d : Point) :
    AgreesOnIntersections boundaryCoordinatePatch (faceField coordinateLambda a b c d) :=
  faceField_agrees_of_coordinates boundaryCoordinatePatch coordinateLambda
    coordinateLambda_eval_agrees a b c d

theorem coordinate_edgeField_agrees (a b : Fin 8) (d : Point) :
    AgreesOnIntersections boundaryCoordinatePatch (edgeField coordinateLambda a b d) :=
  edgeField_agrees_of_coordinates boundaryCoordinatePatch coordinateLambda
    coordinateLambda_eval_agrees a b d

#print axioms coordinateLambda_eval_agrees

end LeanProject.Quartic.Boundary
