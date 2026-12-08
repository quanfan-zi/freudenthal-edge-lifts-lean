import LeanProject.QuarticProof.BoundaryCoordinateBoundary

noncomputable section
open MvPolynomial

namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def coordinateInteriorFaces : Fin 6 → Fin 3 → Fin 8 :=
  ![![0,1,3], ![0,1,4], ![0,2,3], ![0,3,4], ![0,3,6], ![1,2,3]]

theorem coordinate_face_inside_of_nonneg (f K : Fin 6) (x : Point)
    (hK : ∀ i, 0 ≤ MvPolynomial.eval x (coordinateLocalLambda K i))
    (ha : 0 < MvPolynomial.eval x (coordinateLambda K (coordinateInteriorFaces f 0)))
    (hb : 0 < MvPolynomial.eval x (coordinateLambda K (coordinateInteriorFaces f 1)))
    (hc : 0 < MvPolynomial.eval x (coordinateLambda K (coordinateInteriorFaces f 2))) :
    x ∈ coordinateOpenPolyhedron := by
  rw [coordinateLambda_expanded] at ha hb hc
  fin_cases K
  all_goals fin_cases f
  all_goals norm_num [coordinateLocalLambda, affinePolynomial_eval, coordinateLocalData,
    Fin.forall_fin_succ, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at hK
  all_goals norm_num [coordinateInteriorFaces, coordinateLambdaExpanded,
    affinePolynomial_eval, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at ha
  all_goals norm_num [coordinateInteriorFaces, coordinateLambdaExpanded,
    affinePolynomial_eval, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at hb
  all_goals norm_num [coordinateInteriorFaces, coordinateLambdaExpanded,
    affinePolynomial_eval, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at hc
  all_goals norm_num [coordinateOpenPolyhedron, coordinateFacets, coordinateAffine_apply,
    Fin.forall_fin_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  all_goals repeat' constructor
  all_goals linarith only [hK.1, hK.2.1, hK.2.2.1, hK.2.2.2, ha, hb, hc]

end LeanProject.Quartic.Boundary
