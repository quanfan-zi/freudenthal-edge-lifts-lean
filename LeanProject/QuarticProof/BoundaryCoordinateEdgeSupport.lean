import LeanProject.QuarticProof.BoundaryCoordinateBoundary
import LeanProject.QuarticProof.FieldBoundary
import LeanProject.QuarticProof.BoundaryCoordinateContinuity

noncomputable section

namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem coordinate_edge_inside_of_nonneg (K : Fin 6) (x : Point)
    (hK : ∀ i, 0 ≤ MvPolynomial.eval x (coordinateLocalLambda K i))
    (ha : 0 < MvPolynomial.eval x (coordinateLambda K 0))
    (hb : 0 < MvPolynomial.eval x (coordinateLambda K 3)) :
    x ∈ coordinateOpenPolyhedron := by
  rw [coordinateLambda_expanded] at ha hb
  fin_cases K
  all_goals norm_num [coordinateOpenPolyhedron, coordinateFacets, coordinateAffine_apply,
    coordinateLocalLambda, affinePolynomial_eval, coordinateLocalData,
    coordinateLambdaExpanded, Fin.forall_fin_succ,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons] at *
  all_goals repeat' constructor
  all_goals linarith only [hK.1, hK.2.1, hK.2.2.1, hK.2.2.2, ha, hb]

theorem coordinate_boundary_edge_zero :
    BoundaryCoordinatePairZero boundaryCoordinatePatch coordinateLambda 0 3 :=
  fun K x hx hf => Classical.byContradiction fun hn =>
    coordinate_frontier_not_open x hf
      (coordinate_edge_inside_of_nonneg K x
        (fun i => coordinate_local_eval_nonneg K i x hx)
        (lt_of_le_of_ne (coordinate_global_eval_nonneg K _ x hx)
          (Ne.symm fun ha => hn (Or.inl ha)))
        (lt_of_le_of_ne (coordinate_global_eval_nonneg K _ x hx)
          (Ne.symm fun hb => hn (Or.inr hb))))

theorem coordinate_edgeField_admissible (d : Point) :
    IsAdmissibleQuarticField boundaryCoordinatePatch (edgeField coordinateLambda 0 3 d) :=
  ⟨edgeField_degree coordinateLambda coordinateLambda_degree 0 3 d,
    coordinate_edgeField_agrees 0 3 d,
    edgeField_outer_zero_of_pair boundaryCoordinatePatch coordinateLambda 0 3 d
      coordinate_boundary_edge_zero⟩

#print axioms coordinate_edgeField_admissible

end LeanProject.Quartic.Boundary
