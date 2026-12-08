import LeanProject.QuarticProof.BoundaryCoordinateSupport
import LeanProject.QuarticProof.BoundaryCoordinateContinuity
import LeanProject.QuarticProof.FieldBoundary

noncomputable section

namespace LeanProject.Quartic.Boundary

theorem coordinate_boundary_face_zero (f K : Fin 6) (x : Point)
    (hx : x ∈ cell boundaryCoordinatePatch K)
    (hf : x ∈ frontier (region boundaryCoordinatePatch)) :
    MvPolynomial.eval x (coordinateLambda K (coordinateInteriorFaces f 0)) = 0 ∨
      MvPolynomial.eval x (coordinateLambda K (coordinateInteriorFaces f 1)) = 0 ∨
      MvPolynomial.eval x (coordinateLambda K (coordinateInteriorFaces f 2)) = 0 :=
  Classical.byContradiction fun hn =>
    coordinate_frontier_not_open x hf
      (coordinate_face_inside_of_nonneg f K x
        (fun i => coordinate_local_eval_nonneg K i x hx)
        (lt_of_le_of_ne (coordinate_global_eval_nonneg K _ x hx)
          (Ne.symm fun ha => hn (Or.inl ha)))
        (lt_of_le_of_ne (coordinate_global_eval_nonneg K _ x hx)
          (Ne.symm fun hb => hn (Or.inr (Or.inl hb))))
        (lt_of_le_of_ne (coordinate_global_eval_nonneg K _ x hx)
          (Ne.symm fun hc => hn (Or.inr (Or.inr hc)))))

theorem coordinate_faceField_boundary (f : Fin 6) (a b c : Fin 8) (d : Point)
    (ha : coordinateInteriorFaces f 0 = a ∨ coordinateInteriorFaces f 0 = b ∨
      coordinateInteriorFaces f 0 = c)
    (hb : coordinateInteriorFaces f 1 = a ∨ coordinateInteriorFaces f 1 = b ∨
      coordinateInteriorFaces f 1 = c)
    (hc : coordinateInteriorFaces f 2 = a ∨ coordinateInteriorFaces f 2 = b ∨
      coordinateInteriorFaces f 2 = c) :
    VanishesOnOuterBoundary boundaryCoordinatePatch (faceField coordinateLambda a b c d) :=
  fun K x hx hf =>
    let q := fun i => MvPolynomial.eval x (coordinateLambda K i)
    let hz := (coordinate_boundary_face_zero f K x hx hf).elim
      (fun h => coordinate_zero_of_three q _ a b c h ha)
      (fun h => h.elim (fun h => coordinate_zero_of_three q _ a b c h hb)
        (fun h => coordinate_zero_of_three q _ a b c h hc))
    (faceField_value coordinateLambda a b c d K x).trans
      ((congrArg (fun r : ℝ => r • d) (scalar_face_zero (q a) (q b) (q c) hz)).trans
        (zero_smul ℝ d))

theorem coordinate_faceField_admissible (f : Fin 6) (a b c : Fin 8) (d : Point)
    (ha : coordinateInteriorFaces f 0 = a ∨ coordinateInteriorFaces f 0 = b ∨
      coordinateInteriorFaces f 0 = c)
    (hb : coordinateInteriorFaces f 1 = a ∨ coordinateInteriorFaces f 1 = b ∨
      coordinateInteriorFaces f 1 = c)
    (hc : coordinateInteriorFaces f 2 = a ∨ coordinateInteriorFaces f 2 = b ∨
      coordinateInteriorFaces f 2 = c) :
    IsAdmissibleQuarticField boundaryCoordinatePatch (faceField coordinateLambda a b c d) :=
  ⟨faceField_degree coordinateLambda coordinateLambda_degree a b c d,
    coordinate_faceField_agrees a b c d, coordinate_faceField_boundary f a b c d ha hb hc⟩

theorem coordinateFaceA3_admissible (d : Point) :
    IsAdmissibleQuarticField boundaryCoordinatePatch (coordinateFaceA 3 d) :=
  coordinate_faceField_admissible 0 0 1 3 d
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))

theorem coordinateFaceB3_admissible (d : Point) :
    IsAdmissibleQuarticField boundaryCoordinatePatch (coordinateFaceB 3 d) :=
  coordinate_faceField_admissible 0 1 0 3 d
    (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))

theorem coordinateFaceA4_admissible (d : Point) :
    IsAdmissibleQuarticField boundaryCoordinatePatch (coordinateFaceA 4 d) :=
  coordinate_faceField_admissible 1 0 1 4 d
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))

theorem coordinateFaceB4_admissible (d : Point) :
    IsAdmissibleQuarticField boundaryCoordinatePatch (coordinateFaceB 4 d) :=
  coordinate_faceField_admissible 1 1 0 4 d
    (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))

theorem coordinatePhi320_admissible (d : Point) :
    IsAdmissibleQuarticField boundaryCoordinatePatch (faceField coordinateLambda 3 2 0 d) :=
  coordinate_faceField_admissible 2 3 2 0 d
    (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl)

theorem coordinatePhi034_admissible (d : Point) :
    IsAdmissibleQuarticField boundaryCoordinatePatch (faceField coordinateLambda 0 3 4 d) :=
  coordinate_faceField_admissible 3 0 3 4 d
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))

theorem coordinatePhi063_admissible (d : Point) :
    IsAdmissibleQuarticField boundaryCoordinatePatch (faceField coordinateLambda 0 6 3 d) :=
  coordinate_faceField_admissible 4 0 6 3 d
    (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))

theorem coordinatePhi321_admissible (d : Point) :
    IsAdmissibleQuarticField boundaryCoordinatePatch (faceField coordinateLambda 3 2 1 d) :=
  coordinate_faceField_admissible 5 3 2 1 d
    (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl)

theorem coordinatePhi301_admissible (d : Point) :
    IsAdmissibleQuarticField boundaryCoordinatePatch (faceField coordinateLambda 3 0 1 d) :=
  coordinate_faceField_admissible 0 3 0 1 d
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl)

theorem coordinatePhi123_admissible (d : Point) :
    IsAdmissibleQuarticField boundaryCoordinatePatch (faceField coordinateLambda 1 2 3 d) :=
  coordinate_faceField_admissible 5 1 2 3 d
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))

#print axioms coordinate_faceField_admissible

end LeanProject.Quartic.Boundary
