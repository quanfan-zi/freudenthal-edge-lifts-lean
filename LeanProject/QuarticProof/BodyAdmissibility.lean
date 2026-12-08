import LeanProject.QuarticProof.BodyContinuity
import LeanProject.QuarticProof.BodyBoundary
import LeanProject.QuarticProof.BodyDegrees
import LeanProject.QuarticProof.FieldBoundary

noncomputable section
open scoped BigOperators
namespace LeanProject.Quartic
open Boundary

theorem bodyFaceField_admissible (a b c : Fin 9) (d : Point)
    (hu : 0 = a ∨ 0 = b ∨ 0 = c) (hw : 1 = a ∨ 1 = b ∨ 1 = c) :
    IsAdmissibleQuarticField bodyCapPatch (faceField bodyLambda a b c d) :=
  ⟨bodyFaceField_degree a b c d,
    faceField_agrees_of_coordinates bodyCapPatch bodyLambda bodyLambda_eval_agrees a b c d,
    faceField_outer_zero_of_pair bodyCapPatch bodyLambda 0 1 a b c d
      body_boundary_AB_zero hu hw⟩

theorem bodyCapFaceField_admissible (a b c : Fin 9) (d : Point)
    (hu : 6 = a ∨ 6 = b ∨ 6 = c) (hw : 1 = a ∨ 1 = b ∨ 1 = c) :
    IsAdmissibleQuarticField bodyCapPatch (faceField bodyLambda a b c d) :=
  ⟨bodyFaceField_degree a b c d,
    faceField_agrees_of_coordinates bodyCapPatch bodyLambda bodyLambda_eval_agrees a b c d,
    faceField_outer_zero_of_pair bodyCapPatch bodyLambda 6 1 a b c d
      body_boundary_CB_zero hu hw⟩

theorem bodyFaceA_admissible (i : Fin 6) (d : Point) :
    IsAdmissibleQuarticField bodyCapPatch (bodyFaceA i d) :=
  bodyFaceField_admissible _ _ _ d (Or.inl rfl) (Or.inr (Or.inl rfl))

theorem bodyFaceB_admissible (i : Fin 6) (d : Point) :
    IsAdmissibleQuarticField bodyCapPatch (bodyFaceB i d) :=
  bodyFaceField_admissible _ _ _ d (Or.inr (Or.inl rfl)) (Or.inl rfl)

theorem bodyEndpointA_admissible :
    ∀ i : Fin 6, IsAdmissibleQuarticField bodyCapPatch (bodyEndpointA i) := by
  intro i
  fin_cases i <;>
    simp only [bodyEndpointA, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]
  all_goals first
    | exact bodyFaceA_admissible _ _
    | exact admissible_sub bodyCapPatch (bodyFaceA_admissible _ _) (bodyFaceA_admissible _ _)

theorem bodyEndpointB_admissible :
    ∀ i : Fin 6, IsAdmissibleQuarticField bodyCapPatch (bodyEndpointB i) := by
  intro i
  fin_cases i <;>
    simp only [bodyEndpointB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]
  all_goals exact admissible_neg bodyCapPatch (bodyFaceB_admissible _ _)

theorem bodyPhi_admissible :
    ∀ i : Fin 4, IsAdmissibleQuarticField bodyCapPatch (bodyPhi i) :=
  Fin.cases
    (admissible_add bodyCapPatch
      (admissible_sub bodyCapPatch
        (admissible_neg bodyCapPatch (bodyFaceB_admissible 4 dirY))
        (bodyFaceB_admissible 2 dirZ)) (bodyFaceB_admissible 3 dirX))
    (Fin.cases
      (admissible_add bodyCapPatch
        (admissible_sub bodyCapPatch
          (admissible_neg bodyCapPatch (bodyFaceB_admissible 0 dirZ))
          (bodyFaceB_admissible 4 dirX)) (bodyFaceB_admissible 5 dirY))
      (Fin.cases
        (admissible_sub bodyCapPatch
          (admissible_add bodyCapPatch (bodyFaceA_admissible 1 dirY)
            (bodyFaceA_admissible 5 dirZ)) (bodyFaceA_admissible 0 dirX))
        (Fin.cases
          (admissible_sub bodyCapPatch
            (admissible_add bodyCapPatch (bodyFaceA_admissible 3 dirZ)
              (bodyFaceA_admissible 1 dirX)) (bodyFaceA_admissible 2 dirY))
          (fun i => Fin.elim0 i))))

theorem bodyCapEdgeField_admissible (d : Point) :
    IsAdmissibleQuarticField bodyCapPatch (edgeField bodyLambda 6 1 d) :=
  ⟨bodyEdgeField_degree 6 1 d,
    edgeField_agrees_of_coordinates bodyCapPatch bodyLambda bodyLambda_eval_agrees 6 1 d,
    edgeField_outer_zero_of_pair bodyCapPatch bodyLambda 6 1 d body_boundary_CB_zero⟩

theorem bodyW_admissible : IsAdmissibleQuarticField bodyCapPatch bodyW := by
  unfold bodyW
  apply admissible_sub bodyCapPatch
  · apply admissible_add bodyCapPatch
    · apply admissible_sub bodyCapPatch
      · apply admissible_sub bodyCapPatch
        · apply admissible_sub bodyCapPatch
          · exact admissible_add bodyCapPatch
              (admissible_add bodyCapPatch (bodyCapEdgeField_admissible dirX)
                (admissible_smul bodyCapPatch (bodyFaceB_admissible 2 dirZ) 2))
              (admissible_smul bodyCapPatch (bodyFaceB_admissible 3 dirZ) 2)
          · exact admissible_smul bodyCapPatch (bodyFaceB_admissible 0 dirZ) 2
        · exact admissible_smul bodyCapPatch (bodyFaceB_admissible 5 dirZ) 2
      · exact admissible_smul bodyCapPatch
          (bodyCapFaceField_admissible 6 5 1 dirY (Or.inl rfl) (Or.inr (Or.inr rfl))) 2
    · exact admissible_smul bodyCapPatch
        (bodyCapFaceField_admissible 1 6 5 dirZ (Or.inr (Or.inl rfl)) (Or.inl rfl)) 2
  · exact admissible_smul bodyCapPatch
      (bodyCapFaceField_admissible 1 6 7 (dirY + dirZ)
        (Or.inr (Or.inl rfl)) (Or.inl rfl)) 2

theorem bodyWChi_admissible : IsAdmissibleQuarticField bodyCapPatch bodyWChi :=
  admissible_add bodyCapPatch (admissible_smul bodyCapPatch bodyW_admissible (-270))
    (admissible_smul bodyCapPatch
      (admissible_add bodyCapPatch
        (admissible_sub bodyCapPatch
          (admissible_sub bodyCapPatch (bodyPhi_admissible 0) (bodyPhi_admissible 1))
          (bodyPhi_admissible 2)) (bodyPhi_admissible 3)) 180)

theorem bodyLift_admissible (g : BodyData) :
    IsAdmissibleQuarticField bodyCapPatch (bodyLift g) := by
  rw [bodyLift_apply]
  exact admissible_sum bodyCapPatch Finset.univ _ (fun i _ =>
    admissible_add bodyCapPatch
      (admissible_smul bodyCapPatch (bodyEndpointA_admissible i) _)
      (admissible_smul bodyCapPatch (bodyEndpointB_admissible i) _))

theorem bodyMomentRepair_admissible (z : ZeroSumSixMoments) :
    IsAdmissibleQuarticField bodyCapPatch (bodyMomentRepair z) := by
  simp only [bodyMomentRepair, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply]
  exact admissible_add bodyCapPatch
    (admissible_sum bodyCapPatch Finset.univ _ (fun i _ =>
      admissible_smul bodyCapPatch (bodyPhi_admissible i) _))
    (admissible_smul bodyCapPatch bodyWChi_admissible _)

#print axioms bodyLift_admissible
#print axioms bodyMomentRepair_admissible

end LeanProject.Quartic
