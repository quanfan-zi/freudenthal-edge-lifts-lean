import LeanProject.QuarticProof.InteriorFaceGeometry
import LeanProject.QuarticProof.InteriorFaceContinuity

noncomputable section
open MvPolynomial
namespace LeanProject.Quartic.InteriorFace

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def faceStrictRegion : Set Point :=
  {x | 0 < x 1 ∧ 0 < x 2 ∧ x 0 < x 1 ∧ x 0 < x 2 ∧
    x 1 < 1 ∧ x 2 < 1 ∧ x 1 < 1+x 0 ∧ x 2 < 1+x 0}

theorem isOpen_faceStrictRegion : IsOpen faceStrictRegion :=
  (isOpen_lt continuous_const (continuous_apply 1)).inter
    ((isOpen_lt continuous_const (continuous_apply 2)).inter
      ((isOpen_lt (continuous_apply 0) (continuous_apply 1)).inter
        ((isOpen_lt (continuous_apply 0) (continuous_apply 2)).inter
          ((isOpen_lt (continuous_apply 1) continuous_const).inter
            ((isOpen_lt (continuous_apply 2) continuous_const).inter
              ((isOpen_lt (continuous_apply 1) (continuous_const.add (continuous_apply 0))).inter
                (isOpen_lt (continuous_apply 2)
                  (continuous_const.add (continuous_apply 0)))))))))

theorem faceStrict_subset_region : faceStrictRegion ⊆ region facePatch := by
  intro x h
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  let K : Fin 4 := if x 0 ≤ 0 then (if x 1 ≤ x 2 then 1 else 0)
    else (if x 1 ≤ x 2 then 2 else 3)
  refine Set.mem_iUnion.mpr ⟨K, (face_cell_iff_local_nonneg K x).2 ?_⟩
  dsimp only [K]
  split_ifs <;> intro i <;> fin_cases i
  all_goals norm_num [faceLocalLambda_eq_data, Boundary.affinePolynomial_eval, faceLocalData,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  all_goals linarith

theorem faceStrict_subset_interior : faceStrictRegion ⊆ interior (region facePatch) :=
  interior_maximal faceStrict_subset_region isOpen_faceStrictRegion

theorem facePositive_endpoints_strict (K : Fin 4) (x : Point)
    (hx : x ∈ cell facePatch K)
    (hA : 0 < MvPolynomial.eval x (faceLambda K 0))
    (hB : 0 < MvPolynomial.eval x (faceLambda K 1)) : x ∈ faceStrictRegion := by
  have h0 := face_local_eval_nonneg K 0 x hx
  have h1 := face_local_eval_nonneg K 1 x hx
  have h2 := face_local_eval_nonneg K 2 x hx
  have h3 := face_local_eval_nonneg K 3 x hx
  clear hx
  fin_cases K
  all_goals norm_num [faceLocalLambda_eq_data, Boundary.affinePolynomial_eval,
    faceLocalData, faceLambda, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]
      at h0 h1 h2 h3 hA hB
  all_goals refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals linarith

theorem faceLocalLambda_first (K : Fin 4) : faceLocalLambda K 0 = faceLambda K 0 := by
  fin_cases K <;> rfl
theorem faceLocalLambda_second (K : Fin 4) : faceLocalLambda K 1 = faceLambda K 1 := by
  fin_cases K <;> rfl

theorem face_frontier_factor (K : Fin 4) (x : Point)
    (hx : x ∈ cell facePatch K) (hf : x ∈ frontier (region facePatch)) :
    MvPolynomial.eval x (faceLambda K 0) = 0 ∨
      MvPolynomial.eval x (faceLambda K 1) = 0 := by
  have hA : 0 ≤ MvPolynomial.eval x (faceLambda K 0) := by
    simpa only [faceLocalLambda_first] using face_local_eval_nonneg K 0 x hx
  have hB : 0 ≤ MvPolynomial.eval x (faceLambda K 1) := by
    simpa only [faceLocalLambda_second] using face_local_eval_nonneg K 1 x hx
  by_contra h
  push Not at h
  exact hf.2 (faceStrict_subset_interior (facePositive_endpoints_strict K x hx
    (lt_of_le_of_ne hA (Ne.symm h.1)) (lt_of_le_of_ne hB (Ne.symm h.2))))

theorem faceEndpointA_outer_zero (i : Fin 4) :
    VanishesOnOuterBoundary facePatch (faceEndpointA i) := by
  intro K x hx hf
  rcases face_frontier_factor K x hx hf with h | h
  all_goals simp [faceEndpointA, Boundary.faceField_value, h]

theorem faceEndpointB_outer_zero (i : Fin 4) :
    VanishesOnOuterBoundary facePatch (faceEndpointB i) := by
  intro K x hx hf
  rcases face_frontier_factor K x hx hf with h | h
  all_goals simp [faceEndpointB, Boundary.faceField_value, h]

theorem faceEndpointA_admissible (i : Fin 4) :
    IsAdmissibleQuarticField facePatch (faceEndpointA i) :=
  ⟨faceEndpointA_degree i, faceEndpointA_agrees i, faceEndpointA_outer_zero i⟩

theorem faceEndpointB_admissible (i : Fin 4) :
    IsAdmissibleQuarticField facePatch (faceEndpointB i) :=
  ⟨faceEndpointB_degree i, faceEndpointB_agrees i, faceEndpointB_outer_zero i⟩

#print axioms faceStrict_subset_region
#print axioms faceEndpointA_admissible
#print axioms faceEndpointB_admissible

end LeanProject.Quartic.InteriorFace
