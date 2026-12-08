import LeanProject.QuarticProof.BoundaryRidgeMoments
import LeanProject.QuarticProof.BodyRepair

noncomputable section
open scoped BigOperators
namespace LeanProject.Quartic.Boundary

abbrev RidgeData := EdgeData (⊤ : Submodule ℝ (Fin 2 → ℝ))

def ridgeRawMoments : RidgeData →ₗ[ℝ] (Fin 6 → ℝ) :=
  (1 / 360 : ℝ) • LinearMap.pi
    ![0, -(ridgeCoefficientA 0 - ridgeCoefficientA 1 + ridgeCoefficientB 0 - ridgeCoefficientB 1),
      ridgeCoefficientB 0 - ridgeCoefficientB 1,
      ridgeCoefficientA 0 - ridgeCoefficientA 1, 0, 0]

theorem ridgeRawMoments_zero_sum (g : RidgeData) : ridgeRawMoments g ∈ ZeroSumSixMoments := by
  change totalSixMoment (ridgeRawMoments g) = 0
  simp [ridgeRawMoments, totalSixMoment, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  ring

def ridgeMomentMap : RidgeData →ₗ[ℝ] ZeroSumSixMoments where
  toFun g := ⟨ridgeRawMoments g, ridgeRawMoments_zero_sum g⟩
  map_add' g h := Subtype.ext (map_add ridgeRawMoments g h)
  map_smul' c g := Subtype.ext (map_smul ridgeRawMoments c g)

def ridgeSourceRepair : RidgeData →ₗ[ℝ] Field 8 := bodyMomentRepair.comp ridgeMomentMap

theorem ridgeSourceLift_admissible (g : RidgeData) :
    IsAdmissibleQuarticField ridgeSourcePatch (ridgeSourceLift g) := by
  change IsAdmissibleQuarticField bodyCapPatch (ridgeSourceLift g)
  simp only [ridgeSourceLift, LinearMap.add_apply, LinearMap.smulRight_apply]
  exact admissible_add bodyCapPatch
    (admissible_add bodyCapPatch
      (admissible_add bodyCapPatch
        (admissible_smul bodyCapPatch ridgeSourceVstar_body_admissible _)
        (admissible_smul bodyCapPatch ridgeSourceCommonA_body_admissible _))
      (admissible_smul bodyCapPatch ridgeSourceEndpointB0_body_admissible _))
    (admissible_smul bodyCapPatch ridgeSourceEndpointB1_body_admissible _)

theorem ridgeSourceLift_moments_target (g : RidgeData) (j : Fin 6) :
    moments ridgeSourcePatch (ridgeSourceLift g) (Fin.castLE (by decide : 6 ≤ 8) j) =
      ridgeRawMoments g j := by
  fin_cases j
  all_goals norm_num [ridgeSourceLift, LinearMap.add_apply, LinearMap.smulRight_apply,
    moments_add_apply, moments_smul_apply, ridgeSourceVstar_moments,
    ridgeSourceCommonA_moments, ridgeSourceEndpointB0_moments,
    ridgeSourceEndpointB1_moments, ridgeSourceMomentData, ridgeRawMoments,
    Fin.castLE, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

theorem ridgeSourceLift_moments_cap (g : RidgeData) :
    moments ridgeSourcePatch (ridgeSourceLift g) 6 = 0 ∧
      moments ridgeSourcePatch (ridgeSourceLift g) 7 = 0 := by
  norm_num [ridgeSourceLift, LinearMap.add_apply, LinearMap.smulRight_apply,
    moments_add_apply, moments_smul_apply, ridgeSourceVstar_moments,
    ridgeSourceCommonA_moments, ridgeSourceEndpointB0_moments,
    ridgeSourceEndpointB1_moments, ridgeSourceMomentData,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

theorem ridgeSourceRepair_admissible (g : RidgeData) :
    IsAdmissibleQuarticField ridgeSourcePatch (ridgeSourceRepair g) :=
  bodyMomentRepair_admissible (ridgeMomentMap g)

theorem ridgeSourceRepair_all_edges (g : RidgeData) :
    HasZeroAllEdgeTraces ridgeSourcePatch (ridgeSourceRepair g) :=
  bodyMomentRepair_all_edge_traces (ridgeMomentMap g)

theorem ridgeSourceRepair_moments (g : RidgeData) :
    moments ridgeSourcePatch (ridgeSourceRepair g) = moments ridgeSourcePatch (ridgeSourceLift g) := by
  funext K
  by_cases hK : K.val < 6
  · let j : Fin 6 := ⟨K.val, hK⟩
    have hj : Fin.castLE (by decide : 6 ≤ 8) j = K := Fin.ext rfl
    rw [← hj]
    exact (bodyMomentRepair_moments_target (ridgeMomentMap g) j).trans
      (ridgeSourceLift_moments_target g j).symm
  · have hcases : K = 6 ∨ K = 7 := by omega
    rcases hcases with rfl | rfl
    · exact (bodyMomentRepair_moments_cap (ridgeMomentMap g)).1.trans
        (ridgeSourceLift_moments_cap g).1.symm
    · exact (bodyMomentRepair_moments_cap (ridgeMomentMap g)).2.trans
        (ridgeSourceLift_moments_cap g).2.symm

theorem ridgeSourceRepair_isQuarticRepair :
    IsQuarticRepair ridgeSourcePatch ⊤ ridgeSourceLift ridgeSourceRepair :=
  fun g => ⟨ridgeSourceRepair_admissible g, ridgeSourceRepair_all_edges g,
    ridgeSourceRepair_moments g⟩

#print axioms ridgeSourceRepair_isQuarticRepair
end LeanProject.Quartic.Boundary
