import LeanProject.QuarticProof.BodyLiftMoments
import LeanProject.QuarticProof.BodyOperators
import LeanProject.QuarticProof.BodyRepair

noncomputable section
open scoped BigOperators
namespace LeanProject.Quartic

theorem bodyEndpointA_moments_zero_sum : ∀ i : Fin 6,
    (∑ j : Fin 6, moments bodyCapPatch (bodyEndpointA i) (Fin.castLE (by decide : 6 ≤ 8) j)) = 0 := by
  norm_num [Fin.forall_fin_succ, bodyEndpointA_moments, bodyLiftAMomentData,
    Fin.sum_univ_succ, Fin.castLE,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

theorem bodyEndpointB_moments_zero_sum : ∀ i : Fin 6,
    (∑ j : Fin 6, moments bodyCapPatch (bodyEndpointB i) (Fin.castLE (by decide : 6 ≤ 8) j)) = 0 := by
  norm_num [Fin.forall_fin_succ, bodyEndpointB_moments, bodyLiftBMomentData,
    Fin.sum_univ_succ, Fin.castLE,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

theorem bodyLift_moments_zero_sum (g : BodyData) :
    totalSixMoment (fun j : Fin 6 =>
      moments bodyCapPatch (bodyLift g) (Fin.castLE (by decide : 6 ≤ 8) j)) = 0 := by
  simp only [totalSixMoment, LinearMap.sum_apply, LinearMap.proj_apply]
  simp only [bodyLift_apply, bodyPreliminary, body_moments_sum_apply,
    moments_add_apply, moments_smul_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    bodyEndpointA_moments_zero_sum, bodyEndpointB_moments_zero_sum,
    mul_zero, add_zero, Finset.sum_const_zero]

theorem bodyLift_moments_cap (g : BodyData) :
    moments bodyCapPatch (bodyLift g) 6 = 0 ∧ moments bodyCapPatch (bodyLift g) 7 = 0 := by
  norm_num [bodyLift_apply, bodyPreliminary, body_moments_sum_apply,
    moments_add_apply, moments_smul_apply, bodyEndpointA_moments, bodyEndpointB_moments,
    bodyLiftAMomentData, bodyLiftBMomentData, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

#print axioms bodyLift_moments_zero_sum
#print axioms bodyLift_moments_cap

end LeanProject.Quartic




