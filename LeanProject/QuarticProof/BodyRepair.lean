import LeanProject.QuarticProof.BodyAdmissibility
import LeanProject.QuarticProof.BodyEdgeTraces
import LeanProject.QuarticProof.BodyMomentsW
import LeanProject.QuarticProof.BodyRepairCoefficients

noncomputable section
open scoped BigOperators
namespace LeanProject.Quartic

theorem bodyMomentRepair_all_edge_traces (z : ZeroSumSixMoments) :
    HasZeroAllEdgeTraces bodyCapPatch (bodyMomentRepair z) := by
  simp only [bodyMomentRepair, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply]
  exact (allEdgeZeroSubmodule bodyCapPatch).add_mem
    ((allEdgeZeroSubmodule bodyCapPatch).sum_mem (fun i _ =>
      (allEdgeZeroSubmodule bodyCapPatch).smul_mem _ (bodyPhi_all_edge_traces i)))
    ((allEdgeZeroSubmodule bodyCapPatch).smul_mem _ bodyWChi_all_edge_traces)

theorem body_fan_moment_data_target : ∀ i : Fin 4, ∀ j : Fin 6,
    bodyFanMomentData i (Fin.castLE (by decide : 6 ≤ 8) j) =
      bodyFanMomentCoefficients i j := by
  norm_num [Fin.forall_fin_succ, bodyFanMomentData, bodyFanMomentCoefficients,
    Fin.castLE, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

theorem body_chi_moment_data_target : ∀ j : Fin 6,
    bodyWChiMomentData (Fin.castLE (by decide : 6 ≤ 8) j) = bodyChi j := by
  norm_num [Fin.forall_fin_succ, bodyWChiMomentData, bodyChi,
    Fin.castLE, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

theorem body_moments_sum_apply {n m : ℕ} (P : Patch n m) {α : Type*}
    (s : Finset α) (f : α → Field n) (K : Fin n) :
    moments P (∑ i ∈ s, f i) K = ∑ i ∈ s, moments P (f i) K := by
  simpa only [Finset.sum_apply] using congrFun (map_sum (momentsLinearMap P) f s) K

theorem bodyMomentRepair_moments_target (z : ZeroSumSixMoments) (j : Fin 6) :
    moments bodyCapPatch (bodyMomentRepair z) (Fin.castLE (by decide : 6 ≤ 8) j) =
      (z : Fin 6 → ℝ) j := by
  have h := bodyRepairCoefficient_reconstruct z j
  simp only [bodyMomentRepair, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, moments_add_apply, body_moments_sum_apply,
    moments_smul_apply, bodyPhi_moments, bodyWChi_moments,
    body_fan_moment_data_target, body_chi_moment_data_target]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  linarith

theorem bodyMomentRepair_moments_cap (z : ZeroSumSixMoments) :
    moments bodyCapPatch (bodyMomentRepair z) 6 = 0 ∧
    moments bodyCapPatch (bodyMomentRepair z) 7 = 0 := by
  norm_num [bodyMomentRepair, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, moments_add_apply, body_moments_sum_apply,
    moments_smul_apply, bodyPhi_moments, bodyWChi_moments,
    bodyFanMomentData, bodyWChiMomentData, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

#print axioms bodyMomentRepair_all_edge_traces
#print axioms bodyMomentRepair_moments_target
#print axioms bodyMomentRepair_moments_cap

end LeanProject.Quartic






