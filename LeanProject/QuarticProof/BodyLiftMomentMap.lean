import LeanProject.QuarticProof.BodyLiftMomentSum

noncomputable section
namespace LeanProject.Quartic

def bodyLiftSixMoments : BodyData →ₗ[ℝ] (Fin 6 → ℝ) :=
  LinearMap.pi (fun j : Fin 6 =>
    (LinearMap.proj (Fin.castLE (by decide : 6 ≤ 8) j)).comp
      ((momentsLinearMap bodyCapPatch).comp bodyLift))

def bodyLiftZeroSumMoments : BodyData →ₗ[ℝ] ZeroSumSixMoments :=
  bodyLiftSixMoments.codRestrict ZeroSumSixMoments bodyLift_moments_zero_sum

/-- The paper's repair R = moment-repair composed with M ∘ L. -/
def bodyRepair : BodyData →ₗ[ℝ] Field 8 :=
  bodyMomentRepair.comp bodyLiftZeroSumMoments

theorem bodyRepair_moments (g : BodyData) :
    moments bodyCapPatch (bodyRepair g) = moments bodyCapPatch (bodyLift g) :=
  funext (Fin.cases (bodyMomentRepair_moments_target (bodyLiftZeroSumMoments g) 0)
    (Fin.cases (bodyMomentRepair_moments_target (bodyLiftZeroSumMoments g) 1)
      (Fin.cases (bodyMomentRepair_moments_target (bodyLiftZeroSumMoments g) 2)
        (Fin.cases (bodyMomentRepair_moments_target (bodyLiftZeroSumMoments g) 3)
          (Fin.cases (bodyMomentRepair_moments_target (bodyLiftZeroSumMoments g) 4)
            (Fin.cases (bodyMomentRepair_moments_target (bodyLiftZeroSumMoments g) 5)
              (Fin.cases
                ((bodyMomentRepair_moments_cap (bodyLiftZeroSumMoments g)).1.trans
                  (bodyLift_moments_cap g).1.symm)
                (Fin.cases
                  ((bodyMomentRepair_moments_cap (bodyLiftZeroSumMoments g)).2.trans
                    (bodyLift_moments_cap g).2.symm)
                  (fun i => Fin.elim0 i)))))))))

#print axioms bodyRepair_moments
end LeanProject.Quartic
