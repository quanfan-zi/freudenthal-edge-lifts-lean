import LeanProject.QuarticProof.BodyFields

noncomputable section

open scoped BigOperators

namespace LeanProject.Quartic

abbrev BodyCompatibility := (⊤ : Submodule ℝ (Fin 6 → ℝ))
abbrev BodyData := EdgeData BodyCompatibility

def bodyCoefficientA (i : Fin 6) : BodyData →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (BodyCompatibility.subtype.comp
    (LinearMap.fst ℝ BodyCompatibility BodyCompatibility))

def bodyCoefficientB (i : Fin 6) : BodyData →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (BodyCompatibility.subtype.comp
    (LinearMap.snd ℝ BodyCompatibility BodyCompatibility))

/-- The preliminary lift as an actual linear map. -/
def bodyLift : BodyData →ₗ[ℝ] Field 8 :=
  ∑ i : Fin 6,
    ((bodyCoefficientA i).smulRight (bodyEndpointA i) +
      (bodyCoefficientB i).smulRight (bodyEndpointB i))

def bodyChi : Fin 6 → ℝ := ![1,-1,1,-1,1,-1]

def bodyMomentCoordinate (i : Fin 6) : ZeroSumSixMoments →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp ZeroSumSixMoments.subtype

def bodyAlpha : ZeroSumSixMoments →ₗ[ℝ] ℝ :=
  ∑ i : Fin 6, (bodyChi i / 6) • bodyMomentCoordinate i

def bodyCenteredMoment (i : Fin 6) : ZeroSumSixMoments →ₗ[ℝ] ℝ :=
  bodyMomentCoordinate i - bodyChi i • bodyAlpha

/-- 360 times the inverse of the first four columns of the fan moment matrix. -/
def bodyRepairCoefficientMatrix : Fin 4 → Fin 4 → ℝ :=
  ![![-120,-120,120,120], ![-240,-240,-120,-120],
    ![240,-120,120,-240], ![120,120,240,-120]]

def bodyRepairCoefficient (i : Fin 4) : ZeroSumSixMoments →ₗ[ℝ] ℝ :=
  ∑ j : Fin 4, bodyRepairCoefficientMatrix i j •
    bodyCenteredMoment (Fin.castLE (by decide : 4 ≤ 6) j)

/-- Explicit moment-only quartic repair, including the alternating cap field. -/
def bodyMomentRepair : ZeroSumSixMoments →ₗ[ℝ] Field 8 :=
  (∑ i : Fin 4, (bodyRepairCoefficient i).smulRight (bodyPhi i)) +
    bodyAlpha.smulRight bodyWChi

theorem bodyLift_apply (g : BodyData) : bodyLift g = bodyPreliminary g := by
  simp [bodyLift, bodyPreliminary, bodyCoefficientA, bodyCoefficientB]

#print axioms bodyLift_apply

end LeanProject.Quartic
