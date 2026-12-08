import LeanProject.QuarticProof.AffineCells
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open MeasureTheory

namespace LeanProject.Quartic

theorem linear_measurePreserving_of_abs_det_one (f : Point →ₗ[ℝ] Point)
    (h : |LinearMap.det f| = 1) : MeasurePreserving f := by
  exact ⟨f.continuous_of_finiteDimensional.measurable,
    by simpa [abs_inv, h] using
      Measure.map_linearMap_addHaar_pi_eq_smul_addHaar (f := f)
        (fun hz => by simpa [hz] using h) (volume : Measure Point)⟩

theorem affine_apply_eq_linear_add (f : Point →ᵃ[ℝ] Point) (x : Point) :
    f x = f.linear x + f 0 := by
  simpa using f.map_vadd (0 : Point) x

theorem affine_measurePreserving_of_abs_det_one (f : Point →ᵃ[ℝ] Point)
    (h : |LinearMap.det f.linear| = 1) : MeasurePreserving f := by
  exact ((measurePreserving_add_right volume (f 0)).comp
    (linear_measurePreserving_of_abs_det_one f.linear h)).congr
      f.continuous_of_finiteDimensional.measurable
      (Filter.Eventually.of_forall fun x => (affine_apply_eq_linear_add f x).symm)

theorem linear_ker_eq_bot_of_det_ne_zero (f : Point →ₗ[ℝ] Point)
    (h : LinearMap.det f ≠ 0) : LinearMap.ker f = ⊥ := by
  simpa only [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not] using h

theorem affine_coe_eq_linear_add (f : Point →ᵃ[ℝ] Point) :
    (f : Point → Point) = (fun y => y + f 0) ∘ f.linear := by
  exact funext (affine_apply_eq_linear_add f)

theorem affine_measurableEmbedding_of_det_ne_zero (f : Point →ᵃ[ℝ] Point)
    (h : LinearMap.det f.linear ≠ 0) : MeasurableEmbedding f := by
  exact (affine_coe_eq_linear_add f).symm ▸
    ((Homeomorph.addRight (f 0)).isClosedEmbedding.comp
      (LinearMap.isClosedEmbedding_of_injective
        (linear_ker_eq_bot_of_det_ne_zero f.linear h))).measurableEmbedding

#print axioms affine_measurePreserving_of_abs_det_one
#print axioms affine_measurableEmbedding_of_det_ne_zero

end LeanProject.Quartic
