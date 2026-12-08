import LeanProject.QuarticLiftRepair
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

open scoped BigOperators
open MvPolynomial

namespace LeanProject.Quartic

/-- A lower bound on affine coordinates extends from vertices to their convex hull. -/
theorem affine_nonneg_on_convexHull (v : Fin 4 → Point)
    (f : Point →ᵃ[ℝ] ℝ) (h : ∀ i, 0 ≤ f (v i)) :
    convexHull ℝ (Set.range v) ⊆ {x | 0 ≤ f x} := by
  exact convexHull_min (Set.range_subset_iff.mpr h) ((convex_Ici 0).affine_preimage f)

def coordinateAffine (c : ℝ) (a : Point) : Point →ᵃ[ℝ] ℝ :=
  ((a 0 • LinearMap.proj 0 + a 1 • LinearMap.proj 1 +
    a 2 • LinearMap.proj 2 : Point →ₗ[ℝ] ℝ).toAffineMap) +
      AffineMap.const ℝ Point c

@[simp] theorem coordinateAffine_apply (c : ℝ) (a x : Point) :
    coordinateAffine c a x = a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + c := by
  rfl

theorem convexCombination_mem (v : Fin 4 → Point) (w : Fin 4 → ℝ) (x : Point)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hx : ∑ i, w i • v i = x) :
    x ∈ convexHull ℝ (Set.range v) := by
  exact mem_convexHull_of_exists_fintype w v hw hs (fun i => Set.mem_range_self i) hx

theorem affine_segmentPoint (f : Point →ᵃ[ℝ] ℝ) (a b : Point) (t : ℝ) :
    f (segmentPoint a b t) = (1 - t) * f a + t * f b := by
  simpa only [AffineMap.lineMap_apply_module] using f.apply_lineMap a b t

end LeanProject.Quartic
