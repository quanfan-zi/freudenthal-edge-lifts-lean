import LeanProject.QuarticProof.BodyGeometry
import Mathlib.Tactic.Abel

noncomputable section

namespace LeanProject.Quartic

/-- The affine map from the ordered reference tetrahedron to four given vertices. -/
def tetraAffine (v : Fin 4 → Point) : Point →ᵃ[ℝ] Point :=
  (((LinearMap.proj 0 : Point →ₗ[ℝ] ℝ).smulRight (v 2 - v 0) +
    (LinearMap.proj 1 : Point →ₗ[ℝ] ℝ).smulRight (v 3 - v 2) +
    (LinearMap.proj 2 : Point →ₗ[ℝ] ℝ).smulRight (v 1 - v 3)).toAffineMap) +
      AffineMap.const ℝ Point (v 0)

theorem tetraAffine_vertex (v : Fin 4 → Point) (i : Fin 4) :
    tetraAffine v (bodyCapVertices 0 i) = v i := by
  fin_cases i
  all_goals simp [tetraAffine, bodyCapVertices, bodyA, bodyB, ringVertices,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

theorem tetraAffine_image_cell0 (v : Fin 4 → Point) :
    tetraAffine v '' cell bodyCapPatch 0 = convexHull ℝ (Set.range v) := by
  simpa [cell, bodyCapPatch, ← Set.range_comp', tetraAffine_vertex]
    using (tetraAffine v).image_convexHull (Set.range (bodyCapVertices 0))

theorem tetraAffine_image_ordered (v : Fin 4 → Point) :
    tetraAffine v '' {x : Point | 0 ≤ x 2 ∧ x 2 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1} =
      convexHull ℝ (Set.range v) := by
  simpa only [cell0_eq_ordered] using tetraAffine_image_cell0 v

#print axioms tetraAffine_image_ordered

end LeanProject.Quartic
