import LeanProject.QuarticProof.Geometry
import LeanProject.QuarticProof.BodyFields

noncomputable section
open scoped BigOperators

namespace LeanProject.Quartic

def bodyZeroCoordinates : Fin 4 → (Point →ᵃ[ℝ] ℝ) :=
  ![coordinateAffine 1 ![-1, 0, 0], coordinateAffine 0 ![0, 0, 1],
    coordinateAffine 0 ![1, -1, 0], coordinateAffine 0 ![0, 1, -1]]

theorem bodyZeroCoordinates_vertex_nonneg :
    ∀ i j, 0 ≤ bodyZeroCoordinates i (bodyCapVertices 0 j) := by
  norm_num [bodyZeroCoordinates, coordinateAffine_apply, bodyCapVertices,
    bodyA, bodyB, ringVertices, Fin.forall_fin_succ,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem bodyZeroCoordinates_nonneg (i : Fin 4) (x : Point)
    (hx : x ∈ cell bodyCapPatch 0) : 0 ≤ bodyZeroCoordinates i x := by
  exact affine_nonneg_on_convexHull (bodyCapVertices 0)
    (bodyZeroCoordinates i) (bodyZeroCoordinates_vertex_nonneg i) hx

theorem cell0_subset_ordered (x : Point) (hx : x ∈ cell bodyCapPatch 0) :
    0 ≤ x 2 ∧ x 2 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1 := by
  exact ⟨by linarith only [show 0 ≤ 0*x 0+0*x 1+1*x 2+0 from
      bodyZeroCoordinates_nonneg 1 x hx],
    by linarith only [show 0 ≤ 0*x 0+1*x 1+(-1)*x 2+0 from
      bodyZeroCoordinates_nonneg 3 x hx],
    by linarith only [show 0 ≤ 1*x 0+(-1)*x 1+0*x 2+0 from
      bodyZeroCoordinates_nonneg 2 x hx],
    by linarith only [show 0 ≤ (-1)*x 0+0*x 1+0*x 2+1 from
      bodyZeroCoordinates_nonneg 0 x hx]⟩

def bodyZeroWeights (x : Point) : Fin 4 → ℝ :=
  ![1 - x 0, x 2, x 0 - x 1, x 1 - x 2]

theorem bodyZeroWeights_nonneg (x : Point)
    (h : 0 ≤ x 2 ∧ x 2 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1) :
    ∀ i, 0 ≤ bodyZeroWeights x i := by
  simpa [bodyZeroWeights, Fin.forall_fin_succ, sub_nonneg] using
    (show x 0 ≤ 1 ∧ 0 ≤ x 2 ∧ x 1 ≤ x 0 ∧ x 2 ≤ x 1 from
      ⟨h.2.2.2, h.1, h.2.2.1, h.2.1⟩)

theorem bodyZeroWeights_sum (x : Point) : ∑ i, bodyZeroWeights x i = 1 := by
  simp [bodyZeroWeights, Fin.sum_univ_succ]

theorem bodyZeroWeights_reconstruct (x : Point) :
    ∑ i, bodyZeroWeights x i • bodyCapVertices 0 i = x := by
  funext j
  fin_cases j
  all_goals simp [bodyZeroWeights, bodyCapVertices, bodyA, bodyB, ringVertices,
    Fin.sum_univ_succ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem ordered_mem_cell0 (x : Point)
    (h : 0 ≤ x 2 ∧ x 2 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1) :
    x ∈ cell bodyCapPatch 0 := by
  exact convexCombination_mem (bodyCapVertices 0) (bodyZeroWeights x) x
    (bodyZeroWeights_nonneg x h) (bodyZeroWeights_sum x)
    (bodyZeroWeights_reconstruct x)

theorem cell0_eq_ordered :
    cell bodyCapPatch 0 = {x : Point | 0 ≤ x 2 ∧ x 2 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1} := by
  exact Set.Subset.antisymm (fun x hx => cell0_subset_ordered x hx)
    (fun x hx => ordered_mem_cell0 x hx)

#print axioms cell0_eq_ordered

end LeanProject.Quartic
