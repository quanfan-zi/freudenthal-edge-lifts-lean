import LeanProject.QuarticProof.BoundaryDiagonal
import LeanProject.QuarticProof.Geometry

noncomputable section

open scoped BigOperators

namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 10000

def diagonalAffineCoordinates : Fin 2 → Fin 4 → (Point →ᵃ[ℝ] ℝ) :=
  ![![coordinateAffine 1 ![0, 0, -1], coordinateAffine 0 ![0, -1, 1],
      coordinateAffine 0 ![-1, 1, 0], coordinateAffine 0 ![1, 0, 0]],
    ![coordinateAffine 1 ![0, -1, 0], coordinateAffine 0 ![0, 1, -1],
      coordinateAffine 0 ![-1, 0, 1], coordinateAffine 0 ![1, 0, 0]]]

theorem diagonalAffineCoordinates_vertex_nonneg :
    ∀ K i j, 0 ≤ diagonalAffineCoordinates K i (boundaryDiagonalPatch.vertices K j) := by
  norm_num [diagonalAffineCoordinates, coordinateAffine_apply, boundaryDiagonalPatch,
    Fin.forall_fin_succ, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]

theorem diagonalAffineCoordinates_nonneg (K : Fin 2) (i : Fin 4) (x : Point)
    (hx : x ∈ cell boundaryDiagonalPatch K) :
    0 ≤ diagonalAffineCoordinates K i x :=
  affine_nonneg_on_convexHull (boundaryDiagonalPatch.vertices K)
    (diagonalAffineCoordinates K i) (diagonalAffineCoordinates_vertex_nonneg K i) hx

theorem diagonal0_subset_ordered (x : Point) (hx : x ∈ cell boundaryDiagonalPatch 0) :
    0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ 1 := by
  exact ⟨by linarith only [show 0 ≤ 1*x 0+0*x 1+0*x 2+0 from
      diagonalAffineCoordinates_nonneg 0 3 x hx],
    by linarith only [show 0 ≤ (-1)*x 0+1*x 1+0*x 2+0 from
      diagonalAffineCoordinates_nonneg 0 2 x hx],
    by linarith only [show 0 ≤ 0*x 0+(-1)*x 1+1*x 2+0 from
      diagonalAffineCoordinates_nonneg 0 1 x hx],
    by linarith only [show 0 ≤ 0*x 0+0*x 1+(-1)*x 2+1 from
      diagonalAffineCoordinates_nonneg 0 0 x hx]⟩

theorem diagonal1_subset_ordered (x : Point) (hx : x ∈ cell boundaryDiagonalPatch 1) :
    0 ≤ x 0 ∧ x 0 ≤ x 2 ∧ x 2 ≤ x 1 ∧ x 1 ≤ 1 := by
  exact ⟨by linarith only [show 0 ≤ 1*x 0+0*x 1+0*x 2+0 from
      diagonalAffineCoordinates_nonneg 1 3 x hx],
    by linarith only [show 0 ≤ (-1)*x 0+0*x 1+1*x 2+0 from
      diagonalAffineCoordinates_nonneg 1 2 x hx],
    by linarith only [show 0 ≤ 0*x 0+1*x 1+(-1)*x 2+0 from
      diagonalAffineCoordinates_nonneg 1 1 x hx],
    by linarith only [show 0 ≤ 0*x 0+(-1)*x 1+0*x 2+1 from
      diagonalAffineCoordinates_nonneg 1 0 x hx]⟩

def diagonal0Weights (x : Point) : Fin 4 → ℝ :=
  ![1 - x 2, x 2 - x 1, x 1 - x 0, x 0]

def diagonal1Weights (x : Point) : Fin 4 → ℝ :=
  ![1 - x 1, x 1 - x 2, x 2 - x 0, x 0]

theorem diagonal0Weights_nonneg (x : Point)
    (h : 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ 1) :
    ∀ i, 0 ≤ diagonal0Weights x i := by
  simpa [diagonal0Weights, Fin.forall_fin_succ, sub_nonneg] using
    (show x 2 ≤ 1 ∧ x 1 ≤ x 2 ∧ x 0 ≤ x 1 ∧ 0 ≤ x 0 from
      ⟨h.2.2.2, h.2.2.1, h.2.1, h.1⟩)

theorem diagonal1Weights_nonneg (x : Point)
    (h : 0 ≤ x 0 ∧ x 0 ≤ x 2 ∧ x 2 ≤ x 1 ∧ x 1 ≤ 1) :
    ∀ i, 0 ≤ diagonal1Weights x i := by
  simpa [diagonal1Weights, Fin.forall_fin_succ, sub_nonneg] using
    (show x 1 ≤ 1 ∧ x 2 ≤ x 1 ∧ x 0 ≤ x 2 ∧ 0 ≤ x 0 from
      ⟨h.2.2.2, h.2.2.1, h.2.1, h.1⟩)

theorem diagonal0Weights_sum (x : Point) : ∑ i, diagonal0Weights x i = 1 := by
  simp [diagonal0Weights, Fin.sum_univ_succ]

theorem diagonal1Weights_sum (x : Point) : ∑ i, diagonal1Weights x i = 1 := by
  simp [diagonal1Weights, Fin.sum_univ_succ]

theorem diagonal0Weights_reconstruct (x : Point) :
    ∑ i, diagonal0Weights x i • boundaryDiagonalPatch.vertices 0 i = x := by
  simp [funext_iff, Fin.forall_fin_succ, diagonal0Weights, boundaryDiagonalPatch,
    Fin.sum_univ_succ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

theorem diagonal1Weights_reconstruct (x : Point) :
    ∑ i, diagonal1Weights x i • boundaryDiagonalPatch.vertices 1 i = x := by
  simp [funext_iff, Fin.forall_fin_succ, diagonal1Weights, boundaryDiagonalPatch,
    Fin.sum_univ_succ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

theorem ordered_mem_diagonal0 (x : Point)
    (h : 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ 1) :
    x ∈ cell boundaryDiagonalPatch 0 :=
  convexCombination_mem (boundaryDiagonalPatch.vertices 0) (diagonal0Weights x) x
    (diagonal0Weights_nonneg x h) (diagonal0Weights_sum x)
    (diagonal0Weights_reconstruct x)

theorem ordered_mem_diagonal1 (x : Point)
    (h : 0 ≤ x 0 ∧ x 0 ≤ x 2 ∧ x 2 ≤ x 1 ∧ x 1 ≤ 1) :
    x ∈ cell boundaryDiagonalPatch 1 :=
  convexCombination_mem (boundaryDiagonalPatch.vertices 1) (diagonal1Weights x) x
    (diagonal1Weights_nonneg x h) (diagonal1Weights_sum x)
    (diagonal1Weights_reconstruct x)

theorem diagonal0_eq_ordered : cell boundaryDiagonalPatch 0 =
    {x : Point | 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ 1} :=
  Set.Subset.antisymm (fun x hx => diagonal0_subset_ordered x hx)
    (fun x hx => ordered_mem_diagonal0 x hx)

theorem diagonal1_eq_ordered : cell boundaryDiagonalPatch 1 =
    {x : Point | 0 ≤ x 0 ∧ x 0 ≤ x 2 ∧ x 2 ≤ x 1 ∧ x 1 ≤ 1} :=
  Set.Subset.antisymm (fun x hx => diagonal1_subset_ordered x hx)
    (fun x hx => ordered_mem_diagonal1 x hx)

def diagonalPyramid : Set Point :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 0 ≤ x 2 ∧ x 1 ≤ 1 ∧ x 2 ≤ 1}

theorem diagonal_region_eq_pyramid : region boundaryDiagonalPatch = diagonalPyramid :=
  Set.ext fun x => by
    simp [region, diagonal0_eq_ordered, diagonal1_eq_ordered, diagonalPyramid,
      Fin.exists_fin_succ]
    grind

def diagonalStrictPyramid : Set Point :=
  {x | 0 < x 0 ∧ x 0 < x 1 ∧ x 0 < x 2 ∧ x 1 < 1 ∧ x 2 < 1}

theorem isOpen_diagonalStrictPyramid : IsOpen diagonalStrictPyramid :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt (continuous_apply 0) (continuous_apply 1)).inter
      ((isOpen_lt (continuous_apply 0) (continuous_apply 2)).inter
        ((isOpen_lt (continuous_apply 1) continuous_const).inter
          (isOpen_lt (continuous_apply 2) continuous_const))))

theorem diagonalStrict_subset_pyramid : diagonalStrictPyramid ⊆ diagonalPyramid :=
  fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.1.le, h.2.2.2.2.le⟩

theorem diagonalStrict_subset_region : diagonalStrictPyramid ⊆ region boundaryDiagonalPatch :=
  diagonal_region_eq_pyramid.symm ▸ diagonalStrict_subset_pyramid

theorem diagonalStrict_subset_interior :
    diagonalStrictPyramid ⊆ interior (region boundaryDiagonalPatch) :=
  interior_maximal diagonalStrict_subset_region isOpen_diagonalStrictPyramid

theorem diagonal0_frontier_factor (x : Point) (hx : x ∈ cell boundaryDiagonalPatch 0)
    (hf : x ∈ frontier (region boundaryDiagonalPatch)) :
    x 0 = 0 ∨ x 1 = x 0 ∨ x 2 = 1 := by
  by_contra h
  push Not at h
  exact hf.2 (diagonalStrict_subset_interior
    (let ho := diagonal0_subset_ordered x hx
     let h0 := lt_of_le_of_ne ho.1 (Ne.symm h.1)
     let h1 := lt_of_le_of_ne ho.2.1 (Ne.symm h.2.1)
     let h2 := lt_of_le_of_ne ho.2.2.2 h.2.2
     ⟨h0, h1, lt_of_lt_of_le h1 ho.2.2.1, lt_of_le_of_lt ho.2.2.1 h2, h2⟩))

theorem diagonal1_frontier_factor (x : Point) (hx : x ∈ cell boundaryDiagonalPatch 1)
    (hf : x ∈ frontier (region boundaryDiagonalPatch)) :
    x 0 = 0 ∨ x 2 = x 0 ∨ x 1 = 1 := by
  by_contra h
  push Not at h
  exact hf.2 (diagonalStrict_subset_interior
    (let ho := diagonal1_subset_ordered x hx
     let h0 := lt_of_le_of_ne ho.1 (Ne.symm h.1)
     let h1 := lt_of_le_of_ne ho.2.1 (Ne.symm h.2.1)
     let h2 := lt_of_le_of_ne ho.2.2.2 h.2.2
     ⟨h0, lt_of_lt_of_le h1 ho.2.2.1, h1, h2, lt_of_le_of_lt ho.2.2.1 h2⟩))

theorem diagonalAField_value0 (x : Point) :
    LeanProject.Quartic.value diagonalAField 0 x =
      ((1 - x 2) ^ 2 * (x 1 - x 0) * x 0) • (dirX + dirY + dirZ) := by
  simp [diagonalAField, faceField_value, diagonalLambda, Matrix.cons_val_four]

theorem diagonalAField_value1 (x : Point) :
    LeanProject.Quartic.value diagonalAField 1 x =
      ((1 - x 1) ^ 2 * (x 2 - x 0) * x 0) • (dirX + dirY + dirZ) := by
  simp [diagonalAField, faceField_value, diagonalLambda, Matrix.cons_val_four]

theorem diagonalBField_value0 (x : Point) :
    LeanProject.Quartic.value diagonalBField 0 x =
      ((x 1 - x 0) ^ 2 * (1 - x 2) * x 0) • dirX := by
  simp [diagonalBField, faceField_value, diagonalLambda, Matrix.cons_val_four]

theorem diagonalBField_value1 (x : Point) :
    LeanProject.Quartic.value diagonalBField 1 x =
      ((x 2 - x 0) ^ 2 * (1 - x 1) * x 0) • dirX := by
  simp [diagonalBField, faceField_value, diagonalLambda, Matrix.cons_val_four]

theorem diagonalAField_zero0 (x : Point) (h : x 0 = 0 ∨ x 1 = x 0 ∨ x 2 = 1) :
    LeanProject.Quartic.value diagonalAField 0 x = 0 := by
  rcases h with h | h | h
  all_goals simp [diagonalAField_value0, h]

theorem diagonalAField_zero1 (x : Point) (h : x 0 = 0 ∨ x 2 = x 0 ∨ x 1 = 1) :
    LeanProject.Quartic.value diagonalAField 1 x = 0 := by
  rcases h with h | h | h
  all_goals simp [diagonalAField_value1, h]

theorem diagonalBField_zero0 (x : Point) (h : x 0 = 0 ∨ x 1 = x 0 ∨ x 2 = 1) :
    LeanProject.Quartic.value diagonalBField 0 x = 0 := by
  rcases h with h | h | h
  all_goals simp [diagonalBField_value0, h]

theorem diagonalBField_zero1 (x : Point) (h : x 0 = 0 ∨ x 2 = x 0 ∨ x 1 = 1) :
    LeanProject.Quartic.value diagonalBField 1 x = 0 := by
  rcases h with h | h | h
  all_goals simp [diagonalBField_value1, h]

theorem diagonalAField_boundary :
    VanishesOnOuterBoundary boundaryDiagonalPatch diagonalAField :=
  Fin.cases (fun x hx hf => diagonalAField_zero0 x (diagonal0_frontier_factor x hx hf))
    (Fin.cases
      (fun x hx hf => diagonalAField_zero1 x (diagonal1_frontier_factor x hx hf))
      (fun j => Fin.elim0 j))

theorem diagonalBField_boundary :
    VanishesOnOuterBoundary boundaryDiagonalPatch diagonalBField :=
  Fin.cases (fun x hx hf => diagonalBField_zero0 x (diagonal0_frontier_factor x hx hf))
    (Fin.cases
      (fun x hx hf => diagonalBField_zero1 x (diagonal1_frontier_factor x hx hf))
      (fun j => Fin.elim0 j))

theorem diagonal_intersection_yz (x : Point)
    (h0 : x ∈ cell boundaryDiagonalPatch 0) (h1 : x ∈ cell boundaryDiagonalPatch 1) :
    x 1 = x 2 :=
  le_antisymm (diagonal0_subset_ordered x h0).2.2.1
    (diagonal1_subset_ordered x h1).2.2.1

theorem diagonalAField_cross (x : Point)
    (h0 : x ∈ cell boundaryDiagonalPatch 0) (h1 : x ∈ cell boundaryDiagonalPatch 1) :
    LeanProject.Quartic.value diagonalAField 0 x =
      LeanProject.Quartic.value diagonalAField 1 x := by
  simp [diagonalAField_value0, diagonalAField_value1, diagonal_intersection_yz x h0 h1]

theorem diagonalBField_cross (x : Point)
    (h0 : x ∈ cell boundaryDiagonalPatch 0) (h1 : x ∈ cell boundaryDiagonalPatch 1) :
    LeanProject.Quartic.value diagonalBField 0 x =
      LeanProject.Quartic.value diagonalBField 1 x := by
  simp [diagonalBField_value0, diagonalBField_value1, diagonal_intersection_yz x h0 h1]

theorem agrees_two_of_cross {m : ℕ} (P : Patch 2 m) (v : Field 2)
    (hcross : ∀ x, x ∈ cell P 0 → x ∈ cell P 1 →
      LeanProject.Quartic.value v 0 x = LeanProject.Quartic.value v 1 x) :
    AgreesOnIntersections P v := by
  intro K L x hK hL
  fin_cases K
  all_goals fin_cases L
  all_goals first | rfl | exact hcross x hK hL | exact (hcross x hL hK).symm

theorem diagonalAField_agrees :
    AgreesOnIntersections boundaryDiagonalPatch diagonalAField :=
  agrees_two_of_cross boundaryDiagonalPatch diagonalAField diagonalAField_cross

theorem diagonalBField_agrees :
    AgreesOnIntersections boundaryDiagonalPatch diagonalBField :=
  agrees_two_of_cross boundaryDiagonalPatch diagonalBField diagonalBField_cross

theorem diagonalAField_admissible :
    IsAdmissibleQuarticField boundaryDiagonalPatch diagonalAField :=
  ⟨diagonalAField_degree, diagonalAField_agrees, diagonalAField_boundary⟩

theorem diagonalBField_admissible :
    IsAdmissibleQuarticField boundaryDiagonalPatch diagonalBField :=
  ⟨diagonalBField_degree, diagonalBField_agrees, diagonalBField_boundary⟩

theorem boundaryDiagonalLift_admissible (g : EdgeData diagonalCompatibility) :
    IsAdmissibleQuarticField boundaryDiagonalPatch (boundaryDiagonalLift g) :=
  admissible_add boundaryDiagonalPatch
    (admissible_smul boundaryDiagonalPatch diagonalAField_admissible (diagonalCoeffA g))
    (admissible_smul boundaryDiagonalPatch diagonalBField_admissible (diagonalCoeffB g))

#print axioms diagonal0_eq_ordered
#print axioms diagonal0_frontier_factor
#print axioms boundaryDiagonalLift_admissible

end LeanProject.Quartic.Boundary
