import LeanProject.QuarticProof.LocalGeometry
import LeanProject.QuarticProof.BodyGlobalCoordinates

noncomputable section

namespace LeanProject.Quartic

def bodyFacets : Fin 7 → (Point →ᵃ[ℝ] ℝ) :=
  ![coordinateAffine 0 ![1,0,0], coordinateAffine 1 ![-1,0,0],
    coordinateAffine 0 ![0,1,0], coordinateAffine 1 ![0,-1,0],
    coordinateAffine 0 ![0,0,1], coordinateAffine 1 ![1,0,-1],
    coordinateAffine 1 ![0,1,-1]]

def bodyClosedPolyhedron : Set Point :=
  ⋂ i : Fin 7, {x | 0 ≤ bodyFacets i x}

def bodyOpenPolyhedron : Set Point :=
  ⋂ i : Fin 7, {x | 0 < bodyFacets i x}

theorem bodyFacets_vertices_nonneg :
    ∀ K i j, 0 ≤ bodyFacets j (bodyCapVertices K i) := by
  norm_num [bodyFacets, coordinateAffine_apply, bodyCapVertices,
    bodyA, bodyB, ringVertices, Fin.forall_fin_succ,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

theorem bodyRegion_subset_polyhedron :
    region bodyCapPatch ⊆ bodyClosedPolyhedron := by
  exact Set.iUnion_subset fun K x hx => Set.mem_iInter.mpr fun j =>
    affine_nonneg_on_convexHull (bodyCapVertices K) (bodyFacets j)
      (fun i => bodyFacets_vertices_nonneg K i j) hx

theorem bodyOpenPolyhedron_isOpen : IsOpen bodyOpenPolyhedron := by
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (bodyFacets i).continuous_of_finiteDimensional

theorem bodyClosedPolyhedron_iff (x : Point) :
    x ∈ bodyClosedPolyhedron ↔
      0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ 0 ≤ x 2 ∧
        x 2 ≤ 1 + x 0 ∧ x 2 ≤ 1 + x 1 := by
  norm_num [bodyClosedPolyhedron, bodyFacets, coordinateAffine_apply,
    Fin.forall_fin_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact fun _ _ _ _ _ =>
    ⟨fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩,
      fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩⟩

theorem bodyOpen_subset_closed : bodyOpenPolyhedron ⊆ bodyClosedPolyhedron := by
  exact fun x hx => Set.mem_iInter.mpr fun i =>
    (show 0 ≤ bodyFacets i x from
      le_of_lt (show 0 < bodyFacets i x from Set.mem_iInter.mp hx i))

theorem body_cell_of_four_affine_nonneg (K : Fin 8) (x : Point)
    (h0 : 0 ≤ bodyAffineLocal K 0 x) (h1 : 0 ≤ bodyAffineLocal K 1 x)
    (h2 : 0 ≤ bodyAffineLocal K 2 x) (h3 : 0 ≤ bodyAffineLocal K 3 x) :
    x ∈ cell bodyCapPatch K := by
  exact (body_cell_iff_local_nonneg K x).mpr (by
    simpa [← bodyAffineLocal_eq_eval, Fin.forall_fin_succ] using
      (show 0 ≤ bodyAffineLocal K 0 x ∧ 0 ≤ bodyAffineLocal K 1 x ∧
        0 ≤ bodyAffineLocal K 2 x ∧ 0 ≤ bodyAffineLocal K 3 x from ⟨h0,h1,h2,h3⟩))

theorem body_polyhedron_mem_region (x : Point) (hx : x ∈ bodyClosedPolyhedron) :
    x ∈ region bodyCapPatch := by
  rcases (bodyClosedPolyhedron_iff x).mp hx with
    ⟨hx0, hx1, hy0, hy1, hz0, hzx, hzy⟩
  exact if hz : x 2 ≤ 1 then
    if hxy : x 0 ≤ x 1 then
      if hyz : x 1 ≤ x 2 then
        Set.mem_iUnion.mpr ⟨(3 : Fin 8),
          body_cell_of_four_affine_nonneg 3 x
            (show 0 ≤ 0*x 0 + 0*x 1 + (-1)*x 2 + 1 from by linarith)
            (show 0 ≤ 1*x 0 + 0*x 1 + 0*x 2 + 0 from by linarith)
            (show 0 ≤ (-1)*x 0 + 1*x 1 + 0*x 2 + 0 from by linarith)
            (show 0 ≤ 0*x 0 + (-1)*x 1 + 1*x 2 + 0 from by linarith)⟩
      else if hxz : x 0 ≤ x 2 then
        Set.mem_iUnion.mpr ⟨(2 : Fin 8),
          body_cell_of_four_affine_nonneg 2 x
            (show 0 ≤ 0*x 0 + (-1)*x 1 + 0*x 2 + 1 from by linarith)
            (show 0 ≤ 1*x 0 + 0*x 1 + 0*x 2 + 0 from by linarith)
            (show 0 ≤ 0*x 0 + 1*x 1 + (-1)*x 2 + 0 from by linarith)
            (show 0 ≤ (-1)*x 0 + 0*x 1 + 1*x 2 + 0 from by linarith)⟩
      else
        Set.mem_iUnion.mpr ⟨(1 : Fin 8),
          body_cell_of_four_affine_nonneg 1 x
            (show 0 ≤ 0*x 0 + (-1)*x 1 + 0*x 2 + 1 from by linarith)
            (show 0 ≤ 0*x 0 + 0*x 1 + 1*x 2 + 0 from by linarith)
            (show 0 ≤ 1*x 0 + 0*x 1 + (-1)*x 2 + 0 from by linarith)
            (show 0 ≤ (-1)*x 0 + 1*x 1 + 0*x 2 + 0 from by linarith)⟩
    else if hxz : x 0 ≤ x 2 then
      Set.mem_iUnion.mpr ⟨(4 : Fin 8),
        body_cell_of_four_affine_nonneg 4 x
          (show 0 ≤ 0*x 0 + 0*x 1 + (-1)*x 2 + 1 from by linarith)
          (show 0 ≤ 0*x 0 + 1*x 1 + 0*x 2 + 0 from by linarith)
          (show 0 ≤ (-1)*x 0 + 0*x 1 + 1*x 2 + 0 from by linarith)
          (show 0 ≤ 1*x 0 + (-1)*x 1 + 0*x 2 + 0 from by linarith)⟩
    else if hyz : x 1 ≤ x 2 then
      Set.mem_iUnion.mpr ⟨(5 : Fin 8),
        body_cell_of_four_affine_nonneg 5 x
          (show 0 ≤ (-1)*x 0 + 0*x 1 + 0*x 2 + 1 from by linarith)
          (show 0 ≤ 0*x 0 + 1*x 1 + 0*x 2 + 0 from by linarith)
          (show 0 ≤ 0*x 0 + (-1)*x 1 + 1*x 2 + 0 from by linarith)
          (show 0 ≤ 1*x 0 + 0*x 1 + (-1)*x 2 + 0 from by linarith)⟩
    else
      Set.mem_iUnion.mpr ⟨(0 : Fin 8),
        body_cell_of_four_affine_nonneg 0 x
          (show 0 ≤ (-1)*x 0 + 0*x 1 + 0*x 2 + 1 from by linarith)
          (show 0 ≤ 0*x 0 + 0*x 1 + 1*x 2 + 0 from by linarith)
          (show 0 ≤ 1*x 0 + (-1)*x 1 + 0*x 2 + 0 from by linarith)
          (show 0 ≤ 0*x 0 + 1*x 1 + (-1)*x 2 + 0 from by linarith)⟩
  else if hxy : x 0 ≤ x 1 then
    Set.mem_iUnion.mpr ⟨(7 : Fin 8),
      body_cell_of_four_affine_nonneg 7 x
        (show 0 ≤ 0*x 0 + (-1)*x 1 + 0*x 2 + 1 from by linarith)
        (show 0 ≤ 1*x 0 + 0*x 1 + (-1)*x 2 + 1 from by linarith)
        (show 0 ≤ 0*x 0 + 0*x 1 + 1*x 2 + (-1) from by linarith)
        (show 0 ≤ (-1)*x 0 + 1*x 1 + 0*x 2 + 0 from by linarith)⟩
  else
    Set.mem_iUnion.mpr ⟨(6 : Fin 8),
      body_cell_of_four_affine_nonneg 6 x
        (show 0 ≤ (-1)*x 0 + 0*x 1 + 0*x 2 + 1 from by linarith)
        (show 0 ≤ 1*x 0 + (-1)*x 1 + 0*x 2 + 0 from by linarith)
        (show 0 ≤ 0*x 0 + 1*x 1 + (-1)*x 2 + 1 from by linarith)
        (show 0 ≤ 0*x 0 + 0*x 1 + 1*x 2 + (-1) from by linarith)⟩

theorem body_region_eq_polyhedron : region bodyCapPatch = bodyClosedPolyhedron := by
  exact Set.Subset.antisymm bodyRegion_subset_polyhedron
    (fun x hx => body_polyhedron_mem_region x hx)

theorem bodyOpen_subset_interior_region :
    bodyOpenPolyhedron ⊆ interior (region bodyCapPatch) := by
  simpa only [body_region_eq_polyhedron] using
    interior_maximal bodyOpen_subset_closed bodyOpenPolyhedron_isOpen

theorem body_frontier_not_open (x : Point)
    (hf : x ∈ frontier (region bodyCapPatch)) : x ∉ bodyOpenPolyhedron := by
  exact fun hx => hf.2 (bodyOpen_subset_interior_region hx)

#print axioms body_region_eq_polyhedron

theorem body_global_eval_nonneg (K : Fin 8) (a : Fin 9) (x : Point)
    (hx : x ∈ cell bodyCapPatch K) : 0 ≤ MvPolynomial.eval x (bodyLambda K a) := by
  simpa [bodyLambda, apply_ite] using
    (Finset.sum_nonneg (s := Finset.univ) fun (i : Fin 4) _ =>
      if h : bodyVertexIds K i = a then
        (show 0 ≤ (if bodyVertexIds K i = a then
          MvPolynomial.eval x (bodyLocalLambda K i) else 0) from by
            simpa [h] using body_local_eval_nonneg K i x hx)
      else
        (show 0 ≤ (if bodyVertexIds K i = a then
          MvPolynomial.eval x (bodyLocalLambda K i) else 0) from by simp [h]))

theorem body_AB_inside_of_nonneg (K : Fin 8) (x : Point)
    (hK : ∀ i, 0 ≤ MvPolynomial.eval x (bodyLocalLambda K i))
    (hA : 0 < MvPolynomial.eval x (bodyLambda K 0))
    (hB : 0 < MvPolynomial.eval x (bodyLambda K 1)) :
    x ∈ bodyOpenPolyhedron := by
  rw [bodyLambda_expanded] at hA hB
  fin_cases K
  all_goals norm_num [← bodyAffineLocal_eq_eval,
    bodyAffineLocal, coordinateAffine_apply,
    Fin.forall_fin_succ, sub_nonneg, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at hK
  all_goals norm_num [bodyLambdaExpanded, ← bodyAffineLocal_eq_eval,
    bodyAffineLocal, coordinateAffine_apply, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons] at hA
  all_goals norm_num [bodyLambdaExpanded, ← bodyAffineLocal_eq_eval,
    bodyAffineLocal, coordinateAffine_apply, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons] at hB
  all_goals norm_num [bodyOpenPolyhedron, bodyFacets, coordinateAffine_apply,
    Fin.forall_fin_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  all_goals repeat' constructor
  all_goals linarith only [hK.1, hK.2.1, hK.2.2.1, hK.2.2.2, hA, hB]

theorem body_CB_inside_of_nonneg (K : Fin 8) (x : Point)
    (hK : ∀ i, 0 ≤ MvPolynomial.eval x (bodyLocalLambda K i))
    (hC : 0 < MvPolynomial.eval x (bodyLambda K 6))
    (hB : 0 < MvPolynomial.eval x (bodyLambda K 1)) :
    x ∈ bodyOpenPolyhedron := by
  rw [bodyLambda_expanded] at hC hB
  fin_cases K
  all_goals norm_num [← bodyAffineLocal_eq_eval,
    bodyAffineLocal, coordinateAffine_apply,
    Fin.forall_fin_succ, sub_nonneg, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at hK
  all_goals norm_num [bodyLambdaExpanded, ← bodyAffineLocal_eq_eval,
    bodyAffineLocal, coordinateAffine_apply, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons] at hC
  all_goals norm_num [bodyLambdaExpanded, ← bodyAffineLocal_eq_eval,
    bodyAffineLocal, coordinateAffine_apply, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons] at hB
  all_goals norm_num [bodyOpenPolyhedron, bodyFacets, coordinateAffine_apply,
    Fin.forall_fin_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  all_goals repeat' constructor
  all_goals linarith only [hK.1, hK.2.1, hK.2.2.1, hK.2.2.2, hC, hB]

theorem body_boundary_AB_zero (K : Fin 8) (x : Point)
    (hx : x ∈ cell bodyCapPatch K) (hf : x ∈ frontier (region bodyCapPatch)) :
    MvPolynomial.eval x (bodyLambda K 0) = 0 ∨
      MvPolynomial.eval x (bodyLambda K 1) = 0 := by
  by_contra h
  push_neg at h
  exact body_frontier_not_open x hf (body_AB_inside_of_nonneg K x
    (fun i => body_local_eval_nonneg K i x hx)
    (lt_of_le_of_ne (body_global_eval_nonneg K 0 x hx) (Ne.symm h.1))
    (lt_of_le_of_ne (body_global_eval_nonneg K 1 x hx) (Ne.symm h.2)))

theorem body_boundary_CB_zero (K : Fin 8) (x : Point)
    (hx : x ∈ cell bodyCapPatch K) (hf : x ∈ frontier (region bodyCapPatch)) :
    MvPolynomial.eval x (bodyLambda K 6) = 0 ∨
      MvPolynomial.eval x (bodyLambda K 1) = 0 := by
  by_contra h
  push_neg at h
  exact body_frontier_not_open x hf (body_CB_inside_of_nonneg K x
    (fun i => body_local_eval_nonneg K i x hx)
    (lt_of_le_of_ne (body_global_eval_nonneg K 6 x hx) (Ne.symm h.1))
    (lt_of_le_of_ne (body_global_eval_nonneg K 1 x hx) (Ne.symm h.2)))

#print axioms body_boundary_AB_zero
#print axioms body_boundary_CB_zero

end LeanProject.Quartic
