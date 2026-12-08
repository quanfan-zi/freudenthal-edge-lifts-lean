import LeanProject.QuarticProof.BoundaryCoordinateGeometry

noncomputable section

namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def coordinateFacets : Fin 6 → (Point →ᵃ[ℝ] ℝ) :=
  ![coordinateAffine 0 ![0,1,0], coordinateAffine 1 ![0,-1,0],
    coordinateAffine (-1) ![0,0,1], coordinateAffine 2 ![0,0,-1],
    coordinateAffine 0 ![1,-1,0], coordinateAffine 0 ![-1,0,1]]

def coordinateClosedPolyhedron : Set Point :=
  ⋂ i : Fin 6, {x | 0 ≤ coordinateFacets i x}

def coordinateOpenPolyhedron : Set Point :=
  ⋂ i : Fin 6, {x | 0 < coordinateFacets i x}

theorem coordinateFacets_vertices_nonneg :
    ∀ K i j, 0 ≤ coordinateFacets j (boundaryCoordinatePatch.vertices K i) := by
  norm_num [coordinateFacets, coordinateAffine_apply, boundaryCoordinatePatch,
    Fin.forall_fin_succ, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]

theorem coordinateRegion_subset_polyhedron :
    region boundaryCoordinatePatch ⊆ coordinateClosedPolyhedron :=
  Set.iUnion_subset fun K x hx => Set.mem_iInter.mpr fun j =>
    affine_nonneg_on_convexHull (boundaryCoordinatePatch.vertices K) (coordinateFacets j)
      (fun i => coordinateFacets_vertices_nonneg K i j) hx

theorem coordinateOpenPolyhedron_isOpen : IsOpen coordinateOpenPolyhedron :=
  isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (coordinateFacets i).continuous_of_finiteDimensional

theorem coordinateOpen_subset_closed : coordinateOpenPolyhedron ⊆ coordinateClosedPolyhedron :=
  fun x hx => Set.mem_iInter.mpr fun i =>
    le_of_lt (show 0 < coordinateFacets i x from Set.mem_iInter.mp hx i)

theorem coordinateClosedPolyhedron_iff (x : Point) :
    x ∈ coordinateClosedPolyhedron ↔
      0 ≤ x 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 2 ∧ x 2 ≤ 2 ∧ x 1 ≤ x 0 ∧ x 0 ≤ x 2 := by
  norm_num [coordinateClosedPolyhedron, coordinateFacets, coordinateAffine_apply,
    Fin.forall_fin_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem coordinate_cell_of_four_affine_nonneg (K : Fin 6) (x : Point)
    (h0 : 0 ≤ coordinateAffineLocal K 0 x) (h1 : 0 ≤ coordinateAffineLocal K 1 x)
    (h2 : 0 ≤ coordinateAffineLocal K 2 x) (h3 : 0 ≤ coordinateAffineLocal K 3 x) :
    x ∈ cell boundaryCoordinatePatch K :=
  (coordinate_cell_iff_local_nonneg K x).mpr (by
    simpa [← coordinateAffineLocal_eq_eval, Fin.forall_fin_succ] using
      (show 0 ≤ coordinateAffineLocal K 0 x ∧ 0 ≤ coordinateAffineLocal K 1 x ∧
        0 ≤ coordinateAffineLocal K 2 x ∧ 0 ≤ coordinateAffineLocal K 3 x from
          ⟨h0,h1,h2,h3⟩))

theorem coordinate_polyhedron_mem_region (x : Point) (hx : x ∈ coordinateClosedPolyhedron) :
    x ∈ region boundaryCoordinatePatch := by
  rcases (coordinateClosedPolyhedron_iff x).mp hx with
    ⟨hy0,hy1,hz0,hz1,hxy,hxz⟩
  exact if hzy : x 2 ≤ x 1 + 1 then
    if hx1 : x 0 ≤ 1 then
      Set.mem_iUnion.mpr ⟨(3 : Fin 6), coordinate_cell_of_four_affine_nonneg 3 x
        (show 0 ≤ (-1)*x 0 + 0*x 1 + 0*x 2 + 1 from by linarith)
        (show 0 ≤ 0*x 0 + 1*x 1 + (-1)*x 2 + 1 from by linarith)
        (show 0 ≤ 0*x 0 + 0*x 1 + 1*x 2 + (-1) from by linarith)
        (show 0 ≤ 1*x 0 + (-1)*x 1 + 0*x 2 + 0 from by linarith)⟩
    else
      Set.mem_iUnion.mpr ⟨(5 : Fin 6), coordinate_cell_of_four_affine_nonneg 5 x
        (show 0 ≤ 0*x 0 + (-1)*x 1 + 0*x 2 + 1 from by linarith)
        (show 0 ≤ 0*x 0 + 1*x 1 + (-1)*x 2 + 1 from by linarith)
        (show 0 ≤ 1*x 0 + 0*x 1 + 0*x 2 + (-1) from by linarith)
        (show 0 ≤ (-1)*x 0 + 0*x 1 + 1*x 2 + 0 from by linarith)⟩
  else if hx1 : x 0 ≤ 1 then
    if hzx : x 2 ≤ x 0 + 1 then
      Set.mem_iUnion.mpr ⟨(0 : Fin 6), coordinate_cell_of_four_affine_nonneg 0 x
        (show 0 ≤ (-1)*x 0 + 0*x 1 + 0*x 2 + 1 from by linarith)
        (show 0 ≤ 0*x 0 + 1*x 1 + 0*x 2 + 0 from by linarith)
        (show 0 ≤ 1*x 0 + 0*x 1 + (-1)*x 2 + 1 from by linarith)
        (show 0 ≤ 0*x 0 + (-1)*x 1 + 1*x 2 + (-1) from by linarith)⟩
    else
      Set.mem_iUnion.mpr ⟨(4 : Fin 6), coordinate_cell_of_four_affine_nonneg 4 x
        (show 0 ≤ 0*x 0 + 0*x 1 + (-1)*x 2 + 2 from by linarith)
        (show 0 ≤ 0*x 0 + 1*x 1 + 0*x 2 + 0 from by linarith)
        (show 0 ≤ 1*x 0 + (-1)*x 1 + 0*x 2 + 0 from by linarith)
        (show 0 ≤ (-1)*x 0 + 0*x 1 + 1*x 2 + (-1) from by linarith)⟩
  else if hxy1 : x 0 ≤ x 1 + 1 then
    Set.mem_iUnion.mpr ⟨(1 : Fin 6), coordinate_cell_of_four_affine_nonneg 1 x
      (show 0 ≤ 0*x 0 + 0*x 1 + (-1)*x 2 + 2 from by linarith)
      (show 0 ≤ 1*x 0 + 0*x 1 + 0*x 2 + (-1) from by linarith)
      (show 0 ≤ (-1)*x 0 + 1*x 1 + 0*x 2 + 1 from by linarith)
      (show 0 ≤ 0*x 0 + (-1)*x 1 + 1*x 2 + (-1) from by linarith)⟩
  else
    Set.mem_iUnion.mpr ⟨(2 : Fin 6), coordinate_cell_of_four_affine_nonneg 2 x
      (show 0 ≤ 0*x 0 + 0*x 1 + (-1)*x 2 + 2 from by linarith)
      (show 0 ≤ 0*x 0 + 1*x 1 + 0*x 2 + 0 from by linarith)
      (show 0 ≤ 1*x 0 + (-1)*x 1 + 0*x 2 + (-1) from by linarith)
      (show 0 ≤ (-1)*x 0 + 0*x 1 + 1*x 2 + 0 from by linarith)⟩

theorem coordinate_region_eq_polyhedron :
    region boundaryCoordinatePatch = coordinateClosedPolyhedron :=
  Set.Subset.antisymm coordinateRegion_subset_polyhedron
    (fun x hx => coordinate_polyhedron_mem_region x hx)

theorem coordinateOpen_subset_interior_region :
    coordinateOpenPolyhedron ⊆ interior (region boundaryCoordinatePatch) := by
  simpa only [coordinate_region_eq_polyhedron] using
    interior_maximal coordinateOpen_subset_closed coordinateOpenPolyhedron_isOpen

theorem coordinate_frontier_not_open (x : Point)
    (hf : x ∈ frontier (region boundaryCoordinatePatch)) : x ∉ coordinateOpenPolyhedron :=
  fun hx => hf.2 (coordinateOpen_subset_interior_region hx)

theorem coordinate_global_eval_nonneg (K : Fin 6) (a : Fin 8) (x : Point)
    (hx : x ∈ cell boundaryCoordinatePatch K) :
    0 ≤ MvPolynomial.eval x (coordinateLambda K a) := by
  simpa [coordinateLambda, apply_ite] using
    (Finset.sum_nonneg (s := Finset.univ) fun (i : Fin 4) _ =>
      if h : coordinateVertexIds K i = a then
        (show 0 ≤ (if coordinateVertexIds K i = a then
          MvPolynomial.eval x (coordinateLocalLambda K i) else 0) from by
            simpa [h] using coordinate_local_eval_nonneg K i x hx)
      else
        (show 0 ≤ (if coordinateVertexIds K i = a then
          MvPolynomial.eval x (coordinateLocalLambda K i) else 0) from by simp [h]))

#print axioms coordinate_region_eq_polyhedron

end LeanProject.Quartic.Boundary
