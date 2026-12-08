import LeanProject.QuarticProof.BoundaryCoordinateExpanded
import LeanProject.QuarticProof.Geometry

noncomputable section

open scoped BigOperators
open MvPolynomial

namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def coordinateAffineLocal (K : Fin 6) (i : Fin 4) : Point →ᵃ[ℝ] ℝ :=
  coordinateAffine (coordinateLocalData K i 0)
    ![coordinateLocalData K i 1, coordinateLocalData K i 2, coordinateLocalData K i 3]

theorem coordinateAffineLocal_eq_eval (K : Fin 6) (i : Fin 4) (x : Point) :
    coordinateAffineLocal K i x = MvPolynomial.eval x (coordinateLocalLambda K i) := by
  simp [coordinateAffineLocal, coordinateAffine_apply, coordinateLocalLambda,
    affinePolynomial_eval, Matrix.cons_val_two, add_comm, add_left_comm, add_assoc]

theorem coordinate_local_eval_nonneg (K : Fin 6) (i : Fin 4) (x : Point)
    (hx : x ∈ cell boundaryCoordinatePatch K) :
    0 ≤ MvPolynomial.eval x (coordinateLocalLambda K i) := by
  simpa only [coordinateAffineLocal_eq_eval] using
    (affine_nonneg_on_convexHull (boundaryCoordinatePatch.vertices K)
      (coordinateAffineLocal K i)
      (fun j => by
        simpa only [coordinateAffineLocal_eq_eval, coordinateLocalLambda_vertex] using
          (show 0 ≤ (if i = j then (1 : ℝ) else 0) from ite_nonneg zero_le_one le_rfl)) hx)

theorem coordinateLocalLambda_sum (K : Fin 6) :
    ∑ i : Fin 4, coordinateLocalLambda K i = 1 := by
  fin_cases K
  all_goals norm_num [coordinateLocalLambda, affinePolynomial, coordinateLocalData,
    Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  all_goals try simp only [map_ofNat]
  all_goals ring

theorem coordinateLocalLambda_reconstruction (K : Fin 6) (j : Fin 3) :
    ∑ i : Fin 4, C (boundaryCoordinatePatch.vertices K i j) *
      coordinateLocalLambda K i = X j := by
  fin_cases K
  all_goals fin_cases j
  all_goals norm_num [coordinateLocalLambda, affinePolynomial, coordinateLocalData,
    boundaryCoordinatePatch, Fin.sum_univ_succ, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, map_ofNat]
  all_goals ring
  all_goals rfl

theorem coordinate_weights_sum (K : Fin 6) (x : Point) :
    ∑ i, MvPolynomial.eval x (coordinateLocalLambda K i) = 1 := by
  simpa using congrArg (MvPolynomial.eval x) (coordinateLocalLambda_sum K)

theorem coordinate_weights_reconstruct (K : Fin 6) (x : Point) :
    ∑ i, MvPolynomial.eval x (coordinateLocalLambda K i) •
      boundaryCoordinatePatch.vertices K i = x :=
  funext fun j => by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
      congrArg (MvPolynomial.eval x) (coordinateLocalLambda_reconstruction K j)

theorem coordinate_cell_iff_local_nonneg (K : Fin 6) (x : Point) :
    x ∈ cell boundaryCoordinatePatch K ↔
      ∀ i, 0 ≤ MvPolynomial.eval x (coordinateLocalLambda K i) :=
  ⟨fun hx i => coordinate_local_eval_nonneg K i x hx,
    fun h => convexCombination_mem (boundaryCoordinatePatch.vertices K)
      (fun i => MvPolynomial.eval x (coordinateLocalLambda K i)) x h
      (coordinate_weights_sum K x) (coordinate_weights_reconstruct K x)⟩

#print axioms coordinate_cell_iff_local_nonneg

end LeanProject.Quartic.Boundary
