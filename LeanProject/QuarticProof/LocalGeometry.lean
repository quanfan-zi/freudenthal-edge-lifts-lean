import LeanProject.QuarticProof.Geometry
import LeanProject.QuarticProof.BodyCoordinates
import LeanProject.QuarticProof.BodyBasic
import LeanProject.QuarticProof.BodyReconstruction
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

noncomputable section
open MvPolynomial
open scoped BigOperators

namespace LeanProject.Quartic

def bodyAffineLocal : Fin 8 → Fin 4 → (Point →ᵃ[ℝ] ℝ) :=
  ![![coordinateAffine 1 ![-1,0,0], coordinateAffine 0 ![0,0,1],
      coordinateAffine 0 ![1,-1,0], coordinateAffine 0 ![0,1,-1]],
    ![coordinateAffine 1 ![0,-1,0], coordinateAffine 0 ![0,0,1],
      coordinateAffine 0 ![1,0,-1], coordinateAffine 0 ![-1,1,0]],
    ![coordinateAffine 1 ![0,-1,0], coordinateAffine 0 ![1,0,0],
      coordinateAffine 0 ![0,1,-1], coordinateAffine 0 ![-1,0,1]],
    ![coordinateAffine 1 ![0,0,-1], coordinateAffine 0 ![1,0,0],
      coordinateAffine 0 ![-1,1,0], coordinateAffine 0 ![0,-1,1]],
    ![coordinateAffine 1 ![0,0,-1], coordinateAffine 0 ![0,1,0],
      coordinateAffine 0 ![-1,0,1], coordinateAffine 0 ![1,-1,0]],
    ![coordinateAffine 1 ![-1,0,0], coordinateAffine 0 ![0,1,0],
      coordinateAffine 0 ![0,-1,1], coordinateAffine 0 ![1,0,-1]],
    ![coordinateAffine 1 ![-1,0,0], coordinateAffine 0 ![1,-1,0],
      coordinateAffine 1 ![0,1,-1], coordinateAffine (-1) ![0,0,1]],
    ![coordinateAffine 1 ![0,-1,0], coordinateAffine 1 ![1,0,-1],
      coordinateAffine (-1) ![0,0,1], coordinateAffine 0 ![-1,1,0]]]

theorem bodyAffineLocal_eq_eval (K : Fin 8) (i : Fin 4) (x : Point) :
    bodyAffineLocal K i x = MvPolynomial.eval x (bodyLocalLambda K i) := by
  fin_cases K
  all_goals fin_cases i
  all_goals simp [bodyAffineLocal, coordinateAffine_apply, bodyLocalLambda,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

theorem body_local_eval_nonneg (K : Fin 8) (i : Fin 4) (x : Point)
    (hx : x ∈ cell bodyCapPatch K) : 0 ≤ MvPolynomial.eval x (bodyLocalLambda K i) := by
  simpa only [bodyAffineLocal_eq_eval] using
    (affine_nonneg_on_convexHull (bodyCapVertices K) (bodyAffineLocal K i)
      (fun j => by
        simpa only [bodyAffineLocal_eq_eval, bodyLocalLambda_at_vertex] using
          (show 0 ≤ (if i = j then (1 : ℝ) else 0) from by positivity)) hx)

theorem body_weights_sum (K : Fin 8) (x : Point) :
    ∑ i, MvPolynomial.eval x (bodyLocalLambda K i) = 1 := by
  simpa using congrArg (MvPolynomial.eval x) (bodyLocalLambda_sum K)

theorem body_weights_reconstruct (K : Fin 8) (x : Point) :
    ∑ i, MvPolynomial.eval x (bodyLocalLambda K i) • bodyCapVertices K i = x := by
  exact funext fun j => by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
      congrArg (MvPolynomial.eval x) (bodyLocalLambda_reconstruction K j)

theorem body_cell_iff_local_nonneg (K : Fin 8) (x : Point) :
    x ∈ cell bodyCapPatch K ↔
      ∀ i, 0 ≤ MvPolynomial.eval x (bodyLocalLambda K i) := by
  exact ⟨fun hx i => body_local_eval_nonneg K i x hx,
    fun h => convexCombination_mem (bodyCapVertices K)
      (fun i => MvPolynomial.eval x (bodyLocalLambda K i)) x h
      (body_weights_sum K x) (body_weights_reconstruct K x)⟩

theorem bodyLocalLambda_on_segment (K : Fin 8) (i j l : Fin 4) (t : ℝ) :
    MvPolynomial.eval (segmentPoint (bodyCapVertices K i) (bodyCapVertices K j) t)
      (bodyLocalLambda K l) =
      (1 - t) * (if l = i then 1 else 0) + t * (if l = j then 1 else 0) := by
  simpa only [bodyAffineLocal_eq_eval, bodyLocalLambda_at_vertex] using
    affine_segmentPoint (bodyAffineLocal K l) (bodyCapVertices K i) (bodyCapVertices K j) t


end LeanProject.Quartic

