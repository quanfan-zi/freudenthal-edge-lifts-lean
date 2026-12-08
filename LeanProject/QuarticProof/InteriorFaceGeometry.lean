import LeanProject.QuarticProof.InteriorFaceFields
import LeanProject.QuarticProof.Geometry

noncomputable section
open scoped BigOperators
open MvPolynomial
namespace LeanProject.Quartic.InteriorFace

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def faceLocalData : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![1,1,-1,0], ![0,0,0,1], ![0,0,1,-1], ![0,-1,0,0]],
    ![![1,1,0,-1], ![0,0,1,0], ![0,-1,0,0], ![0,0,-1,1]],
    ![![1,0,0,-1], ![0,-1,1,0], ![0,0,-1,1], ![0,1,0,0]],
    ![![1,0,-1,0], ![0,-1,0,1], ![0,1,0,0], ![0,0,1,-1]]]

def faceLocalAffine (K i : Fin 4) : Point →ᵃ[ℝ] ℝ :=
  coordinateAffine (faceLocalData K i 0)
    ![faceLocalData K i 1, faceLocalData K i 2, faceLocalData K i 3]

theorem faceLocalLambda_eq_data : ∀ K i,
    faceLocalLambda K i = Boundary.affinePolynomial (faceLocalData K i) := by
  norm_num [Fin.forall_fin_succ, faceLocalLambda, faceLambda, faceVertexIds,
    faceLocalData, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]

theorem faceLocalAffine_eq_eval (K i : Fin 4) (x : Point) :
    faceLocalAffine K i x = MvPolynomial.eval x (faceLocalLambda K i) := by
  simp [faceLocalAffine, faceLocalLambda_eq_data, coordinateAffine_apply,
    Boundary.affinePolynomial_eval, Matrix.cons_val_two,
    add_comm, add_assoc]

theorem faceLocalLambda_vertex : ∀ K i j,
    MvPolynomial.eval (facePatch.vertices K j) (faceLocalLambda K i) =
      if i = j then (1 : ℝ) else 0 := by
  norm_num [Fin.forall_fin_succ, faceLocalLambda_eq_data, Boundary.affinePolynomial_eval,
    faceLocalData, facePatch, faceA, faceB, faceRing, Fin.ext_iff, -Fin.val_eq_zero_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

theorem face_local_eval_nonneg (K i : Fin 4) (x : Point)
    (hx : x ∈ cell facePatch K) :
    0 ≤ MvPolynomial.eval x (faceLocalLambda K i) := by
  simpa only [faceLocalAffine_eq_eval] using
    (affine_nonneg_on_convexHull (facePatch.vertices K) (faceLocalAffine K i)
      (fun j => by
        simpa only [faceLocalAffine_eq_eval, faceLocalLambda_vertex] using
          (show 0 ≤ (if i = j then (1 : ℝ) else 0) from
            ite_nonneg zero_le_one le_rfl)) hx)

theorem faceLocalLambda_sum (K : Fin 4) :
    ∑ i : Fin 4, faceLocalLambda K i = 1 := by
  fin_cases K
  all_goals norm_num [faceLocalLambda_eq_data, Boundary.affinePolynomial, faceLocalData,
    Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

theorem faceLocalLambda_reconstruction (K : Fin 4) (j : Fin 3) :
    ∑ i : Fin 4, C (facePatch.vertices K i j) * faceLocalLambda K i = X j := by
  fin_cases K <;> fin_cases j
  all_goals norm_num [faceLocalLambda_eq_data, Boundary.affinePolynomial, faceLocalData,
    facePatch, faceA, faceB, faceRing, Fin.sum_univ_succ, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, map_ofNat]
  all_goals ring
  all_goals rfl

theorem face_weights_sum (K : Fin 4) (x : Point) :
    ∑ i, MvPolynomial.eval x (faceLocalLambda K i) = 1 := by
  simpa using congrArg (MvPolynomial.eval x) (faceLocalLambda_sum K)

theorem face_weights_reconstruct (K : Fin 4) (x : Point) :
    ∑ i, MvPolynomial.eval x (faceLocalLambda K i) • facePatch.vertices K i = x :=
  funext fun j => by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
      congrArg (MvPolynomial.eval x) (faceLocalLambda_reconstruction K j)

theorem face_cell_iff_local_nonneg (K : Fin 4) (x : Point) :
    x ∈ cell facePatch K ↔ ∀ i, 0 ≤ MvPolynomial.eval x (faceLocalLambda K i) :=
  ⟨fun hx i => face_local_eval_nonneg K i x hx,
    fun h => convexCombination_mem (facePatch.vertices K)
      (fun i => MvPolynomial.eval x (faceLocalLambda K i)) x h
      (face_weights_sum K x) (face_weights_reconstruct K x)⟩

#print axioms face_cell_iff_local_nonneg

end LeanProject.Quartic.InteriorFace
