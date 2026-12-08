import LeanProject.AlgebraicProof.NodalAffine
import LeanProject.AlgebraicProof.NodalEdgeValues

noncomputable section
open scoped BigOperators
open LeanProject.Quartic
open MvPolynomial

namespace LeanProject.Algebraic

theorem bodyLambda_vertex (K : Fin 8) (i : Fin 4) (a : Fin 9) :
    MvPolynomial.eval (bodyCapVertices K i) (bodyLambda K a) =
      if bodyVertexIds K i = a then 1 else 0 := by
  simpa only [bodyLambda, map_sum, apply_ite, bodyLocalLambda_at_vertex,
    map_zero, ite_true] using
    (Finset.sum_eq_single i
      (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) hji => by simp [hji])
      (by simp) :
      (∑ j : Fin 4, if bodyVertexIds K j = a then
        (if j = i then (1 : ℝ) else 0) else 0) =
        (if bodyVertexIds K i = a then (if i = i then (1 : ℝ) else 0) else 0))

theorem bodyLambda_nodal_edge (K : Fin 8) (i j : Fin 4) (a : Fin 9) (t : ℝ) :
    MvPolynomial.eval (segmentPoint (bodyCapVertices K i) (bodyCapVertices K j) t)
      (bodyLambda K a) = nodalEdgeValue (bodyVertexIds K i) (bodyVertexIds K j) a t := by
  simp only [bodyLambda_on_segment, bodyLambda_vertex, nodalEdgeValue]

theorem coordinateLambda_nodal_edge (K : Fin 6) (i j : Fin 4) (a : Fin 8) (t : ℝ) :
    MvPolynomial.eval (segmentPoint (Boundary.boundaryCoordinatePatch.vertices K i)
      (Boundary.boundaryCoordinatePatch.vertices K j) t) (Boundary.coordinateLambda K a) =
      nodalEdgeValue (Boundary.coordinateVertexIds K i) (Boundary.coordinateVertexIds K j) a t := by
  simp only [coordinateLambda_on_segment, Boundary.coordinateLambda_vertex, nodalEdgeValue]

theorem affinePolynomial_affine_eval (q : Fin 4 → ℝ) (x : Point) :
    coordinateAffine (q 0) ![q 1,q 2,q 3] x =
      MvPolynomial.eval x (Boundary.affinePolynomial q) := by
  simp [coordinateAffine_apply, Boundary.affinePolynomial_eval,
    Matrix.cons_val_two, add_comm, add_assoc]

theorem affinePolynomial_on_segment (q : Fin 4 → ℝ) (x y : Point) (t : ℝ) :
    MvPolynomial.eval (segmentPoint x y t) (Boundary.affinePolynomial q) =
      (1-t) * MvPolynomial.eval x (Boundary.affinePolynomial q) +
        t * MvPolynomial.eval y (Boundary.affinePolynomial q) :=
  polynomial_on_segment_of_affine _ (coordinateAffine (q 0) ![q 1,q 2,q 3])
    (affinePolynomial_affine_eval q) x y t

theorem faceLambda_on_segment (x y : Point) (t : ℝ) : ∀ K a,
    MvPolynomial.eval (segmentPoint x y t) (InteriorFace.faceLambda K a) =
      (1-t) * MvPolynomial.eval x (InteriorFace.faceLambda K a) +
        t * MvPolynomial.eval y (InteriorFace.faceLambda K a) := by
  norm_num [Fin.forall_fin_succ, InteriorFace.faceLambda, affinePolynomial_on_segment,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]

theorem faceLambda_vertex : ∀ K i a,
    MvPolynomial.eval (InteriorFace.facePatch.vertices K i) (InteriorFace.faceLambda K a) =
      if InteriorFace.faceVertexIds K i = a then 1 else 0 := by
  norm_num [Fin.forall_fin_succ, InteriorFace.faceLambda, InteriorFace.faceVertexIds,
    InteriorFace.facePatch, InteriorFace.faceA, InteriorFace.faceB, InteriorFace.faceRing,
    Boundary.affinePolynomial, Fin.ext_iff, -Fin.val_eq_zero_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]

theorem faceLambda_nodal_edge (K : Fin 4) (i j : Fin 4) (a : Fin 6) (t : ℝ) :
    MvPolynomial.eval (segmentPoint (InteriorFace.facePatch.vertices K i)
      (InteriorFace.facePatch.vertices K j) t) (InteriorFace.faceLambda K a) =
      nodalEdgeValue (InteriorFace.faceVertexIds K i) (InteriorFace.faceVertexIds K j) a t := by
  simp only [faceLambda_on_segment, faceLambda_vertex, nodalEdgeValue]

#print axioms bodyLambda_nodal_edge
#print axioms coordinateLambda_nodal_edge
#print axioms faceLambda_nodal_edge

end LeanProject.Algebraic
