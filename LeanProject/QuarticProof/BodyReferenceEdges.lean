import LeanProject.QuarticProof.IntegralAffine
import LeanProject.QuarticProof.BodyFields

noncomputable section
open scoped BigOperators
namespace LeanProject.Quartic

theorem tetraAffine_segmentPoint (v : Fin 4 → Point) (a b : Point) (t : ℝ) :
    tetraAffine v (segmentPoint a b t) =
      segmentPoint (tetraAffine v a) (tetraAffine v b) t := by
  funext j
  simp [tetraAffine, segmentPoint, smul_eq_mul]
  ring

#print axioms tetraAffine_segmentPoint

theorem tetraAffine_reference_vertex (v : Fin 4 → Point) (i : Fin 4) :
    tetraAffine v (bodyCapVertices 0 i) = v i := by
  fin_cases i
  all_goals funext j
  all_goals simp [tetraAffine, bodyCapVertices, bodyA, bodyB, ringVertices,
    smul_eq_mul, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

theorem eval_tetraPullback_edge (v : Fin 4 → Point) (p : Poly)
    (i j : Fin 4) (t : ℝ) :
    MvPolynomial.eval (segmentPoint (bodyCapVertices 0 i) (bodyCapVertices 0 j) t)
      (tetraPullback v p) =
      MvPolynomial.eval (segmentPoint (v i) (v j) t) p := by
  rw [eval_tetraPullback, tetraAffine_segmentPoint,
    tetraAffine_reference_vertex, tetraAffine_reference_vertex]

#print axioms eval_tetraPullback_edge
end LeanProject.Quartic



