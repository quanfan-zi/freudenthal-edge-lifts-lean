import LeanProject.QuarticProof.BodyBubbleData
import LeanProject.QuarticProof.LocalGeometry

noncomputable section
open MvPolynomial
namespace LeanProject.Quartic
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

theorem referenceBubble_on_edge (t : ℝ) : ∀ (b i j : Fin 4),
    MvPolynomial.eval
      (segmentPoint (bodyCapVertices 0 i) (bodyCapVertices 0 j) t)
      (referenceBubble b) = 0 := by
  norm_num [Fin.forall_fin_succ, referenceBubble, bodyLocalLambda_on_segment,
    Fin.ext_iff, -Fin.val_eq_zero_iff, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]

#print axioms referenceBubble_on_edge

end LeanProject.Quartic

