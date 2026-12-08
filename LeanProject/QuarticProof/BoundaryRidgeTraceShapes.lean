import LeanProject.QuarticProof.RidgeMomentData
import LeanProject.QuarticProof.BodyBubbleEdges

noncomputable section
open MvPolynomial
namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def ridgeReferenceEdgeA (r : Fin 2) : Poly :=
  (bodyLocalLambda 0 0)^2 * bodyLocalLambda 0 (Fin.natAdd 2 r)
def ridgeReferenceEdgeB (r : Fin 2) : Poly :=
  bodyLocalLambda 0 0 * (bodyLocalLambda 0 (Fin.natAdd 2 r))^2

def ridgeReferenceData : Fin 4 → Fin 8 → Poly :=
  ![![0, -2*referenceBubble 2, ridgeReferenceEdgeA 0-2*referenceBubble 3,
      2*referenceBubble 3, 0,0,0,0],
    ![0, ridgeReferenceEdgeA 1-2*referenceBubble 2,
      ridgeReferenceEdgeA 0-2*referenceBubble 3, 0,0,0,0,0],
    ![0, -2*referenceBubble 2, ridgeReferenceEdgeB 0, 0,0,0,0,0],
    ![0, ridgeReferenceEdgeB 1, -2*referenceBubble 3, 0,0,0,0,0]]

theorem ridgeSourcePullbackData_shape (i : Fin 4) (K : Fin 8) :
    ridgeSourcePullbackData i K = ridgeReferenceData i K := by
  fin_cases i <;> fin_cases K
  all_goals norm_num [ridgeSourcePullbackData, ridgeReferenceData, bodyCxyz,
    ridgeReferenceEdgeA, ridgeReferenceEdgeB, referenceBubble, bodyLocalLambda,
    Fin.natAdd, map_ofNat, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, body_cons_val_five, body_cons_val_six, body_cons_val_seven,
    Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

theorem ridgeReferenceFactor_other (r : Fin 2) (p q : Fin 4) (t : ℝ)
    (h : ¬ ((p = 0 ∧ q = Fin.natAdd 2 r) ∨ (p = Fin.natAdd 2 r ∧ q = 0))) :
    MvPolynomial.eval (segmentPoint (bodyCapVertices 0 p) (bodyCapVertices 0 q) t)
      (bodyLocalLambda 0 0) *
    MvPolynomial.eval (segmentPoint (bodyCapVertices 0 p) (bodyCapVertices 0 q) t)
      (bodyLocalLambda 0 (Fin.natAdd 2 r)) = 0 := by
  fin_cases r <;> fin_cases p <;> fin_cases q
  all_goals norm_num [Fin.natAdd, Fin.ext_iff, -Fin.val_eq_zero_iff] at h
  all_goals norm_num [bodyLocalLambda_on_segment, Fin.natAdd, Fin.ext_iff,
    -Fin.val_eq_zero_iff]

theorem ridgeReferenceEdgeA_other (r : Fin 2) (p q : Fin 4) (t : ℝ)
    (h : ¬ ((p = 0 ∧ q = Fin.natAdd 2 r) ∨ (p = Fin.natAdd 2 r ∧ q = 0))) :
    MvPolynomial.eval (segmentPoint (bodyCapVertices 0 p) (bodyCapVertices 0 q) t)
      (ridgeReferenceEdgeA r) = 0 := by
  simp only [ridgeReferenceEdgeA, map_mul, map_pow]
  rw [pow_two, mul_assoc, ridgeReferenceFactor_other r p q t h, mul_zero]

theorem ridgeReferenceEdgeB_other (r : Fin 2) (p q : Fin 4) (t : ℝ)
    (h : ¬ ((p = 0 ∧ q = Fin.natAdd 2 r) ∨ (p = Fin.natAdd 2 r ∧ q = 0))) :
    MvPolynomial.eval (segmentPoint (bodyCapVertices 0 p) (bodyCapVertices 0 q) t)
      (ridgeReferenceEdgeB r) = 0 := by
  simp only [ridgeReferenceEdgeB, map_mul, map_pow]
  rw [pow_two, ← mul_assoc, ridgeReferenceFactor_other r p q t h, zero_mul]

#print axioms ridgeSourcePullbackData_shape
#print axioms ridgeReferenceEdgeA_other
#print axioms ridgeReferenceEdgeB_other

end LeanProject.Quartic.Boundary
