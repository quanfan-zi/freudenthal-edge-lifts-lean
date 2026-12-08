import LeanProject.AlgebraicProof.DominoFieldCore
import LeanProject.AlgebraicProof.ReferenceDominoDirections

noncomputable section
open LeanProject.Quartic
namespace LeanProject.Algebraic

theorem bodyDomino_single_eq : ∀ i : Fin 6,
    dominoSingle 0 1 (weightedBodyNode i) (bodyDominoSingleSlot i) =
      bodyDominoSingleNode i := by
  norm_num [Fin.forall_fin_succ, dominoSingle, bodyDominoSingleSlot,
    bodyDominoSingleNode, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]

theorem bodyDomino_plus_slot_tangent (i : Fin 6) :
    polyDirectional (bodyDominoDirection i)
      (bodyLambda (weightedBodyPlus i)
        (dominoSingle 0 1 (weightedBodyNode i) (bodyDominoSingleSlot i))) = 0 := by
  rw [bodyDomino_single_eq]
  exact bodyDomino_plus_tangent i

theorem bodyDomino_minus_slot_tangent (i : Fin 6) :
    polyDirectional (bodyDominoDirection i)
      (bodyLambda (weightedBodyMinus i)
        (dominoSingle 0 1 (weightedBodyNode i) (bodyDominoSingleSlot i))) = 0 := by
  rw [bodyDomino_single_eq]
  exact bodyDomino_minus_tangent i

#print axioms bodyDomino_plus_slot_tangent
#print axioms bodyDomino_minus_slot_tangent

end LeanProject.Algebraic
