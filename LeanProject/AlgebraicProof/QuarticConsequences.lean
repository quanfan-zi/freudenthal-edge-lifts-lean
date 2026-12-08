import LeanProject.AlgebraicProof.ReferenceWeightData
import LeanProject.QuarticProof.BodyTraceSum
import LeanProject.QuarticProof.FieldStructure

noncomputable section
namespace LeanProject.Algebraic
open LeanProject.Quartic

variable {n m : ℕ} {P : Patch n m} {S : Submodule ℝ (Fin m → ℝ)}
variable {L R : EdgeData S →ₗ[ℝ] Field n}

theorem repair_target_zero (W : ReferenceWeightData P S L)
    (hR : IsQuarticRepair P S L R) (g : EdgeData S) (i : Fin m) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    divergenceValue (R g) (P.targetCells i) (segmentPoint P.A P.B t) = 0 :=
  match W.target_vertices i with
  | ⟨a,b,hab,ha,hb⟩ =>
    (congrArg (divergenceValue (R g) (P.targetCells i))
      (congrArg₂ (fun x y : Point => segmentPoint x y t) ha hb)).symm.trans
        ((hR g).2.1 (P.targetCells i) a b hab t ht)

theorem corrected_quartic_properties (W : ReferenceWeightData P S L)
    (hL : IsQuarticLift P S L) (hR : IsQuarticRepair P S L R) (g : EdgeData S) :
    IsAdmissibleQuarticField P (correctedLift L R g) ∧
    HasTargetTrace P (correctedLift L R g) g ∧
    HasZeroOtherEdgeTraces P (correctedLift L R g) ∧
    moments P (correctedLift L R g) = 0 :=
  ⟨admissible_sub P (hL g).1 (hR g).1,
    (fun i t ht => ((divergenceValueLinearMap (P.targetCells i)
      (segmentPoint P.A P.B t)).map_sub (L g) (R g)).trans
        ((congrArg₂ (· - ·) ((hL g).2.2.1 i t ht) (repair_target_zero W hR g i t ht)).trans
          (sub_zero _))),
    (otherEdgeZeroSubmodule P).sub_mem (hL g).2.2.2
      (fun K i j hij _ t ht => (hR g).2.1 K i j hij t ht),
    ((momentsLinearMap P).map_sub (L g) (R g)).trans
      ((congrArg (fun z => moments P (L g) - z) (hR g).2.2).trans (sub_self _))⟩

#print axioms corrected_quartic_properties
end LeanProject.Algebraic
