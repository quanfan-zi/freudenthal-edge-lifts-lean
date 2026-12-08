import LeanProject.QuarticProof.BodyGlobalCoordinates
import LeanProject.QuarticProof.BodyOperators

noncomputable section
namespace LeanProject.Quartic

def bodySupportSubmodule : Submodule ℝ (Field 8) where
  carrier := SupportedOnPreliminaryPatch bodyCapPatch
  zero_mem' := fun K hK => rfl
  add_mem' := fun hv hw K hK =>
    (congrArg₂ (· + ·) (hv K hK) (hw K hK)).trans (add_zero 0)
  smul_mem' := fun r v hv K hK =>
    (congrArg (r • ·) (hv K hK)).trans (smul_zero r)

theorem body_lambdaA_cap : ∀ K : Fin 8, K ∉ bodyCapPatch.preliminaryCells →
    bodyLambda K 0 = 0 := by
  norm_num [Fin.forall_fin_succ, Fin.ext_iff, -Fin.val_eq_zero_iff, bodyCapPatch, bodyLambda_expanded,
    bodyLambdaExpanded, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]

theorem bodyFaceA_supported (i : Fin 6) (d : Point) :
    SupportedOnPreliminaryPatch bodyCapPatch (bodyFaceA i d) := by
  intro K hK
  ext j
  simp [bodyFaceA, faceField, body_lambdaA_cap K hK]

theorem bodyFaceB_supported (i : Fin 6) (d : Point) :
    SupportedOnPreliminaryPatch bodyCapPatch (bodyFaceB i d) := by
  intro K hK
  ext j
  simp [bodyFaceB, faceField, body_lambdaA_cap K hK]

theorem bodyEndpointA_supported : ∀ i : Fin 6, SupportedOnPreliminaryPatch bodyCapPatch (bodyEndpointA i) :=
  Fin.cases (bodySupportSubmodule.sub_mem (bodyFaceA_supported 0 dirX) (bodyFaceA_supported 5 dirZ))
    (Fin.cases (bodySupportSubmodule.sub_mem (bodyFaceA_supported 2 dirY) (bodyFaceA_supported 3 dirZ))
      (Fin.cases (bodyFaceA_supported 3 dirZ)
        (Fin.cases (bodyFaceA_supported 3 dirY)
          (Fin.cases (bodySupportSubmodule.sub_mem (bodyFaceA_supported 4 dirZ) (bodyFaceA_supported 3 dirY))
            (Fin.cases (bodyFaceA_supported 5 dirZ) (fun i => Fin.elim0 i))))))

theorem bodyEndpointB_supported : ∀ i : Fin 6, SupportedOnPreliminaryPatch bodyCapPatch (bodyEndpointB i) :=
  Fin.cases (bodySupportSubmodule.neg_mem (bodyFaceB_supported 0 dirY))
    (Fin.cases (bodySupportSubmodule.neg_mem (bodyFaceB_supported 2 dirX))
      (Fin.cases (bodySupportSubmodule.neg_mem (bodyFaceB_supported 2 dirZ))
        (Fin.cases (bodySupportSubmodule.neg_mem (bodyFaceB_supported 4 dirY))
          (Fin.cases (bodySupportSubmodule.neg_mem (bodyFaceB_supported 4 dirX))
            (Fin.cases (bodySupportSubmodule.neg_mem (bodyFaceB_supported 0 dirZ)) (fun i => Fin.elim0 i))))))

theorem bodyLift_supported (g : BodyData) :
    SupportedOnPreliminaryPatch bodyCapPatch (bodyLift g) := by
  rw [bodyLift_apply]
  exact bodySupportSubmodule.sum_mem (fun i _ =>
    bodySupportSubmodule.add_mem
      (bodySupportSubmodule.smul_mem _ (bodyEndpointA_supported i))
      (bodySupportSubmodule.smul_mem _ (bodyEndpointB_supported i)))

#print axioms bodyLift_supported
end LeanProject.Quartic


