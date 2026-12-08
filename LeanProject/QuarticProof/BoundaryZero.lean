import LeanProject.QuarticProof.BoundaryTemplates

noncomputable section

namespace LeanProject.Quartic.Boundary

variable {n m : ℕ}

theorem bot_edge_data_eq_zero
    (g : EdgeData (⊥ : Submodule ℝ (Fin m → ℝ))) : g = 0 :=
  Subsingleton.elim _ _

theorem prescribedTrace_bot
    (g : EdgeData (⊥ : Submodule ℝ (Fin m → ℝ))) (i : Fin m) (t : ℝ) :
    prescribedTrace g i t = 0 := by
  rw [bot_edge_data_eq_zero g]
  simp [prescribedTrace]

@[simp] theorem value_zero (K : Fin n) (x : Point) :
    LeanProject.Quartic.value (0 : Field n) K x = 0 := by
  exact funext fun j => map_zero (MvPolynomial.eval x)

theorem quarticLiftRepair_bot (P : Patch n m) :
    QuarticLiftRepairStatement P (⊥ : Submodule ℝ (Fin m → ℝ)) := by
  refine ⟨0, 0, ?_, ?_⟩
  all_goals simp [IsQuarticLift, IsQuarticRepair, IsAdmissibleQuarticField,
    HasDegreeAtMostFour, AgreesOnIntersections, VanishesOnOuterBoundary,
    SupportedOnPreliminaryPatch, HasTargetTrace, HasZeroOtherEdgeTraces,
    HasZeroAllEdgeTraces, divergenceValue, divergence, prescribedTrace_bot]

theorem singleRidge_proved : SingleRidgeStatement :=
  quarticLiftRepair_bot singleRidgePatch

#print axioms singleRidge_proved

end LeanProject.Quartic.Boundary
