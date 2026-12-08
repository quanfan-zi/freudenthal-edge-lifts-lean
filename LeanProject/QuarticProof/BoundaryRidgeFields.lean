import LeanProject.QuarticProof.BoundaryTemplates
import LeanProject.QuarticProof.BodyAdmissibility

noncomputable section

namespace LeanProject.Quartic.Boundary

/-- The source of the appendix ridge patch before the cyclic rotation. -/
def ridgeSourcePatch : Patch 8 2 where
  vertices := bodyCapVertices
  A := bodyA
  B := ringVertices 2
  targetCells := ⟨![2,1], by decide⟩
  preliminaryCells := {1,2,3}

def ridgeSourceVstar : Field 8 :=
  bodyFaceA 2 (dirX + dirY) - bodyFaceA 3 dirZ

def ridgeSourceCommonA : Field 8 := bodyFaceA 2 (dirX + dirY + dirZ)

def ridgeSourceEndpointB0 : Field 8 := faceField bodyLambda 4 0 1 dirX

def ridgeSourceEndpointB1 : Field 8 := faceField bodyLambda 4 0 1 dirZ

def ridgeCoefficientA (i : Fin 2) :
    EdgeData (⊤ : Submodule ℝ (Fin 2 → ℝ)) →ₗ[ℝ] ℝ where
  toFun := fun g => (g.1 : Fin 2 → ℝ) i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ridgeCoefficientB (i : Fin 2) :
    EdgeData (⊤ : Submodule ℝ (Fin 2 → ℝ)) →ₗ[ℝ] ℝ where
  toFun := fun g => (g.2 : Fin 2 → ℝ) i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ridgeSourceLift :
    EdgeData (⊤ : Submodule ℝ (Fin 2 → ℝ)) →ₗ[ℝ] Field 8 :=
  (ridgeCoefficientA 0 - ridgeCoefficientA 1).smulRight ridgeSourceVstar +
    (ridgeCoefficientA 1).smulRight ridgeSourceCommonA +
    (ridgeCoefficientB 0).smulRight ridgeSourceEndpointB0 +
    (ridgeCoefficientB 1).smulRight ridgeSourceEndpointB1

theorem ridgeSourceVstar_body_admissible :
    IsAdmissibleQuarticField bodyCapPatch ridgeSourceVstar :=
  admissible_sub bodyCapPatch (bodyFaceA_admissible 2 (dirX + dirY))
    (bodyFaceA_admissible 3 dirZ)

theorem ridgeSourceCommonA_body_admissible :
    IsAdmissibleQuarticField bodyCapPatch ridgeSourceCommonA :=
  bodyFaceA_admissible 2 (dirX + dirY + dirZ)

theorem ridgeSourceEndpointB0_body_admissible :
    IsAdmissibleQuarticField bodyCapPatch ridgeSourceEndpointB0 :=
  bodyFaceField_admissible 4 0 1 dirX (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))

theorem ridgeSourceEndpointB1_body_admissible :
    IsAdmissibleQuarticField bodyCapPatch ridgeSourceEndpointB1 :=
  bodyFaceField_admissible 4 0 1 dirZ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))

#print axioms ridgeSourceVstar_body_admissible

end LeanProject.Quartic.Boundary
