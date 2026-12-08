import LeanProject.QuarticLiftRepair

/-! Explicit reference regions from Appendix A of the formal 4.0 manuscript. -/

noncomputable section

namespace LeanProject.Quartic.Boundary

def singleRidgePatch : Patch 1 1 where
  vertices := ![![![2, 0, 0], ![2, 0, 1], ![1, 0, 0], ![2, 1, 1]]]
  A := ![2, 0, 0]
  B := ![2, 0, 1]
  targetCells := Function.Embedding.refl _
  preliminaryCells := {0}

def SingleRidgeStatement : Prop :=
  QuarticLiftRepairStatement singleRidgePatch ⊥

def diagonalCompatibility : Submodule ℝ (Fin 2 → ℝ) :=
  LinearMap.ker
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)

def boundaryDiagonalPatch : Patch 2 2 where
  vertices := ![
    ![![0, 0, 0], ![0, 0, 1], ![0, 1, 1], ![1, 1, 1]],
    ![![0, 0, 0], ![0, 1, 0], ![0, 1, 1], ![1, 1, 1]]]
  A := ![0, 0, 0]
  B := ![0, 1, 1]
  targetCells := Function.Embedding.refl _
  preliminaryCells := {0, 1}

def BoundaryDiagonalStatement : Prop :=
  QuarticLiftRepairStatement boundaryDiagonalPatch diagonalCompatibility

def boundaryCoordinatePatch : Patch 6 3 where
  vertices := ![
    ![![0, 0, 1], ![1, 1, 2], ![1, 0, 1], ![1, 0, 2]],
    ![![1, 0, 1], ![2, 1, 2], ![1, 1, 2], ![1, 0, 2]],
    ![![1, 0, 1], ![2, 1, 2], ![2, 0, 2], ![1, 0, 2]],
    ![![0, 0, 1], ![1, 1, 1], ![1, 1, 2], ![1, 0, 1]],
    ![![0, 0, 1], ![1, 1, 2], ![1, 0, 2], ![0, 0, 2]],
    ![![1, 0, 1], ![1, 1, 1], ![2, 1, 2], ![1, 1, 2]]]
  A := ![1, 0, 1]
  B := ![1, 0, 2]
  targetCells := Fin.castLEEmb (by decide : 3 ≤ 6)
  preliminaryCells := {0, 1, 2}

def BoundaryCoordinateStatement : Prop :=
  QuarticLiftRepairStatement boundaryCoordinatePatch ⊤

def ridgeRotation (x : Point) : Point := ![x 2, x 0, x 1]

def doubleRidgePatch : Patch 8 2 where
  vertices := fun K i => ridgeRotation (bodyCapVertices K i)
  A := ![0, 0, 0]
  B := ![0, 0, 1]
  targetCells :=
    ⟨![2, 1], by decide⟩
  preliminaryCells := {1, 2, 3}

def DoubleRidgeStatement : Prop :=
  QuarticLiftRepairStatement doubleRidgePatch ⊤

end LeanProject.Quartic.Boundary
