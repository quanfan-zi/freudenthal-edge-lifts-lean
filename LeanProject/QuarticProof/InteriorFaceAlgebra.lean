import LeanProject.QuarticProof.InteriorFaceFields

noncomputable section
open scoped BigOperators
namespace LeanProject.Quartic.InteriorFace

theorem faceAlpha_adjacent (i : Fin 4) (z : faceCompatibility) :
    faceAlpha i z + faceAlpha (faceNext i) z = (z : Fin 4 → ℝ) i := by
  have hz := faceCompatibility_eq z
  simp only [faceAlpha_apply]
  fin_cases i
  · change ((z : Fin 4 → ℝ) 3 + 2*(z : Fin 4 → ℝ) 0 - (z : Fin 4 → ℝ) 1)/4 +
      ((z : Fin 4 → ℝ) 0 + 2*(z : Fin 4 → ℝ) 1 - (z : Fin 4 → ℝ) 2)/4 =
      (z : Fin 4 → ℝ) 0
    linarith only [hz]
  · change ((z : Fin 4 → ℝ) 0 + 2*(z : Fin 4 → ℝ) 1 - (z : Fin 4 → ℝ) 2)/4 +
      ((z : Fin 4 → ℝ) 1 + 2*(z : Fin 4 → ℝ) 2 - (z : Fin 4 → ℝ) 3)/4 =
      (z : Fin 4 → ℝ) 1
    linarith only [hz]
  · change ((z : Fin 4 → ℝ) 1 + 2*(z : Fin 4 → ℝ) 2 - (z : Fin 4 → ℝ) 3)/4 +
      ((z : Fin 4 → ℝ) 2 + 2*(z : Fin 4 → ℝ) 3 - (z : Fin 4 → ℝ) 0)/4 =
      (z : Fin 4 → ℝ) 2
    linarith only [hz]
  · change ((z : Fin 4 → ℝ) 2 + 2*(z : Fin 4 → ℝ) 3 - (z : Fin 4 → ℝ) 0)/4 +
      ((z : Fin 4 → ℝ) 3 + 2*(z : Fin 4 → ℝ) 0 - (z : Fin 4 → ℝ) 1)/4 =
      (z : Fin 4 → ℝ) 3
    linarith only [hz]

#print axioms faceAlpha_adjacent

end LeanProject.Quartic.InteriorFace
