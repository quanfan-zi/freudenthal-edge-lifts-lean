import LeanProject.QuarticProof.BodyFields

namespace LeanProject.Quartic

theorem body_six_eta (z : Fin 6 → ℝ) :
    z = ![z 0, z 1, z 2, z 3, z 4, z 5] := by
  funext i
  fin_cases i
  all_goals rfl

#print axioms body_six_eta

end LeanProject.Quartic
