import LeanProject.AlgebraicProof.DominoMoments
import LeanProject.AlgebraicProof.DominoRegularity
import LeanProject.QuarticProof.BodyTraceLinear

noncomputable section
namespace LeanProject.Algebraic
open LeanProject.Quartic

namespace WeightedFacePair
variable {n m v : ℕ} {P : Patch n m} {lam : Fin n → Fin v → Poly}
  {a b c : Fin v} {K L : Fin n}

/-- A normalized quintic domino with actual Lebesgue moments `+1` and `-1`. -/
def dominoCertificate (D : WeightedFacePair P lam a b c K L)
    (G : DominoNodalData P lam a b c) (s : Fin 3) (d : Point)
    (hK : polyDirectional d (lam K (dominoSingle a b c s)) = 0)
    (hL : polyDirectional d (lam L (dominoSingle a b c s)) = 0)
    (hn : dominoFlux D d ≠ 0) : DominoCertificate P K L where
  field := normalizedDominoField D s d
  admissible := (admissiblePolynomialSubmodule P 5).smul_mem (1260/dominoFlux D d)
    (quinticDominoAt_admissible G s d)
  edges := (allEdgeZeroSubmodule P).smul_mem (1260/dominoFlux D d)
    (quinticDominoAt_edges D G s d hK hL)
  outside := by
    intro J hJK hJL
    change (1260/dominoFlux D d) • (quinticDominoAt lam a b c s d J) = 0
    rw [quinticDominoAt_outside D s d J hJK hJL, smul_zero]
  moment := D.normalized_moments s d hn

end WeightedFacePair

#print axioms WeightedFacePair.dominoCertificate

end LeanProject.Algebraic
