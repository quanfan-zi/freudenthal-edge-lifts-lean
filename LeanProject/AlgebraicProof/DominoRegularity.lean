import LeanProject.AlgebraicProof.DominoFieldCore
import LeanProject.AlgebraicProof.DominoDifferentiation

noncomputable section
open MvPolynomial
namespace LeanProject.Algebraic
open LeanProject.Quartic

variable {n m v : ℕ} {P : Patch n m} {lam : Fin n → Fin v → Poly}
variable {a b c : Fin v} {K L : Fin n}

def dominoSquaredLeft (a b _c : Fin v) (s : Fin 3) : Fin v := ![b,a,a] s
def dominoSquaredRight (_a b c : Fin v) (s : Fin 3) : Fin v := ![c,c,b] s

theorem domino_scalar_factorization (J : Fin n) (s : Fin 3) :
    lam J a*lam J b*lam J c*dominoMultiplier lam a b c s J =
      lam J (dominoSingle a b c s)*lam J (dominoSquaredLeft a b c s)^2*
        lam J (dominoSquaredRight a b c s)^2 := by
  fin_cases s
  all_goals dsimp [dominoMultiplier, dominoSingle, dominoSquaredLeft, dominoSquaredRight]
  all_goals ring

theorem quinticDominoAt_value (s : Fin 3) (d : Point) (J : Fin n) (x : Point) :
    value (quinticDominoAt lam a b c s d) J x =
      (MvPolynomial.eval x (lam J (dominoSingle a b c s))*
        MvPolynomial.eval x (lam J (dominoSquaredLeft a b c s))^2*
        MvPolynomial.eval x (lam J (dominoSquaredRight a b c s))^2) • d := by
  ext j
  exact (congrArg (fun q : Poly => MvPolynomial.eval x (C (d j)*q))
    (domino_scalar_factorization J s)).trans (by simp [smul_eq_mul, mul_comm])

theorem quinticDominoAt_agrees (G : DominoNodalData P lam a b c) (s : Fin 3) (d : Point) :
    AgreesOnIntersections P (quinticDominoAt lam a b c s d) :=
  fun K L x hx hy => by
    simp only [quinticDominoAt_value,
      G.agrees K L (dominoSingle a b c s) x hx hy,
      G.agrees K L (dominoSquaredLeft a b c s) x hx hy,
      G.agrees K L (dominoSquaredRight a b c s) x hx hy]

theorem quinticDominoAt_outer_zero (G : DominoNodalData P lam a b c) (s : Fin 3) (d : Point) :
    VanishesOnOuterBoundary P (quinticDominoAt lam a b c s d) :=
  fun J x hx hf => funext fun j => by
    simp [value, quinticDominoAt, tripleDirectionField, scalarDirectionField,
      G.boundary J x hx hf]

theorem quinticDominoAt_admissible (G : DominoNodalData P lam a b c) (s : Fin 3) (d : Point) :
    IsAdmissiblePolynomialField P 5 (quinticDominoAt lam a b c s d) :=
  ⟨quinticDominoAt_degree G.degree s d, quinticDominoAt_agrees G s d,
    quinticDominoAt_outer_zero G s d⟩

theorem domino_selected_distinct (G : DominoNodalData P lam a b c) (s : Fin 3) :
    dominoSingle a b c s ≠ dominoSquaredLeft a b c s ∧
    dominoSingle a b c s ≠ dominoSquaredRight a b c s ∧
    dominoSquaredLeft a b c s ≠ dominoSquaredRight a b c s :=
  Fin.cases ⟨G.ab, G.ac, G.bc⟩
    (Fin.cases ⟨G.ab.symm, G.bc, G.ac⟩
      (Fin.cases ⟨G.ac.symm, G.bc.symm, G.ab⟩ (fun i => Fin.elim0 i))) s

theorem domino_selected_edge_zero (G : DominoNodalData P lam a b c) (s : Fin 3)
    (J : Fin n) (i j : Fin 4) (t : ℝ) :
    MvPolynomial.eval (segmentPoint (P.vertices J i) (P.vertices J j) t)
        (lam J (dominoSingle a b c s)) = 0 ∨
    MvPolynomial.eval (segmentPoint (P.vertices J i) (P.vertices J j) t)
        (lam J (dominoSquaredLeft a b c s)) = 0 ∨
    MvPolynomial.eval (segmentPoint (P.vertices J i) (P.vertices J j) t)
        (lam J (dominoSquaredRight a b c s)) = 0 := by
  simpa only [G.edge_value] using
    nodalEdgeValue_three_zero (dominoSingle a b c s) (dominoSquaredLeft a b c s)
      (dominoSquaredRight a b c s) (G.ids J i) (G.ids J j) t
      (domino_selected_distinct G s).1 (domino_selected_distinct G s).2.1
      (domino_selected_distinct G s).2.2

theorem quinticDominoAt_divergence (s : Fin 3) (d : Point) (J : Fin n) :
    divergence (quinticDominoAt lam a b c s d) J =
      polyDirectional d (lam J (dominoSingle a b c s)*
        lam J (dominoSquaredLeft a b c s)^2*lam J (dominoSquaredRight a b c s)^2) :=
  (divergence_scalarDirectionField _ d J).trans
    (congrArg (polyDirectional d) (domino_scalar_factorization J s))

theorem quinticDominoAt_edge_of_tangent (G : DominoNodalData P lam a b c)
    (s : Fin 3) (d : Point) (J : Fin n)
    (htan : polyDirectional d (lam J (dominoSingle a b c s)) = 0)
    (i j : Fin 4) (t : ℝ) :
    divergenceValue (quinticDominoAt lam a b c s d) J
      (segmentPoint (P.vertices J i) (P.vertices J j) t) = 0 :=
  (congrArg (MvPolynomial.eval _) (quinticDominoAt_divergence s d J)).trans
    (domino_directional_eval_zero d _ _ _ _ htan (domino_selected_edge_zero G s J i j t))

theorem quinticDominoAt_edges (D : WeightedFacePair P lam a b c K L)
    (G : DominoNodalData P lam a b c) (s : Fin 3) (d : Point)
    (hK : polyDirectional d (lam K (dominoSingle a b c s)) = 0)
    (hL : polyDirectional d (lam L (dominoSingle a b c s)) = 0) :
    HasZeroAllEdgeTraces P (quinticDominoAt lam a b c s d) :=
  fun J i j _ t _ =>
    (eq_or_ne J K).elim
      (fun h => h.symm ▸ quinticDominoAt_edge_of_tangent G s d K hK i j t)
      (fun hJK => (eq_or_ne J L).elim
        (fun h => h.symm ▸ quinticDominoAt_edge_of_tangent G s d L hL i j t)
        (fun hJL => by
          simp [divergenceValue, divergence, quinticDominoAt_outside D s d J hJK hJL]))

#print axioms quinticDominoAt_admissible
#print axioms quinticDominoAt_edge_of_tangent
#print axioms quinticDominoAt_edges

end LeanProject.Algebraic
