import LeanProject.AlgebraicProof.Fields
import LeanProject.QuarticProof.BodyTraceSum

noncomputable section
open scoped BigOperators
namespace LeanProject.Algebraic
open LeanProject.Quartic

variable {n m : ℕ}

theorem divergence_mulField (q : Fin n → Poly) (v : Field n) (K : Fin n) :
    divergence (mulField q v) K = q K * divergence v K +
      ∑ j : Fin 3, MvPolynomial.pderiv j (q K) * v K j := by
  simp [divergence, mulField, MvPolynomial.pderiv_mul, Finset.sum_add_distrib,
    Finset.mul_sum, add_comm]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem eval_component_zero (v : Field n) (K : Fin n) (x : Point)
    (hv : value v K x = 0) (j : Fin 3) : MvPolynomial.eval x (v K j) = 0 :=
  congrFun hv j

theorem divergenceValue_mulField_of_value_zero (q : Fin n → Poly) (v : Field n)
    (K : Fin n) (x : Point) (hv : value v K x = 0) :
    divergenceValue (mulField q v) K x =
      MvPolynomial.eval x (q K) * divergenceValue v K x := by
  simp only [divergenceValue, divergence_mulField, map_add, map_mul, map_sum,
    eval_component_zero v K x hv, mul_zero, Finset.sum_const_zero, add_zero]

theorem mulField_other_edges (P : Patch n m) (q : Fin n → Poly) (v : Field n)
    (hz : VanishesVectorOnEdges P v) (he : HasZeroOtherEdgeTraces P v) :
    HasZeroOtherEdgeTraces P (mulField q v) :=
  fun K i j hij hn t ht =>
    (divergenceValue_mulField_of_value_zero q v K _ (hz K i j hij t ht)).trans
      ((congrArg (fun z : ℝ => MvPolynomial.eval
        (segmentPoint (P.vertices K i) (P.vertices K j) t) (q K) * z)
          (he K i j hij hn t ht)).trans (mul_zero _))

theorem powScalar_degree (b : Fin n → Poly) (hb : ∀ K, (b K).totalDegree ≤ 1)
    (r : ℕ) (K : Fin n) : (b K ^ r).totalDegree ≤ r :=
  (MvPolynomial.totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left r (hb K)).trans_eq (Nat.mul_one r))

theorem mulPower_admissible (P : Patch n m) (b : Fin n → Poly)
    (hb : ∀ K, (b K).totalDegree ≤ 1)
    (hc : ∀ K L x, x ∈ cell P K → x ∈ cell P L →
      MvPolynomial.eval x (b K) = MvPolynomial.eval x (b L))
    (r : ℕ) (v : Field n) (hv : IsAdmissibleQuarticField P v) :
    IsAdmissiblePolynomialField P (r+4) (mulField (fun K => b K ^ r) v) :=
  ⟨mulField_degree _ _ (powScalar_degree b hb r) hv.1,
    mulField_agrees P _ v (fun K L x hx hy =>
      (map_pow (MvPolynomial.eval x) (b K) r).trans
        ((congrArg (· ^ r) (hc K L x hx hy)).trans
          (map_pow (MvPolynomial.eval x) (b L) r).symm)) hv.2.1,
    mulField_outer_zero P _ v hv.2.2⟩

#print axioms divergenceValue_mulField_of_value_zero
#print axioms mulPower_admissible
end LeanProject.Algebraic
