import LeanProject.QuarticProof.BoundaryDegrees

noncomputable section
open MvPolynomial
open scoped BigOperators
namespace LeanProject.Quartic

theorem polynomial_substitution_chain (s : Fin 3 → Poly) (p : Poly) (j : Fin 3) :
    pderiv j (aeval s p) =
      ∑ k : Fin 3, aeval s (pderiv k p) * pderiv j (s k) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [pderiv_C]
  | add p q hp hq =>
      simpa only [map_add, add_mul, Finset.sum_add_distrib] using congrArg₂ (· + ·) hp hq
  | mul_X p k hp =>
      fin_cases k <;>
        simp [pderiv_mul, hp, Fin.sum_univ_succ, Pi.single_apply] <;> ring

theorem polynomial_substitution_monomial_degree (s : Fin 3 → Poly)
    (hs : ∀ i, (s i).totalDegree ≤ 1) (d : Fin 3 →₀ ℕ) (r : ℝ) :
    (aeval s (monomial d r)).totalDegree ≤ d.sum (fun _ e => e) := by
  simp only [aeval_monomial, algebraMap_eq, Finsupp.prod, Finsupp.sum]
  exact (totalDegree_mul _ _).trans
    ((Nat.add_le_add (totalDegree_C r).le
      ((totalDegree_finsetProd _ _).trans (Finset.sum_le_sum (fun i _ =>
        (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hs i)))))).trans
        (by simp))

theorem polynomial_substitution_degree (s : Fin 3 → Poly)
    (hs : ∀ i, (s i).totalDegree ≤ 1) (p : Poly) :
    (aeval s p).totalDegree ≤ p.totalDegree := by
  calc
    (aeval s p).totalDegree =
        (∑ d ∈ p.support, aeval s (monomial d (coeff d p))).totalDegree :=
      congrArg totalDegree (by rw [← map_sum, ← p.as_sum])
    _ ≤ p.totalDegree := totalDegree_finsetSum_le (fun d hd =>
      (polynomial_substitution_monomial_degree s hs d _).trans (le_totalDegree hd))

#print axioms polynomial_substitution_chain
#print axioms polynomial_substitution_degree

end LeanProject.Quartic
