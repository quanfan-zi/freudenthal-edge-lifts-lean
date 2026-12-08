import LeanProject.QuarticLiftRepair
import Mathlib.Algebra.MvPolynomial.CommRing
import LeanProject.QuarticProof.BodyFields

noncomputable section

namespace LeanProject.Quartic.Boundary

theorem degree_add_le {p q : Poly} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) :
    (p + q).totalDegree ≤ d :=
  (MvPolynomial.totalDegree_add p q).trans (max_le hp hq)

theorem degree_sub_le {p q : Poly} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) :
    (p - q).totalDegree ≤ d :=
  (MvPolynomial.totalDegree_sub p q).trans (max_le hp hq)

theorem degree_mul_le {p q : Poly} {a b : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) :
    (p * q).totalDegree ≤ a + b :=
  (MvPolynomial.totalDegree_mul p q).trans (Nat.add_le_add hp hq)

theorem degree_pow_le {p : Poly} {d : ℕ}
    (hp : p.totalDegree ≤ d) (k : ℕ) :
    (p ^ k).totalDegree ≤ k * d :=
  (MvPolynomial.totalDegree_pow p k).trans (Nat.mul_le_mul_left k hp)

theorem degree_smul_le {p : Poly} {d : ℕ}
    (hp : p.totalDegree ≤ d) (c : ℝ) :
    (c • p).totalDegree ≤ d :=
  (MvPolynomial.totalDegree_smul_le c p).trans hp

theorem degree_face_monomial_le {p q r : Poly}
    (hp : p.totalDegree ≤ 1) (hq : q.totalDegree ≤ 1) (hr : r.totalDegree ≤ 1) :
    (p ^ 2 * q * r).totalDegree ≤ 4 :=
  degree_mul_le (degree_mul_le (degree_pow_le hp 2) hq) hr

theorem degree_edge_monomial_le {p q : Poly}
    (hp : p.totalDegree ≤ 1) (hq : q.totalDegree ≤ 1) :
    (p ^ 2 * q ^ 2).totalDegree ≤ 4 :=
  degree_mul_le (degree_pow_le hp 2) (degree_pow_le hq 2)

theorem faceField_degree {n v : ℕ} (lam : Fin n → Fin v → Poly)
    (h : ∀ K i, (lam K i).totalDegree ≤ 1) (a b c : Fin v) (d : Point) :
    HasDegreeAtMostFour (faceField lam a b c d) :=
  fun K j => degree_mul_le
    (degree_mul_le
      (degree_mul_le (MvPolynomial.totalDegree_C (σ := Fin 3) (d j)).le
        (degree_pow_le (h K a) 2)) (h K b)) (h K c)

theorem edgeField_degree {n v : ℕ} (lam : Fin n → Fin v → Poly)
    (h : ∀ K i, (lam K i).totalDegree ≤ 1) (a b : Fin v) (d : Point) :
    HasDegreeAtMostFour (edgeField lam a b d) :=
  fun K j => degree_mul_le
    (degree_mul_le (MvPolynomial.totalDegree_C (σ := Fin 3) (d j)).le
      (degree_pow_le (h K a) 2)) (degree_pow_le (h K b) 2)

theorem field_degree_add {n : ℕ} {v w : Field n}
    (hv : HasDegreeAtMostFour v) (hw : HasDegreeAtMostFour w) :
    HasDegreeAtMostFour (v + w) :=
  fun K j => degree_add_le (hv K j) (hw K j)

theorem field_degree_sub {n : ℕ} {v w : Field n}
    (hv : HasDegreeAtMostFour v) (hw : HasDegreeAtMostFour w) :
    HasDegreeAtMostFour (v - w) :=
  fun K j => degree_sub_le (hv K j) (hw K j)

theorem field_degree_smul {n : ℕ} {v : Field n}
    (hv : HasDegreeAtMostFour v) (c : ℝ) :
    HasDegreeAtMostFour (c • v) :=
  fun K j => degree_smul_le (hv K j) c

@[simp] theorem degree_one_sub_X (i : Fin 3) :
    ((1 : Poly) - MvPolynomial.X i).totalDegree ≤ 1 :=
  degree_sub_le (by simp) (MvPolynomial.totalDegree_X i).le

@[simp] theorem degree_X_sub_X (i j : Fin 3) :
    ((MvPolynomial.X i : Poly) - MvPolynomial.X j).totalDegree ≤ 1 :=
  degree_sub_le (MvPolynomial.totalDegree_X i).le (MvPolynomial.totalDegree_X j).le

@[simp] theorem degree_X_sub_one (i : Fin 3) :
    ((MvPolynomial.X i : Poly) - 1).totalDegree ≤ 1 :=
  degree_sub_le (MvPolynomial.totalDegree_X i).le (by simp)

@[simp] theorem degree_one_add_X_sub_X (i j : Fin 3) :
    ((1 + MvPolynomial.X i - MvPolynomial.X j : Poly)).totalDegree ≤ 1 :=
  degree_sub_le (degree_add_le (by simp) (MvPolynomial.totalDegree_X i).le)
    (MvPolynomial.totalDegree_X j).le

theorem bodyLocalLambda_degree :
    ∀ K i, (bodyLocalLambda K i).totalDegree ≤ 1 := by
  simp [bodyLocalLambda, Fin.forall_fin_succ]

theorem matchedLambda_degree {n k v : ℕ}
    (lam : Fin n → Fin k → Poly) (ids : Fin n → Fin k → Fin v)
    (h : ∀ K i, (lam K i).totalDegree ≤ 1) (K : Fin n) (a : Fin v) :
    (∑ i : Fin k, if ids K i = a then lam K i else 0).totalDegree ≤ 1 :=
  MvPolynomial.totalDegree_finsetSum_le (fun i _ =>
    if hi : ids K i = a then by simpa only [if_pos hi] using h K i
    else by simp only [if_neg hi, MvPolynomial.totalDegree_zero, Nat.zero_le])

theorem field_value_add {n : ℕ} (v w : Field n) (K : Fin n) (x : Point) :
    LeanProject.Quartic.value (v + w) K x =
      LeanProject.Quartic.value v K x + LeanProject.Quartic.value w K x :=
  funext fun _ => map_add (MvPolynomial.eval x) _ _

theorem field_value_smul {n : ℕ} (c : ℝ) (v : Field n) (K : Fin n) (x : Point) :
    LeanProject.Quartic.value (c • v) K x = c • LeanProject.Quartic.value v K x :=
  funext fun j => MvPolynomial.smul_eval x (v K j) c

theorem faceField_value {n v : ℕ} (lam : Fin n → Fin v → Poly)
    (a b c : Fin v) (d : Point) (K : Fin n) (x : Point) :
    LeanProject.Quartic.value (faceField lam a b c d) K x =
      ((MvPolynomial.eval x (lam K a)) ^ 2 *
        MvPolynomial.eval x (lam K b) * MvPolynomial.eval x (lam K c)) • d :=
  funext fun _ => by
    simp [LeanProject.Quartic.value, faceField, mul_comm, mul_left_comm]

theorem agrees_add {n m : ℕ} (P : Patch n m) {v w : Field n}
    (hv : AgreesOnIntersections P v) (hw : AgreesOnIntersections P w) :
    AgreesOnIntersections P (v + w) :=
  fun K L x hx hy => (field_value_add v w K x).trans
    ((congrArg₂ (fun a b : Point => a + b) (hv K L x hx hy) (hw K L x hx hy)).trans
      (field_value_add v w L x).symm)

theorem agrees_smul {n m : ℕ} (P : Patch n m) {v : Field n}
    (hv : AgreesOnIntersections P v) (c : ℝ) :
    AgreesOnIntersections P (c • v) :=
  fun K L x hx hy => (field_value_smul c v K x).trans
    ((congrArg (fun a : Point => c • a) (hv K L x hx hy)).trans
      (field_value_smul c v L x).symm)

theorem outer_zero_add {n m : ℕ} (P : Patch n m) {v w : Field n}
    (hv : VanishesOnOuterBoundary P v) (hw : VanishesOnOuterBoundary P w) :
    VanishesOnOuterBoundary P (v + w) :=
  fun K x hx hf => (field_value_add v w K x).trans
    ((congrArg₂ (fun a b : Point => a + b) (hv K x hx hf) (hw K x hx hf)).trans
      (add_zero 0))

theorem outer_zero_smul {n m : ℕ} (P : Patch n m) {v : Field n}
    (hv : VanishesOnOuterBoundary P v) (c : ℝ) :
    VanishesOnOuterBoundary P (c • v) :=
  fun K x hx hf => (field_value_smul c v K x).trans
    ((congrArg (fun a : Point => c • a) (hv K x hx hf)).trans (smul_zero c))

theorem admissible_add {n m : ℕ} (P : Patch n m) {v w : Field n}
    (hv : IsAdmissibleQuarticField P v) (hw : IsAdmissibleQuarticField P w) :
    IsAdmissibleQuarticField P (v + w) :=
  ⟨field_degree_add hv.1 hw.1, agrees_add P hv.2.1 hw.2.1,
    outer_zero_add P hv.2.2 hw.2.2⟩

theorem admissible_smul {n m : ℕ} (P : Patch n m) {v : Field n}
    (hv : IsAdmissibleQuarticField P v) (c : ℝ) :
    IsAdmissibleQuarticField P (c • v) :=
  ⟨field_degree_smul hv.1 c, agrees_smul P hv.2.1 c, outer_zero_smul P hv.2.2 c⟩

theorem admissible_zero {n m : ℕ} (P : Patch n m) :
    IsAdmissibleQuarticField P (0 : Field n) :=
  ⟨fun _ _ => by simp,
    (fun _ _ _ _ _ => rfl),
    (fun _ x _ _ => funext fun _ => map_zero (MvPolynomial.eval x))⟩

theorem admissible_sum {n m : ℕ} {ι : Type*} (P : Patch n m)
    (s : Finset ι) (v : ι → Field n)
    (h : ∀ i ∈ s, IsAdmissibleQuarticField P (v i)) :
    IsAdmissibleQuarticField P (s.sum v) :=
  Finset.sum_induction v (IsAdmissibleQuarticField P)
    (fun _ _ => admissible_add P) (admissible_zero P) h

end LeanProject.Quartic.Boundary
