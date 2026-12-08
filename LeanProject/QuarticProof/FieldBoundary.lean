import LeanProject.QuarticProof.FieldStructure

noncomputable section

namespace LeanProject.Quartic

variable {n m v : ℕ}

def BoundaryCoordinatePairZero (P : Patch n m) (lam : Fin n → Fin v → Poly)
    (a b : Fin v) : Prop :=
  ∀ K x, x ∈ cell P K → x ∈ frontier (region P) →
    MvPolynomial.eval x (lam K a) = 0 ∨ MvPolynomial.eval x (lam K b) = 0

theorem coordinate_zero_of_three {ι : Type*} (f : ι → ℝ) (u a b c : ι)
    (hz : f u = 0) (hm : u = a ∨ u = b ∨ u = c) :
    f a = 0 ∨ f b = 0 ∨ f c = 0 := by
  exact hm.elim (fun h => Or.inl (h ▸ hz))
    (fun h => h.elim (fun h => Or.inr (Or.inl (h ▸ hz)))
      (fun h => Or.inr (Or.inr (h ▸ hz))))

theorem scalar_face_zero (a b c : ℝ) (h : a = 0 ∨ b = 0 ∨ c = 0) :
    a ^ 2 * b * c = 0 := by
  exact h.elim (fun h => by simp [h])
    (fun h => h.elim (fun h => by simp [h]) (fun h => by simp [h]))

theorem faceField_outer_zero_of_pair (P : Patch n m)
    (lam : Fin n → Fin v → Poly) (u w a b c : Fin v) (d : Point)
    (hp : BoundaryCoordinatePairZero P lam u w)
    (hu : u = a ∨ u = b ∨ u = c) (hw : w = a ∨ w = b ∨ w = c) :
    VanishesOnOuterBoundary P (faceField lam a b c d) := by
  exact fun K x hx hf =>
    let q := fun i => MvPolynomial.eval x (lam K i)
    let hz := (hp K x hx hf).elim
      (fun h => coordinate_zero_of_three q u a b c h hu)
      (fun h => coordinate_zero_of_three q w a b c h hw)
    (Boundary.faceField_value lam a b c d K x).trans
      ((congrArg (fun r : ℝ => r • d) (scalar_face_zero (q a) (q b) (q c) hz)).trans
        (zero_smul ℝ d))

theorem edgeField_value {n v : ℕ} (lam : Fin n → Fin v → Poly)
    (a b : Fin v) (d : Point) (K : Fin n) (x : Point) :
    LeanProject.Quartic.value (edgeField lam a b d) K x =
      ((MvPolynomial.eval x (lam K a)) ^ 2 *
        (MvPolynomial.eval x (lam K b)) ^ 2) • d := by
  exact funext fun _ => by
    simp [LeanProject.Quartic.value, edgeField, mul_comm, mul_left_comm]

theorem scalar_edge_zero (a b : ℝ) (h : a = 0 ∨ b = 0) : a ^ 2 * b ^ 2 = 0 := by
  exact h.elim (fun h => by simp [h]) (fun h => by simp [h])

theorem edgeField_outer_zero_of_pair (P : Patch n m)
    (lam : Fin n → Fin v → Poly) (a b : Fin v) (d : Point)
    (hp : BoundaryCoordinatePairZero P lam a b) :
    VanishesOnOuterBoundary P (edgeField lam a b d) := by
  exact fun K x hx hf => (edgeField_value lam a b d K x).trans
    ((congrArg (fun r : ℝ => r • d)
      (scalar_edge_zero (MvPolynomial.eval x (lam K a))
        (MvPolynomial.eval x (lam K b)) (hp K x hx hf))).trans (zero_smul ℝ d))

end LeanProject.Quartic
