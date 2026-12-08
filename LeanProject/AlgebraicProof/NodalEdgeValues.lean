import LeanProject.AlgebraicProof.Fields

noncomputable section
open LeanProject.Quartic

namespace LeanProject.Algebraic

def vectorEdgeZeroSubmodule {n m : ℕ} (P : Patch n m) : Submodule ℝ (Field n) where
  carrier := {v | VanishesVectorOnEdges P v}
  zero_mem' := fun _ _ _ _ _ _ => funext fun _ => map_zero (MvPolynomial.eval _)
  add_mem' hv hw := fun K i j hij t ht =>
    (Boundary.field_value_add _ _ K _).trans
      ((congrArg₂ (fun a b : Point => a+b) (hv K i j hij t ht)
        (hw K i j hij t ht)).trans (add_zero 0))
  smul_mem' c _ hv := fun K i j hij t ht =>
    (Boundary.field_value_smul c _ K _).trans
      ((congrArg (fun a : Point => c • a) (hv K i j hij t ht)).trans (smul_zero c))

theorem weighted_support_of_cut {n m : ℕ} (P : Patch n m) (b : Fin n → Poly)
    (v : Field n) (hv : SupportedOnPreliminaryPatch P v)
    (hcut : ∀ K, K ∉ Set.range P.targetCells → b K = 0 ∨ K ∉ P.preliminaryCells)
    (r : ℕ) (hr : 0 < r) :
    SupportedOnTargetStar P (mulField (fun K => b K ^ r) v) :=
  fun K hK => (hcut K hK).elim
    (fun hb => by simp [mulField, hb, zero_pow (Nat.ne_zero_of_lt hr), funext_iff])
    (fun hp => by simp [mulField, hv K hp, funext_iff])

theorem three_nodes_missing_endpoint {w : ℕ} (a b c u v : Fin w)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (u ≠ a ∧ v ≠ a) ∨ (u ≠ b ∧ v ≠ b) ∨ (u ≠ c ∧ v ≠ c) := by
  grind

def nodalEdgeValue {w : ℕ} (u v a : Fin w) (t : ℝ) : ℝ :=
  (1-t) * (if u = a then 1 else 0) + t * (if v = a then 1 else 0)

theorem nodalEdgeValue_eq_zero {w : ℕ} (u v a : Fin w) (t : ℝ)
    (hu : u ≠ a) (hv : v ≠ a) : nodalEdgeValue u v a t = 0 := by
  simp [nodalEdgeValue, hu, hv]

theorem nodalEdgeValue_three_zero {w : ℕ} (a b c u v : Fin w) (t : ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    nodalEdgeValue u v a t = 0 ∨ nodalEdgeValue u v b t = 0 ∨
      nodalEdgeValue u v c t = 0 :=
  (three_nodes_missing_endpoint a b c u v hab hac hbc).elim
    (fun h => Or.inl (nodalEdgeValue_eq_zero u v a t h.1 h.2))
    (fun h => h.elim
      (fun h => Or.inr (Or.inl (nodalEdgeValue_eq_zero u v b t h.1 h.2)))
      (fun h => Or.inr (Or.inr (nodalEdgeValue_eq_zero u v c t h.1 h.2))))

theorem faceField_vector_zero_on_edge {n m w : ℕ} (P : Patch n m)
    (lam : Fin n → Fin w → Poly) (ids : Fin n → Fin 4 → Fin w)
    (he : ∀ K i j a t,
      MvPolynomial.eval (segmentPoint (P.vertices K i) (P.vertices K j) t) (lam K a) =
        nodalEdgeValue (ids K i) (ids K j) a t)
    (a b c : Fin w) (d : Point) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (K : Fin n) (i j : Fin 4) (t : ℝ) :
    value (faceField lam a b c d) K
      (segmentPoint (P.vertices K i) (P.vertices K j) t) = 0 :=
  (Boundary.faceField_value lam a b c d K _).trans
    ((congrArg (fun r : ℝ => r • d)
      (scalar_face_zero _ _ _
        (by simpa only [he] using
          nodalEdgeValue_three_zero a b c (ids K i) (ids K j) t hab hac hbc))).trans
      (zero_smul ℝ d))

end LeanProject.Algebraic
