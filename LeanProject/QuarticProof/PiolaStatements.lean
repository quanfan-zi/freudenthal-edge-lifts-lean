import LeanProject.QuarticProof.Piola

noncomputable section
open MeasureTheory
namespace LeanProject.Quartic

variable {n m : ℕ}

theorem affinePatch_isTargetEdge (P : Patch n m) (e : Point ≃ᵃ[ℝ] Point)
    (K : Fin n) (i j : Fin 4) :
    IsTargetEdge (affinePatch P e) K i j ↔ IsTargetEdge P K i j := by
  simp only [IsTargetEdge, affinePatch, e.injective.eq_iff]

theorem piola_all_edges_zero (P : Patch n m) (e : Point ≃ᵃ[ℝ] Point)
    (v : Field n) (hv : HasZeroAllEdgeTraces P v) :
    HasZeroAllEdgeTraces (affinePatch P e) (piolaField e v) := by
  exact fun K i j hij t ht =>
    (congrArg (divergenceValue (piolaField e v) K)
      (affine_segment e (P.vertices K i) (P.vertices K j) t).symm).trans
        ((piola_divergenceValue e v K _).trans (hv K i j hij t ht))

theorem piola_other_edges_zero (P : Patch n m) (e : Point ≃ᵃ[ℝ] Point)
    (v : Field n) (hv : HasZeroOtherEdgeTraces P v) :
    HasZeroOtherEdgeTraces (affinePatch P e) (piolaField e v) := by
  exact fun K i j hij htarget t ht =>
    (congrArg (divergenceValue (piolaField e v) K)
      (affine_segment e (P.vertices K i) (P.vertices K j) t).symm).trans
        ((piola_divergenceValue e v K _).trans
          (hv K i j hij (fun h => htarget ((affinePatch_isTargetEdge P e K i j).mpr h)) t ht))

theorem piola_target_trace (P : Patch n m) (S : Submodule ℝ (Fin m → ℝ))
    (e : Point ≃ᵃ[ℝ] Point) (v : Field n) (g : EdgeData S)
    (hv : HasTargetTrace P v g) : HasTargetTrace (affinePatch P e) (piolaField e v) g := by
  exact fun i t ht =>
    (congrArg (divergenceValue (piolaField e v) (P.targetCells i))
      (affine_segment e P.A P.B t).symm).trans
        ((piola_divergenceValue e v (P.targetCells i) _).trans (hv i t ht))

theorem piola_support (P : Patch n m) (e : Point ≃ᵃ[ℝ] Point)
    (v : Field n) (hv : SupportedOnPreliminaryPatch P v) :
    SupportedOnPreliminaryPatch (affinePatch P e) (piolaField e v) := by
  intro K hK
  ext i
  simp [piolaField, hv K hK]

theorem piola_moments (P : Patch n m) (e : Point ≃ᵃ[ℝ] Point)
    (hdet : |LinearMap.det e.toAffineMap.linear| = 1) (v : Field n) :
    moments (affinePatch P e) (piolaField e v) = moments P v := by
  funext K
  calc
    _ = ∫ y in e '' cell P K, divergenceValue (piolaField e v) K y := by
      rw [moments, affinePatch_cell]
    _ = ∫ x in cell P K, divergenceValue (piolaField e v) K (e x) :=
      (affine_measurePreserving_of_abs_det_one e.toAffineMap hdet).setIntegral_image_emb
        (affine_measurableEmbedding_of_det_ne_zero e.toAffineMap
          (fun hz => by
            rw [hz, abs_zero] at hdet
            exact zero_ne_one hdet)) _ _
    _ = _ := by simp only [piola_divergenceValue, moments]

theorem piola_isLift (P : Patch n m) (S : Submodule ℝ (Fin m → ℝ))
    (e : Point ≃ᵃ[ℝ] Point) (L : EdgeData S →ₗ[ℝ] Field n)
    (hL : IsQuarticLift P S L) :
    IsQuarticLift (affinePatch P e) S ((piolaMap e).comp L) := by
  exact fun g => ⟨piola_admissible P e (L g) (hL g).1,
    piola_support P e (L g) (hL g).2.1,
    piola_target_trace P S e (L g) g (hL g).2.2.1,
    piola_other_edges_zero P e (L g) (hL g).2.2.2⟩

theorem piola_isRepair (P : Patch n m) (S : Submodule ℝ (Fin m → ℝ))
    (e : Point ≃ᵃ[ℝ] Point) (hdet : |LinearMap.det e.toAffineMap.linear| = 1)
    (L R : EdgeData S →ₗ[ℝ] Field n) (hR : IsQuarticRepair P S L R) :
    IsQuarticRepair (affinePatch P e) S ((piolaMap e).comp L) ((piolaMap e).comp R) := by
  exact fun g => ⟨piola_admissible P e (R g) (hR g).1,
    piola_all_edges_zero P e (R g) (hR g).2.1,
    (piola_moments P e hdet (R g)).trans
      ((hR g).2.2.trans (piola_moments P e hdet (L g)).symm)⟩

theorem quarticStatement_affine (P : Patch n m) (S : Submodule ℝ (Fin m → ℝ))
    (e : Point ≃ᵃ[ℝ] Point) (hdet : |LinearMap.det e.toAffineMap.linear| = 1)
    (h : QuarticLiftRepairStatement P S) : QuarticLiftRepairStatement (affinePatch P e) S := by
  rcases h with ⟨L, R, hL, hR⟩
  exact ⟨(piolaMap e).comp L, (piolaMap e).comp R,
    piola_isLift P S e L hL, piola_isRepair P S e hdet L R hR⟩

#print axioms piola_all_edges_zero
#print axioms piola_moments
#print axioms quarticStatement_affine

end LeanProject.Quartic
