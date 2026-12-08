import LeanProject.QuarticProof.InteriorFaceReferenceTraces
import LeanProject.QuarticProof.InteriorFaceAlgebra
import LeanProject.QuarticProof.BodyTraceLinear

noncomputable section
open scoped BigOperators
namespace LeanProject.Quartic.InteriorFace

theorem faceNext_ne (K : Fin 4) : faceNext K ≠ K := by
  fin_cases K <;> norm_num [faceNext, Fin.ext_iff, -Fin.val_eq_zero_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

theorem face_sum_incidence (a : Fin 4 → ℝ) (K : Fin 4) (u : ℝ) :
    (∑ i : Fin 4, a i * (if i = K then u else if i = faceNext K then u else 0)) =
      (a K + a (faceNext K)) * u := by
  have hn := faceNext_ne K
  have he : ∀ i : Fin 4, (if i = K then u else if i = faceNext K then u else 0) =
      (if i = K then u else 0) + (if i = faceNext K then u else 0) := by
    intro i
    by_cases hi : i = K <;> by_cases hj : i = faceNext K <;> simp_all
  simp_rw [he, mul_add, mul_ite, mul_zero]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem faceLift_target (g : EdgeData faceCompatibility) :
    HasTargetTrace facePatch (faceLift g) g := by
  intro K t _
  change (divergenceValueLinearMap K (segmentPoint faceA faceB t)) (faceLift g) =
    prescribedTrace g K t
  simp only [faceLift, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.smulRight_apply, map_sum, map_add, map_smul, smul_eq_mul]
  change (∑ i : Fin 4, (faceCoeffA i g *
    divergenceValue (faceEndpointA i) K (segmentPoint faceA faceB t) + faceCoeffB i g *
    divergenceValue (faceEndpointB i) K (segmentPoint faceA faceB t))) = prescribedTrace g K t
  simp only [faceEndpointA_target, faceEndpointB_target]
  rw [Finset.sum_add_distrib, face_sum_incidence, face_sum_incidence]
  change (faceAlpha K g.1 + faceAlpha (faceNext K) g.1) * ((1-t)^2*t) +
    (faceAlpha K g.2 + faceAlpha (faceNext K) g.2) * ((1-t)*t^2) = prescribedTrace g K t
  rw [faceAlpha_adjacent, faceAlpha_adjacent]
  simp only [prescribedTrace]
  ring

theorem faceLift_other (g : EdgeData faceCompatibility) :
    HasZeroOtherEdgeTraces facePatch (faceLift g) := by
  intro K p q hpq hother t ht
  have hA : ∀ i, divergenceValue (faceEndpointA i) K
      (segmentPoint (facePatch.vertices K p) (facePatch.vertices K q) t) = 0 :=
    fun i => faceEndpointA_other i K p q hpq hother t ht
  have hB : ∀ i, divergenceValue (faceEndpointB i) K
      (segmentPoint (facePatch.vertices K p) (facePatch.vertices K q) t) = 0 :=
    fun i => faceEndpointB_other i K p q hpq hother t ht
  change (divergenceValueLinearMap K
    (segmentPoint (facePatch.vertices K p) (facePatch.vertices K q) t)) (faceLift g) = 0
  simp only [faceLift, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.smulRight_apply, map_sum, map_add, map_smul, smul_eq_mul]
  change (∑ i : Fin 4, (faceCoeffA i g * divergenceValue (faceEndpointA i) K
    (segmentPoint (facePatch.vertices K p) (facePatch.vertices K q) t) +
    faceCoeffB i g * divergenceValue (faceEndpointB i) K
    (segmentPoint (facePatch.vertices K p) (facePatch.vertices K q) t))) = 0
  simp only [hA, hB, mul_zero, add_zero, Finset.sum_const_zero]

#print axioms faceLift_target
#print axioms faceLift_other

end LeanProject.Quartic.InteriorFace
