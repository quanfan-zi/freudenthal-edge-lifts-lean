import LeanProject.QuarticLiftRepair
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace LeanProject.Quartic

theorem isCompact_cell {n m : ℕ} (P : Patch n m) (K : Fin n) :
    IsCompact (cell P K) := by
  exact (Set.finite_range _).isCompact_convexHull ℝ

theorem polynomial_integrableOn_cell {n m : ℕ} (P : Patch n m) (K : Fin n)
    (p : Poly) : IntegrableOn (fun x : Point => MvPolynomial.eval x p) (cell P K) := by
  exact p.continuous_eval.continuousOn.integrableOn_compact (isCompact_cell P K)

theorem divergence_add {n : ℕ} (v w : Field n) (K : Fin n) :
    divergence (v + w) K = divergence v K + divergence w K := by
  simp [divergence, Pi.add_apply, map_add, Finset.sum_add_distrib]

def orderedRegion : Set Point :=
  {x | 0 ≤ x 2 ∧ x 2 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1}

def iteratedOrderedIntegral (f : Point → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..x, ∫ z in (0 : ℝ)..y, f ![x, y, z]

theorem iteratedOrderedIntegral_one : iteratedOrderedIntegral (fun _ => 1) = 1 / 6 := by
  norm_num [iteratedOrderedIntegral, integral_pow, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div, integral_id]

def pointProdEquiv : Point ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

theorem pointProdEquiv_measurePreserving : MeasurePreserving pointProdEquiv := by
  exact ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)

theorem pointProdEquiv_symm_apply (p : ℝ × (ℝ × ℝ)) :
    pointProdEquiv.symm p = ![p.1, p.2.1, p.2.2] := by
  simp [pointProdEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, MeasurableEquiv.prodCongr,
    MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo]
  exact congrArg
    (fun q : Fin 0 → ℝ =>
      (Fin.cons p.1 (Fin.cons p.2.1 (Fin.cons p.2.2 q)) : Point))
    (Matrix.empty_eq (finZeroElim : Fin 0 → ℝ))

theorem integral_pointProdEquiv (f : Point → ℝ) :
    (∫ x : Point, f x) = ∫ p : ℝ × (ℝ × ℝ), f ![p.1, p.2.1, p.2.2] := by
  simpa only [pointProdEquiv_symm_apply] using
    ((pointProdEquiv_measurePreserving.symm).integral_comp' f).symm

theorem integrable_pointProdEquiv (f : Point → ℝ) (hf : Integrable f) :
    Integrable (fun p : ℝ × (ℝ × ℝ) => f ![p.1, p.2.1, p.2.2]) := by
  simpa only [Function.comp_def, pointProdEquiv_symm_apply] using
    ((pointProdEquiv_measurePreserving.symm).integrable_comp_emb
      pointProdEquiv.symm.measurableEmbedding).mpr hf

theorem integral_point_eq_iterated (f : Point → ℝ) (hf : Integrable f) :
    (∫ p : Point, f p) = ∫ x : ℝ, ∫ y : ℝ, ∫ z : ℝ, f ![x, y, z] := by
  exact (integral_pointProdEquiv f).trans
    ((integral_prod _ (integrable_pointProdEquiv f hf)).trans
      (integral_congr_ae ((integrable_pointProdEquiv f hf).prod_right_ae.mono
        (fun x hx => integral_prod _ hx))))

theorem measurableSet_orderedRegion : MeasurableSet orderedRegion := by
  exact ((isClosed_le continuous_const (continuous_apply 2)).inter
    ((isClosed_le (continuous_apply 2) (continuous_apply 1)).inter
      ((isClosed_le (continuous_apply 1) (continuous_apply 0)).inter
        (isClosed_le (continuous_apply 0) continuous_const)))).measurableSet

theorem mem_orderedRegion_iff (x y z : ℝ) :
    ![x, y, z] ∈ orderedRegion ↔
      (x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) x) ∧
        z ∈ Set.Icc (0 : ℝ) y := by
  change (0 ≤ z ∧ z ≤ y ∧ y ≤ x ∧ x ≤ 1) ↔
    (((0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ x)) ∧ (0 ≤ z ∧ z ≤ y))
  grind

def nestedOrderedIndicator (f : Point → ℝ) (x y z : ℝ) : ℝ :=
  (Set.Icc (0 : ℝ) 1).indicator
    (fun x => (Set.Icc (0 : ℝ) x).indicator
      (fun y => (Set.Icc (0 : ℝ) y).indicator (fun z => f ![x, y, z]) z) y) x

theorem ordered_indicator (f : Point → ℝ) (x y z : ℝ) :
    orderedRegion.indicator f ![x, y, z] = nestedOrderedIndicator f x y z := by
  simp [nestedOrderedIndicator, Set.indicator, mem_orderedRegion_iff, ite_and]

theorem iterated_ordered_indicator (f : Point → ℝ) :
    (∫ x : ℝ, ∫ y : ℝ, ∫ z : ℝ, orderedRegion.indicator f ![x, y, z]) =
      ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) x,
        ∫ z in Set.Icc (0 : ℝ) y, f ![x, y, z] := by
  simp_rw [ordered_indicator, nestedOrderedIndicator, integral_indicator₂,
    integral_indicator measurableSet_Icc]

theorem integral_orderedRegion_eq_setIntegrals (f : Point → ℝ)
    (hf : IntegrableOn f orderedRegion) :
    (∫ p in orderedRegion, f p) =
      ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) x,
        ∫ z in Set.Icc (0 : ℝ) y, f ![x, y, z] := by
  exact (integral_indicator measurableSet_orderedRegion).symm.trans
    ((integral_point_eq_iterated (orderedRegion.indicator f)
      (hf.integrable_indicator measurableSet_orderedRegion)).trans
        (iterated_ordered_indicator f))

theorem setIntegral_Icc_eq_intervalIntegral (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) :
    (∫ x in Set.Icc a b, f x) = ∫ x in a..b, f x := by
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

theorem middleSetIntegral_eq_intervalIntegral (f : Point → ℝ) (x : ℝ) (hx : 0 ≤ x) :
    (∫ y in Set.Icc (0 : ℝ) x, ∫ z in Set.Icc (0 : ℝ) y, f ![x, y, z]) =
      ∫ y in (0 : ℝ)..x, ∫ z in (0 : ℝ)..y, f ![x, y, z] := by
  exact (setIntegral_congr_fun measurableSet_Icc (fun y hy =>
    setIntegral_Icc_eq_intervalIntegral (fun z => f ![x, y, z]) 0 y hy.1)).trans
      (setIntegral_Icc_eq_intervalIntegral _ 0 x hx)

theorem nestedSetIntegral_eq_iteratedOrderedIntegral (f : Point → ℝ) :
    (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) x,
      ∫ z in Set.Icc (0 : ℝ) y, f ![x, y, z]) = iteratedOrderedIntegral f := by
  exact (setIntegral_congr_fun measurableSet_Icc (fun x hx =>
    middleSetIntegral_eq_intervalIntegral f x hx.1)).trans
      (setIntegral_Icc_eq_intervalIntegral _ 0 1 zero_le_one)

theorem integral_orderedRegion_eq_iterated (f : Point → ℝ)
    (hf : IntegrableOn f orderedRegion) :
    (∫ p in orderedRegion, f p) = iteratedOrderedIntegral f := by
  exact (integral_orderedRegion_eq_setIntegrals f hf).trans
    (nestedSetIntegral_eq_iteratedOrderedIntegral f)

theorem divergence_smul {n : ℕ} (r : ℝ) (v : Field n) (K : Fin n) :
    divergence (r • v) K = r • divergence v K := by
  simp [divergence, Pi.smul_apply, Derivation.map_smul, Finset.smul_sum]

theorem moments_add_apply {n m : ℕ} (P : Patch n m) (v w : Field n) (K : Fin n) :
    moments P (v + w) K = moments P v K + moments P w K := by
  simpa only [moments, divergenceValue, divergence_add, map_add] using
    integral_add (polynomial_integrableOn_cell P K (divergence v K))
      (polynomial_integrableOn_cell P K (divergence w K))

theorem moments_smul_apply {n m : ℕ} (P : Patch n m) (r : ℝ) (v : Field n) (K : Fin n) :
    moments P (r • v) K = r * moments P v K := by
  simpa only [moments, divergenceValue, divergence_smul, MvPolynomial.smul_eval,
    smul_eq_mul] using
      (integral_smul (μ := volume.restrict (cell P K)) r
        (fun x : Point => MvPolynomial.eval x (divergence v K)))

theorem moments_add {n m : ℕ} (P : Patch n m) (v w : Field n) :
    moments P (v + w) = moments P v + moments P w := by
  exact funext (moments_add_apply P v w)

theorem moments_smul {n m : ℕ} (P : Patch n m) (r : ℝ) (v : Field n) :
    moments P (r • v) = r • moments P v := by
  exact funext (moments_smul_apply P r v)

def momentsLinearMap {n m : ℕ} (P : Patch n m) : Field n →ₗ[ℝ] (Fin n → ℝ) where
  toFun := moments P
  map_add' := moments_add P
  map_smul' := moments_smul P

#print axioms integral_orderedRegion_eq_iterated
#print axioms moments_add
#print axioms moments_smul
#print axioms iteratedOrderedIntegral_one

end LeanProject.Quartic
