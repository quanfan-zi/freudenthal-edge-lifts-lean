import LeanProject.QuarticProof.IntegralAffine
import LeanProject.QuarticProof.BoundaryDegrees

noncomputable section
open scoped BigOperators
namespace LeanProject.Quartic

variable {n m : ℕ}

def affinePatch (P : Patch n m) (e : Point ≃ᵃ[ℝ] Point) : Patch n m where
  vertices := fun K i => e (P.vertices K i)
  A := e P.A
  B := e P.B
  targetCells := P.targetCells
  preliminaryCells := P.preliminaryCells

theorem affinePatch_cell (P : Patch n m) (e : Point ≃ᵃ[ℝ] Point) (K : Fin n) :
    cell (affinePatch P e) K = e '' cell P K := by
  simpa only [cell, affinePatch, ← Set.range_comp', Function.comp_def] using
    (e.toAffineMap.image_convexHull (Set.range (P.vertices K))).symm

theorem affinePatch_region (P : Patch n m) (e : Point ≃ᵃ[ℝ] Point) :
    region (affinePatch P e) = e '' region P := by
  simp only [region, affinePatch_cell, Set.image_iUnion]

theorem affinePatch_mem_cell (P : Patch n m) (e : Point ≃ᵃ[ℝ] Point)
    (K : Fin n) (x : Point) :
    e x ∈ cell (affinePatch P e) K ↔ x ∈ cell P K := by
  rw [affinePatch_cell]
  exact e.injective.mem_set_image

theorem affinePatch_mem_frontier (P : Patch n m) (e : Point ≃ᵃ[ℝ] Point)
    (x : Point) :
    e x ∈ frontier (region (affinePatch P e)) ↔ x ∈ frontier (region P) := by
  have hh := e.toHomeomorphOfFiniteDimensional.image_frontier (region P)
  change e '' frontier (region P) = frontier (e '' region P) at hh
  rw [affinePatch_region, ← hh]
  exact e.injective.mem_set_image

theorem affine_segment (e : Point ≃ᵃ[ℝ] Point) (a b : Point) (t : ℝ) :
    e (segmentPoint a b t) = segmentPoint (e a) (e b) t :=
  funext (fun j => affine_segmentPoint
    ((LinearMap.proj j : Point →ₗ[ℝ] ℝ).toAffineMap.comp e.toAffineMap) a b t)

def affineCoordinatePolynomial (f : Point →ᵃ[ℝ] Point) (j : Fin 3) : Poly :=
  (∑ i : Fin 3, MvPolynomial.C (f.linear (Pi.single i 1) j) * MvPolynomial.X i) +
    MvPolynomial.C (f 0 j)

theorem affine_linear_coordinates (f : Point →ₗ[ℝ] Point) (x : Point) (j : Fin 3) :
    ∑ i : Fin 3, f (Pi.single i 1) j * x i = f x j := by
  have hx : x = ∑ i : Fin 3, x i • Pi.single i 1 := by
    ext k
    simp [Pi.single_apply]
  calc
    _ = ∑ i : Fin 3, x i * f (Pi.single i 1) j :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    _ = f (∑ i : Fin 3, x i • Pi.single i 1) j := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    _ = f x j := congrArg (fun y : Point => f y j) hx.symm

theorem eval_affineCoordinatePolynomial (f : Point →ᵃ[ℝ] Point)
    (x : Point) (j : Fin 3) :
    MvPolynomial.eval x (affineCoordinatePolynomial f j) = f x j := by
  simpa only [affineCoordinatePolynomial, map_add, map_sum, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, affine_linear_coordinates]
    using congrFun (affine_apply_eq_linear_add f x).symm j

theorem affineCoordinatePolynomial_degree (f : Point →ᵃ[ℝ] Point) (j : Fin 3) :
    (affineCoordinatePolynomial f j).totalDegree ≤ 1 := by
  exact Boundary.degree_add_le
    (MvPolynomial.totalDegree_finsetSum_le (fun i _ =>
      Boundary.degree_mul_le (MvPolynomial.totalDegree_C _).le
        (MvPolynomial.totalDegree_X i).le)) (by simp)

theorem eval_affine_substitution (f : Point →ᵃ[ℝ] Point) (p : Poly) (x : Point) :
    MvPolynomial.eval x (MvPolynomial.aeval (affineCoordinatePolynomial f) p) =
      MvPolynomial.eval (f x) p := by
  simp only [MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.algebraMap_eq, MvPolynomial.eval_eval₂, polynomial_eval_comp_C,
    eval_affineCoordinatePolynomial, MvPolynomial.eval₂_id]

#print axioms affinePatch_mem_frontier
#print axioms eval_affine_substitution

end LeanProject.Quartic
