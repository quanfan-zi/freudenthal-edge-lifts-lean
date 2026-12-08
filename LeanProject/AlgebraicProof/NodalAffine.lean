import LeanProject.QuarticProof.LocalGeometry
import LeanProject.QuarticProof.BoundaryCoordinateGeometry
import LeanProject.QuarticProof.InteriorFaceGeometry
import LeanProject.QuarticProof.BoundaryDiagonalGeometry

noncomputable section
open scoped BigOperators
open LeanProject.Quartic
open MvPolynomial

namespace LeanProject.Algebraic

def affineEvalAddHom (x : Point) : (Point →ᵃ[ℝ] ℝ) →+ ℝ where
  toFun f := f x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem affine_sum_apply {ι : Type*} (s : Finset ι) (f : ι → (Point →ᵃ[ℝ] ℝ))
    (x : Point) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (affineEvalAddHom x) f s

def matchedAffine {n k v : ℕ} (f : Fin n → Fin k → (Point →ᵃ[ℝ] ℝ))
    (ids : Fin n → Fin k → Fin v) (K : Fin n) (a : Fin v) : Point →ᵃ[ℝ] ℝ :=
  ∑ i : Fin k, if ids K i = a then f K i else 0

theorem matchedAffine_eval {n k v : ℕ}
    (f : Fin n → Fin k → (Point →ᵃ[ℝ] ℝ)) (lam : Fin n → Fin k → Poly)
    (ids : Fin n → Fin k → Fin v)
    (h : ∀ K i x, f K i x = MvPolynomial.eval x (lam K i))
    (K : Fin n) (a : Fin v) (x : Point) :
    matchedAffine f ids K a x =
      MvPolynomial.eval x (∑ i : Fin k, if ids K i = a then lam K i else 0) := by
  simp [matchedAffine, affine_sum_apply, apply_ite, ite_apply, h]

theorem polynomial_on_segment_of_affine (p : Poly) (f : Point →ᵃ[ℝ] ℝ)
    (hf : ∀ x, f x = MvPolynomial.eval x p) (x y : Point) (t : ℝ) :
    MvPolynomial.eval (segmentPoint x y t) p =
      (1 - t) * MvPolynomial.eval x p + t * MvPolynomial.eval y p := by
  simpa only [hf] using affine_segmentPoint f x y t

theorem bodyGlobalAffine_eval (K : Fin 8) (a : Fin 9) (x : Point) :
    matchedAffine bodyAffineLocal bodyVertexIds K a x =
      MvPolynomial.eval x (bodyLambda K a) :=
  matchedAffine_eval bodyAffineLocal bodyLocalLambda bodyVertexIds
    bodyAffineLocal_eq_eval K a x

theorem bodyLambda_on_segment (K : Fin 8) (a : Fin 9) (x y : Point) (t : ℝ) :
    MvPolynomial.eval (segmentPoint x y t) (bodyLambda K a) =
      (1 - t) * MvPolynomial.eval x (bodyLambda K a) +
        t * MvPolynomial.eval y (bodyLambda K a) :=
  polynomial_on_segment_of_affine (bodyLambda K a)
    (matchedAffine bodyAffineLocal bodyVertexIds K a) (bodyGlobalAffine_eval K a) x y t

theorem coordinateGlobalAffine_eval (K : Fin 6) (a : Fin 8) (x : Point) :
    matchedAffine Boundary.coordinateAffineLocal Boundary.coordinateVertexIds K a x =
      MvPolynomial.eval x (Boundary.coordinateLambda K a) :=
  matchedAffine_eval Boundary.coordinateAffineLocal Boundary.coordinateLocalLambda
    Boundary.coordinateVertexIds Boundary.coordinateAffineLocal_eq_eval K a x

theorem coordinateLambda_on_segment (K : Fin 6) (a : Fin 8) (x y : Point) (t : ℝ) :
    MvPolynomial.eval (segmentPoint x y t) (Boundary.coordinateLambda K a) =
      (1 - t) * MvPolynomial.eval x (Boundary.coordinateLambda K a) +
        t * MvPolynomial.eval y (Boundary.coordinateLambda K a) :=
  polynomial_on_segment_of_affine (Boundary.coordinateLambda K a)
    (matchedAffine Boundary.coordinateAffineLocal Boundary.coordinateVertexIds K a)
    (coordinateGlobalAffine_eval K a) x y t

end LeanProject.Algebraic
