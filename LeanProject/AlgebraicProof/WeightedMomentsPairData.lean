import LeanProject.AlgebraicProof.WeightedMomentsReference
import LeanProject.AlgebraicProof.Fields
import LeanProject.QuarticProof.IntegralAffine

noncomputable section
open MvPolynomial
namespace LeanProject.Algebraic
open LeanProject.Quartic

/-- Geometric and nodal data for two unit tetrahedra sharing the ordered face `a,b,c`.
The fields contain only affine, polynomial, and convex-hull identities. -/
structure WeightedFacePair {n m v : ℕ} (P : Patch n m)
    (lam : Fin n → Fin v → Poly) (a b c : Fin v) (K L : Fin n) where
  distinct : K ≠ L
  plusVertices : Fin 4 → Point
  minusVertices : Fin 4 → Point
  plusCell : cell P K = convexHull ℝ (Set.range plusVertices)
  minusCell : cell P L = convexHull ℝ (Set.range minusVertices)
  plusDet : |LinearMap.det (tetraAffine plusVertices).linear| = 1
  minusDet : |LinearMap.det (tetraAffine minusVertices).linear| = 1
  plusDirection : Point → Point
  minusDirection : Point → Point
  plusInverse : ∀ d, (tetraAffine plusVertices).linear (plusDirection d) = d
  minusInverse : ∀ d, (tetraAffine minusVertices).linear (minusDirection d) = d
  plusA : tetraPullback plusVertices (lam K a) = 1-X 0
  plusB : tetraPullback plusVertices (lam K b) = X 2
  plusC : tetraPullback plusVertices (lam K c) = X 0-X 1
  minusA : tetraPullback minusVertices (lam L a) = 1-X 0
  minusB : tetraPullback minusVertices (lam L b) = X 2
  minusC : tetraPullback minusVertices (lam L c) = X 0-X 1
  trace_agrees : ∀ j,
    facetPolynomial 2 (tetraPullback plusVertices (lam K j)) =
      facetPolynomial 2 (tetraPullback minusVertices (lam L j))
  opposite : ∀ d, (plusDirection d 2-plusDirection d 1) +
    (minusDirection d 2-minusDirection d 1) = 0
  outside : ∀ J, J ≠ K → J ≠ L → lam J a * lam J b * lam J c = 0

end LeanProject.Algebraic
