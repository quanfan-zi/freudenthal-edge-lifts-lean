import LeanProject.AlgebraicProof.WeightedMomentsIntegrationByParts

noncomputable section
open MvPolynomial
namespace LeanProject.Algebraic
open LeanProject.Quartic

def referenceTripleScalar (q : Poly) : Poly := (1-X 0)*X 2*(X 0-X 1)*q

theorem referenceTriple_facet_zero (q : Poly) : facetMoment 0 (referenceTripleScalar q) = 0 := by
  simp [facetMoment, referenceTripleScalar, facetPolynomial, facetCoordinates,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem referenceTriple_facet_one (q : Poly) : facetMoment 1 (referenceTripleScalar q) = 0 := by
  simp [facetMoment, referenceTripleScalar, facetPolynomial, facetCoordinates,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem referenceTriple_facet_three (q : Poly) : facetMoment 3 (referenceTripleScalar q) = 0 := by
  simp [facetMoment, referenceTripleScalar, facetPolynomial, facetCoordinates,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

theorem referenceTriple_facetPolynomial_two (q : Poly) :
    facetPolynomial 2 (referenceTripleScalar q) =
      (1-X 0)*X 1*(X 0-X 1)*(facetPolynomial 2 q) := by
  simp [facetPolynomial, facetCoordinates, referenceTripleScalar,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem referenceTriple_facetMoment_congr {p q : Poly}
    (h : facetPolynomial 2 p = facetPolynomial 2 q) :
    facetMoment 2 (referenceTripleScalar p) = facetMoment 2 (referenceTripleScalar q) := by
  change triangleMoment (facetPolynomial 2 (referenceTripleScalar p)) =
    triangleMoment (facetPolynomial 2 (referenceTripleScalar q))
  rw [referenceTriple_facetPolynomial_two, referenceTriple_facetPolynomial_two, h]

theorem referenceTriple_directional_moment (d : Point) (q : Poly) :
    polynomialMomentFormula (polyDirectional d (referenceTripleScalar q)) =
      (d 2-d 1)*facetMoment 2 (referenceTripleScalar q) := by
  rw [reference_directional_moment, referenceTriple_facet_zero,
    referenceTriple_facet_one, referenceTriple_facet_three]
  ring

#print axioms referenceTriple_directional_moment

end LeanProject.Algebraic
