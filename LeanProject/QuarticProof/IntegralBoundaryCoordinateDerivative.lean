import LeanProject.QuarticProof.BoundaryCoordinateFields

noncomputable section
open MvPolynomial
namespace LeanProject.Quartic.Boundary

theorem coordinate_pderiv_two (j : Fin 3) : pderiv j (2 : Poly) = 0 := by
  exact Derivation.map_natCast (pderiv j) 2

#print axioms coordinate_pderiv_two

end LeanProject.Quartic.Boundary
