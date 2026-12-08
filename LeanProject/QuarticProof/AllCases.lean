import LeanProject.QuarticProof.BodyTheorem
import LeanProject.QuarticProof.InteriorCoordinateProof
import LeanProject.QuarticProof.InteriorFaceProof
import LeanProject.QuarticProof.BoundaryZero
import LeanProject.QuarticProof.BoundaryDiagonalProof
import LeanProject.QuarticProof.BoundaryCoordinateProof
import LeanProject.QuarticProof.BoundaryRidgeProof

/-! The seven reference geometries of Section 4 and Appendix A. -/
namespace LeanProject.Quartic

theorem quarticLiftRepair_all_cases :
    BodyDiagonalQuarticStatement ∧
    InteriorCoordinateStatement ∧
    InteriorFace.InteriorFaceStatement ∧
    Boundary.SingleRidgeStatement ∧
    Boundary.BoundaryDiagonalStatement ∧
    Boundary.BoundaryCoordinateStatement ∧
    Boundary.DoubleRidgeStatement :=
  ⟨bodyDiagonalQuartic, interiorCoordinate_proved, InteriorFace.interiorFace_proved,
    Boundary.singleRidge_proved, Boundary.boundaryDiagonal_proved,
    Boundary.boundaryCoordinate_proved, Boundary.doubleRidge_proved⟩

#print axioms quarticLiftRepair_all_cases
#print axioms bodyDiagonalMomentRepair

end LeanProject.Quartic
