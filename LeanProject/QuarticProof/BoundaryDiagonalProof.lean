import LeanProject.QuarticProof.BoundaryDiagonalGeometry
import LeanProject.QuarticProof.BoundaryDiagonalTrace
import LeanProject.QuarticProof.IntegralBoundaryComputations

noncomputable section

namespace LeanProject.Quartic.Boundary

theorem boundaryDiagonalLift_moments
    (g : EdgeData diagonalCompatibility) :
    moments boundaryDiagonalPatch (boundaryDiagonalLift g) =
      diagonalCoeffA g • moments boundaryDiagonalPatch diagonalAField +
      diagonalCoeffB g • moments boundaryDiagonalPatch diagonalBField := by
  simp [moments_add, moments_smul]

theorem boundaryDiagonalLift_moments_zero
    (hA : moments boundaryDiagonalPatch diagonalAField = 0)
    (hB : moments boundaryDiagonalPatch diagonalBField = 0)
    (g : EdgeData diagonalCompatibility) :
    moments boundaryDiagonalPatch (boundaryDiagonalLift g) = 0 := by
  simp [moments_add, moments_smul, hA, hB]

theorem zero_all_edge_traces {n m : ℕ} (P : Patch n m) :
    HasZeroAllEdgeTraces P (0 : Field n) := by
  simp [HasZeroAllEdgeTraces, divergenceValue, divergence]

/-- Assembly lemma; the two real moment identities are discharged separately. -/
theorem boundaryDiagonal_of_moments
    (hA : moments boundaryDiagonalPatch diagonalAField = 0)
    (hB : moments boundaryDiagonalPatch diagonalBField = 0) :
    BoundaryDiagonalStatement :=
  ⟨boundaryDiagonalLift, 0,
    (fun g => ⟨boundaryDiagonalLift_admissible g, boundaryDiagonalLift_support g,
      boundaryDiagonalLift_target g, boundaryDiagonalLift_other g⟩),
    (fun g => ⟨admissible_zero boundaryDiagonalPatch,
      zero_all_edge_traces boundaryDiagonalPatch,
      (momentsLinearMap boundaryDiagonalPatch).map_zero.trans
        (boundaryDiagonalLift_moments_zero hA hB g).symm⟩)⟩

theorem boundaryDiagonal_proved : BoundaryDiagonalStatement :=
  boundaryDiagonal_of_moments diagonalAField_moments_zero diagonalBField_moments_zero

#print axioms boundaryDiagonal_proved

end LeanProject.Quartic.Boundary
