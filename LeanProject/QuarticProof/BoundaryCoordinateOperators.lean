import LeanProject.QuarticProof.BoundaryCoordinateAdmissibility
import LeanProject.QuarticProof.BoundaryCoordinateEdgeSupport

noncomputable section
open scoped BigOperators

namespace LeanProject.Quartic.Boundary

theorem coordinateEndpointA_admissible : ∀ i : Fin 3,
    IsAdmissibleQuarticField boundaryCoordinatePatch (coordinateEndpointA i) :=
  Fin.cases (coordinateFaceA3_admissible (dirX + dirY + dirZ))
    (Fin.cases (admissible_neg boundaryCoordinatePatch (coordinateFaceA3_admissible dirX))
      (Fin.cases
        (admissible_add boundaryCoordinatePatch
          (coordinateFaceA4_admissible (dirX + dirY + dirZ))
          (coordinateFaceA3_admissible dirX)) (fun j => Fin.elim0 j)))

theorem coordinateEndpointB_admissible : ∀ i : Fin 3,
    IsAdmissibleQuarticField boundaryCoordinatePatch (coordinateEndpointB i) :=
  Fin.cases
    (admissible_sub boundaryCoordinatePatch (coordinateFaceB3_admissible dirY)
      (coordinateFaceB4_admissible dirX))
    (Fin.cases (coordinateFaceB4_admissible dirX)
      (Fin.cases (coordinateFaceB4_admissible dirY) (fun j => Fin.elim0 j)))

theorem coordinateY0_admissible :
    IsAdmissibleQuarticField boundaryCoordinatePatch (coordinateY 0) :=
  admissible_add boundaryCoordinatePatch
    (admissible_add boundaryCoordinatePatch (coordinate_edgeField_admissible dirX)
      (admissible_smul boundaryCoordinatePatch
        (coordinatePhi320_admissible (dirX + dirY + dirZ)) 2))
    (admissible_smul boundaryCoordinatePatch
      (coordinatePhi034_admissible (dirX + dirY + dirZ)) 2)

theorem coordinateY1_admissible :
    IsAdmissibleQuarticField boundaryCoordinatePatch (coordinateY 1) :=
  admissible_sub boundaryCoordinatePatch
    (admissible_sub boundaryCoordinatePatch (coordinate_edgeField_admissible dirZ)
      (admissible_smul boundaryCoordinatePatch (coordinatePhi301_admissible dirY) 2))
    (admissible_smul boundaryCoordinatePatch (coordinatePhi063_admissible dirY) 2)

theorem coordinateY2_admissible :
    IsAdmissibleQuarticField boundaryCoordinatePatch (coordinateY 2) :=
  admissible_sub boundaryCoordinatePatch
    (admissible_add boundaryCoordinatePatch (coordinatePhi320_admissible dirZ)
      (coordinatePhi321_admissible (-dirX-dirY)))
    (coordinatePhi301_admissible dirX)

theorem coordinateY3_admissible :
    IsAdmissibleQuarticField boundaryCoordinatePatch (coordinateY 3) :=
  admissible_add boundaryCoordinatePatch
    (admissible_add boundaryCoordinatePatch (coordinatePhi123_admissible dirX)
      (coordinateFaceB3_admissible dirX))
    (coordinateFaceB4_admissible dirX)

theorem coordinateY4_admissible :
    IsAdmissibleQuarticField boundaryCoordinatePatch (coordinateY 4) :=
  admissible_sub boundaryCoordinatePatch
    (admissible_add boundaryCoordinatePatch (coordinateFaceA3_admissible dirX)
      (coordinateFaceA4_admissible (dirX + dirZ)))
    (coordinatePhi034_admissible dirY)

theorem coordinateCloserA_admissible :
    IsAdmissibleQuarticField boundaryCoordinatePatch coordinateCloserA :=
  admissible_add boundaryCoordinatePatch
    (admissible_sub boundaryCoordinatePatch
      (admissible_sub boundaryCoordinatePatch
        (admissible_smul boundaryCoordinatePatch coordinateY0_admissible (1/6))
        (admissible_smul boundaryCoordinatePatch coordinateY2_admissible (1/3)))
      (admissible_smul boundaryCoordinatePatch coordinateY3_admissible (1/3)))
    (admissible_smul boundaryCoordinatePatch coordinateY4_admissible (1/3))

theorem coordinateCloserB_admissible :
    IsAdmissibleQuarticField boundaryCoordinatePatch coordinateCloserB :=
  admissible_add boundaryCoordinatePatch
    (admissible_add boundaryCoordinatePatch
      (admissible_add boundaryCoordinatePatch
        (admissible_sub boundaryCoordinatePatch
          (admissible_smul boundaryCoordinatePatch coordinateY0_admissible (-1/12))
          (admissible_smul boundaryCoordinatePatch coordinateY1_admissible (1/4)))
        (admissible_smul boundaryCoordinatePatch coordinateY2_admissible (2/3)))
      (admissible_smul boundaryCoordinatePatch coordinateY3_admissible (2/3)))
    (admissible_smul boundaryCoordinatePatch coordinateY4_admissible (1/3))

theorem boundaryCoordinateLift_admissible
    (g : EdgeData (⊤ : Submodule ℝ (Fin 3 → ℝ))) :
    IsAdmissibleQuarticField boundaryCoordinatePatch (boundaryCoordinateLift g) :=
  (boundaryCoordinateLift_apply g).symm ▸
    admissible_sum boundaryCoordinatePatch Finset.univ _ (fun i _ =>
      admissible_add boundaryCoordinatePatch
        (admissible_smul boundaryCoordinatePatch (coordinateEndpointA_admissible i)
          (coordinateCoeffA i g))
        (admissible_smul boundaryCoordinatePatch (coordinateEndpointB_admissible i)
          (coordinateCoeffB i g)))

theorem boundaryCoordinateRepair_admissible
    (g : EdgeData (⊤ : Submodule ℝ (Fin 3 → ℝ))) :
    IsAdmissibleQuarticField boundaryCoordinatePatch (boundaryCoordinateRepair g) :=
  admissible_add boundaryCoordinatePatch
    (admissible_smul boundaryCoordinatePatch coordinateCloserA_admissible
      ((coordinateCoeffA 0 - coordinateCoeffA 1 + coordinateCoeffA 2) g))
    (admissible_smul boundaryCoordinatePatch coordinateCloserB_admissible
      ((-coordinateCoeffB 0 + coordinateCoeffB 1 - coordinateCoeffB 2) g))

#print axioms boundaryCoordinateLift_admissible
#print axioms boundaryCoordinateRepair_admissible

end LeanProject.Quartic.Boundary
