import LeanProject.QuarticProof.BodyOperators
import LeanProject.QuarticProof.BoundaryDegrees

noncomputable section
open scoped BigOperators
namespace LeanProject.Quartic
open Boundary

theorem bodyLambda_degree (K : Fin 8) (a : Fin 9) :
    (bodyLambda K a).totalDegree ≤ 1 :=
  matchedLambda_degree bodyLocalLambda bodyVertexIds bodyLocalLambda_degree K a

theorem bodyFaceField_degree (a b c : Fin 9) (d : Point) :
    HasDegreeAtMostFour (faceField bodyLambda a b c d) :=
  faceField_degree bodyLambda bodyLambda_degree a b c d

theorem bodyEdgeField_degree (a b : Fin 9) (d : Point) :
    HasDegreeAtMostFour (edgeField bodyLambda a b d) :=
  edgeField_degree bodyLambda bodyLambda_degree a b d

theorem bodyFaceA_degree (i : Fin 6) (d : Point) :
    HasDegreeAtMostFour (bodyFaceA i d) :=
  bodyFaceField_degree _ _ _ d

theorem bodyFaceB_degree (i : Fin 6) (d : Point) :
    HasDegreeAtMostFour (bodyFaceB i d) :=
  bodyFaceField_degree _ _ _ d

theorem body_field_degree_neg {v : Field 8} (h : HasDegreeAtMostFour v) :
    HasDegreeAtMostFour (-v) :=
  fun K j => (MvPolynomial.totalDegree_neg (v K j)).trans_le (h K j)

theorem bodyEndpointA_degree : ∀ i : Fin 6, HasDegreeAtMostFour (bodyEndpointA i) :=
  Fin.cases (field_degree_sub (bodyFaceA_degree 0 dirX) (bodyFaceA_degree 5 dirZ))
    (Fin.cases (field_degree_sub (bodyFaceA_degree 2 dirY) (bodyFaceA_degree 3 dirZ))
      (Fin.cases (bodyFaceA_degree 3 dirZ)
        (Fin.cases (bodyFaceA_degree 3 dirY)
          (Fin.cases (field_degree_sub (bodyFaceA_degree 4 dirZ) (bodyFaceA_degree 3 dirY))
            (Fin.cases (bodyFaceA_degree 5 dirZ) (fun i => Fin.elim0 i))))))

theorem bodyEndpointB_degree : ∀ i : Fin 6, HasDegreeAtMostFour (bodyEndpointB i) :=
  Fin.cases (body_field_degree_neg (bodyFaceB_degree 0 dirY))
    (Fin.cases (body_field_degree_neg (bodyFaceB_degree 2 dirX))
      (Fin.cases (body_field_degree_neg (bodyFaceB_degree 2 dirZ))
        (Fin.cases (body_field_degree_neg (bodyFaceB_degree 4 dirY))
          (Fin.cases (body_field_degree_neg (bodyFaceB_degree 4 dirX))
            (Fin.cases (body_field_degree_neg (bodyFaceB_degree 0 dirZ)) (fun i => Fin.elim0 i))))))

theorem bodyPhi_degree : ∀ i : Fin 4, HasDegreeAtMostFour (bodyPhi i) :=
  Fin.cases
    (field_degree_add (field_degree_sub (body_field_degree_neg (bodyFaceB_degree 4 dirY))
      (bodyFaceB_degree 2 dirZ)) (bodyFaceB_degree 3 dirX))
    (Fin.cases
      (field_degree_add (field_degree_sub (body_field_degree_neg (bodyFaceB_degree 0 dirZ))
        (bodyFaceB_degree 4 dirX)) (bodyFaceB_degree 5 dirY))
      (Fin.cases
        (field_degree_sub (field_degree_add (bodyFaceA_degree 1 dirY)
          (bodyFaceA_degree 5 dirZ)) (bodyFaceA_degree 0 dirX))
        (Fin.cases
          (field_degree_sub (field_degree_add (bodyFaceA_degree 3 dirZ)
            (bodyFaceA_degree 1 dirX)) (bodyFaceA_degree 2 dirY)) (fun i => Fin.elim0 i))))

theorem bodyW_degree : HasDegreeAtMostFour bodyW :=
  let h0 := bodyEdgeField_degree 6 1 dirX
  let h1 := field_degree_add h0 (field_degree_smul (bodyFaceB_degree 2 dirZ) 2)
  let h2 := field_degree_add h1 (field_degree_smul (bodyFaceB_degree 3 dirZ) 2)
  let h3 := field_degree_sub h2 (field_degree_smul (bodyFaceB_degree 0 dirZ) 2)
  let h4 := field_degree_sub h3 (field_degree_smul (bodyFaceB_degree 5 dirZ) 2)
  let h5 := field_degree_sub h4 (field_degree_smul (bodyFaceField_degree 6 5 1 dirY) 2)
  let h6 := field_degree_add h5 (field_degree_smul (bodyFaceField_degree 1 6 5 dirZ) 2)
  field_degree_sub h6 (field_degree_smul (bodyFaceField_degree 1 6 7 (dirY + dirZ)) 2)

theorem bodyWChi_degree : HasDegreeAtMostFour bodyWChi :=
  field_degree_add (field_degree_smul bodyW_degree (-270))
    (field_degree_smul
      (field_degree_add (field_degree_sub (field_degree_sub (bodyPhi_degree 0)
        (bodyPhi_degree 1)) (bodyPhi_degree 2)) (bodyPhi_degree 3)) 180)

#print axioms bodyEndpointA_degree
#print axioms bodyEndpointB_degree
#print axioms bodyWChi_degree

end LeanProject.Quartic

