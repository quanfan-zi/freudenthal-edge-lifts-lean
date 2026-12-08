import LeanProject.QuarticProof.BoundaryTemplates
import LeanProject.QuarticProof.BoundaryDegrees

noncomputable section

open scoped BigOperators
open MvPolynomial

namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def affinePolynomial (q : Fin 4 → ℝ) : Poly :=
  C (q 0) + C (q 1) * X 0 + C (q 2) * X 1 + C (q 3) * X 2

theorem affinePolynomial_degree (q : Fin 4 → ℝ) :
    (affinePolynomial q).totalDegree ≤ 1 :=
  degree_add_le
    (degree_add_le
      (degree_add_le (by simp)
        (degree_mul_le (MvPolynomial.totalDegree_C (q 1)).le
          (MvPolynomial.totalDegree_X (0 : Fin 3)).le))
      (degree_mul_le (MvPolynomial.totalDegree_C (q 2)).le
        (MvPolynomial.totalDegree_X (1 : Fin 3)).le))
    (degree_mul_le (MvPolynomial.totalDegree_C (q 3)).le
      (MvPolynomial.totalDegree_X (2 : Fin 3)).le)

theorem affinePolynomial_eval (q : Fin 4 → ℝ) (x : Point) :
    MvPolynomial.eval x (affinePolynomial q) =
      q 0 + q 1 * x 0 + q 2 * x 1 + q 3 * x 2 := by
  simp [affinePolynomial]

/-- Global identifiers A=0, B=1, F_i=i+2. -/
def coordinateVertexIds : Fin 6 → Fin 4 → Fin 8 :=
  ![![2, 3, 0, 1], ![0, 4, 3, 1], ![0, 4, 5, 1],
    ![2, 6, 3, 0], ![2, 3, 1, 7], ![0, 6, 4, 3]]

def coordinateGlobalVertices : Fin 8 → Point :=
  ![![1, 0, 1], ![1, 0, 2], ![0, 0, 1], ![1, 1, 2],
    ![2, 1, 2], ![2, 0, 2], ![1, 1, 1], ![0, 0, 2]]

/-- Constant, x, y, z coefficients of each local barycentric coordinate. -/
def coordinateLocalData : Fin 6 → Fin 4 → Fin 4 → ℝ :=
  ![![![1,-1,0,0], ![0,0,1,0], ![1,1,0,-1], ![-1,0,-1,1]],
    ![![2,0,0,-1], ![-1,1,0,0], ![1,-1,1,0], ![-1,0,-1,1]],
    ![![2,0,0,-1], ![0,0,1,0], ![-1,1,-1,0], ![0,-1,0,1]],
    ![![1,-1,0,0], ![1,0,1,-1], ![-1,0,0,1], ![0,1,-1,0]],
    ![![2,0,0,-1], ![0,0,1,0], ![0,1,-1,0], ![-1,-1,0,1]],
    ![![1,0,-1,0], ![1,0,1,-1], ![-1,1,0,0], ![0,-1,0,1]]]

def coordinateLocalLambda (K : Fin 6) (i : Fin 4) : Poly :=
  affinePolynomial (coordinateLocalData K i)

def coordinateLambda (K : Fin 6) (a : Fin 8) : Poly :=
  ∑ i : Fin 4, if coordinateVertexIds K i = a then coordinateLocalLambda K i else 0

theorem coordinateLambda_degree : ∀ K a, (coordinateLambda K a).totalDegree ≤ 1 :=
  matchedLambda_degree coordinateLocalLambda coordinateVertexIds
    (fun K i => affinePolynomial_degree (coordinateLocalData K i))

def coordinateFaceA (a : Fin 8) (d : Point) : Field 6 :=
  faceField coordinateLambda 0 1 a d

def coordinateFaceB (a : Fin 8) (d : Point) : Field 6 :=
  faceField coordinateLambda 1 0 a d

def coordinateEndpointA : Fin 3 → Field 6 :=
  ![coordinateFaceA 3 (dirX + dirY + dirZ),
    -coordinateFaceA 3 dirX,
    coordinateFaceA 4 (dirX + dirY + dirZ) + coordinateFaceA 3 dirX]

def coordinateEndpointB : Fin 3 → Field 6 :=
  ![coordinateFaceB 3 dirY - coordinateFaceB 4 dirX,
    coordinateFaceB 4 dirX,
    coordinateFaceB 4 dirY]

def coordinateY : Fin 5 → Field 6 :=
  ![edgeField coordinateLambda 0 3 dirX +
      (2 : ℝ) • faceField coordinateLambda 3 2 0 (dirX + dirY + dirZ) +
      (2 : ℝ) • faceField coordinateLambda 0 3 4 (dirX + dirY + dirZ),
    edgeField coordinateLambda 0 3 dirZ -
      (2 : ℝ) • faceField coordinateLambda 3 0 1 dirY -
      (2 : ℝ) • faceField coordinateLambda 0 6 3 dirY,
    faceField coordinateLambda 3 2 0 dirZ +
      faceField coordinateLambda 3 2 1 (-dirX - dirY) -
      faceField coordinateLambda 3 0 1 dirX,
    faceField coordinateLambda 1 2 3 dirX +
      coordinateFaceB 3 dirX + coordinateFaceB 4 dirX,
    coordinateFaceA 3 dirX + coordinateFaceA 4 (dirX + dirZ) -
      faceField coordinateLambda 0 3 4 dirY]

def coordinateCloserA : Field 6 :=
  (1/6 : ℝ) • coordinateY 0 - (1/3 : ℝ) • coordinateY 2 -
    (1/3 : ℝ) • coordinateY 3 + (1/3 : ℝ) • coordinateY 4

def coordinateCloserB : Field 6 :=
  (-1/12 : ℝ) • coordinateY 0 - (1/4 : ℝ) • coordinateY 1 +
    (2/3 : ℝ) • coordinateY 2 + (2/3 : ℝ) • coordinateY 3 +
    (1/3 : ℝ) • coordinateY 4

def coordinateCoeffA (i : Fin 3) : EdgeData (⊤ : Submodule ℝ (Fin 3 → ℝ)) →ₗ[ℝ] ℝ where
  toFun := fun g => (g.1 : Fin 3 → ℝ) i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coordinateCoeffB (i : Fin 3) : EdgeData (⊤ : Submodule ℝ (Fin 3 → ℝ)) →ₗ[ℝ] ℝ where
  toFun := fun g => (g.2 : Fin 3 → ℝ) i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def boundaryCoordinateLift :
    EdgeData (⊤ : Submodule ℝ (Fin 3 → ℝ)) →ₗ[ℝ] Field 6 :=
  ∑ i : Fin 3,
    ((coordinateCoeffA i).smulRight (coordinateEndpointA i) +
      (coordinateCoeffB i).smulRight (coordinateEndpointB i))

def boundaryCoordinateRepair :
    EdgeData (⊤ : Submodule ℝ (Fin 3 → ℝ)) →ₗ[ℝ] Field 6 :=
  (coordinateCoeffA 0 - coordinateCoeffA 1 + coordinateCoeffA 2).smulRight coordinateCloserA +
    (-coordinateCoeffB 0 + coordinateCoeffB 1 - coordinateCoeffB 2).smulRight coordinateCloserB

theorem field_degree_neg {n : ℕ} {v : Field n} (hv : HasDegreeAtMostFour v) :
    HasDegreeAtMostFour (-v) :=
  fun K j => (MvPolynomial.totalDegree_neg (v K j)).le.trans (hv K j)

theorem field_degree_sum {n : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Field n)
    (h : ∀ i ∈ s, HasDegreeAtMostFour (v i)) : HasDegreeAtMostFour (s.sum v) :=
  Finset.sum_induction v HasDegreeAtMostFour (fun _ _ => field_degree_add)
    (fun _ _ => by simp) h

theorem coordinateFace_degree (a b c : Fin 8) (d : Point) :
    HasDegreeAtMostFour (faceField coordinateLambda a b c d) :=
  faceField_degree coordinateLambda coordinateLambda_degree a b c d

theorem coordinateEdge_degree (a b : Fin 8) (d : Point) :
    HasDegreeAtMostFour (edgeField coordinateLambda a b d) :=
  edgeField_degree coordinateLambda coordinateLambda_degree a b d

theorem coordinateEndpointA_degree : ∀ i, HasDegreeAtMostFour (coordinateEndpointA i) :=
  Fin.cases (coordinateFace_degree 0 1 3 (dirX + dirY + dirZ))
    (Fin.cases (field_degree_neg (coordinateFace_degree 0 1 3 dirX))
      (Fin.cases (field_degree_add
        (coordinateFace_degree 0 1 4 (dirX + dirY + dirZ))
        (coordinateFace_degree 0 1 3 dirX)) (fun j => Fin.elim0 j)))

theorem coordinateEndpointB_degree : ∀ i, HasDegreeAtMostFour (coordinateEndpointB i) :=
  Fin.cases (field_degree_sub (coordinateFace_degree 1 0 3 dirY)
      (coordinateFace_degree 1 0 4 dirX))
    (Fin.cases (coordinateFace_degree 1 0 4 dirX)
      (Fin.cases (coordinateFace_degree 1 0 4 dirY) (fun j => Fin.elim0 j)))

theorem coordinateY0_degree : HasDegreeAtMostFour (coordinateY 0) :=
  field_degree_add
    (field_degree_add (coordinateEdge_degree 0 3 dirX)
      (field_degree_smul (coordinateFace_degree 3 2 0 (dirX + dirY + dirZ)) 2))
    (field_degree_smul (coordinateFace_degree 0 3 4 (dirX + dirY + dirZ)) 2)

theorem coordinateY1_degree : HasDegreeAtMostFour (coordinateY 1) :=
  field_degree_sub
    (field_degree_sub (coordinateEdge_degree 0 3 dirZ)
      (field_degree_smul (coordinateFace_degree 3 0 1 dirY) 2))
    (field_degree_smul (coordinateFace_degree 0 6 3 dirY) 2)

theorem coordinateY2_degree : HasDegreeAtMostFour (coordinateY 2) :=
  field_degree_sub (field_degree_add (coordinateFace_degree 3 2 0 dirZ)
    (coordinateFace_degree 3 2 1 (-dirX - dirY))) (coordinateFace_degree 3 0 1 dirX)

theorem coordinateY3_degree : HasDegreeAtMostFour (coordinateY 3) :=
  field_degree_add (field_degree_add (coordinateFace_degree 1 2 3 dirX)
    (coordinateFace_degree 1 0 3 dirX)) (coordinateFace_degree 1 0 4 dirX)

theorem coordinateY4_degree : HasDegreeAtMostFour (coordinateY 4) :=
  field_degree_sub (field_degree_add (coordinateFace_degree 0 1 3 dirX)
    (coordinateFace_degree 0 1 4 (dirX + dirZ))) (coordinateFace_degree 0 3 4 dirY)

theorem coordinateCloserA_degree : HasDegreeAtMostFour coordinateCloserA :=
  field_degree_add
    (field_degree_sub
      (field_degree_sub (field_degree_smul coordinateY0_degree (1/6))
        (field_degree_smul coordinateY2_degree (1/3)))
      (field_degree_smul coordinateY3_degree (1/3)))
    (field_degree_smul coordinateY4_degree (1/3))

theorem coordinateCloserB_degree : HasDegreeAtMostFour coordinateCloserB :=
  field_degree_add
    (field_degree_add
      (field_degree_add
        (field_degree_sub (field_degree_smul coordinateY0_degree (-1/12))
          (field_degree_smul coordinateY1_degree (1/4)))
        (field_degree_smul coordinateY2_degree (2/3)))
      (field_degree_smul coordinateY3_degree (2/3)))
    (field_degree_smul coordinateY4_degree (1/3))

@[simp] theorem boundaryCoordinateLift_apply
    (g : EdgeData (⊤ : Submodule ℝ (Fin 3 → ℝ))) :
    boundaryCoordinateLift g =
      ∑ i : Fin 3, (coordinateCoeffA i g • coordinateEndpointA i +
        coordinateCoeffB i g • coordinateEndpointB i) := by
  simp [boundaryCoordinateLift]

theorem boundaryCoordinateLift_degree
    (g : EdgeData (⊤ : Submodule ℝ (Fin 3 → ℝ))) :
    HasDegreeAtMostFour (boundaryCoordinateLift g) :=
  (boundaryCoordinateLift_apply g).symm ▸
    field_degree_sum Finset.univ _ (fun i _ =>
      field_degree_add (field_degree_smul (coordinateEndpointA_degree i) (coordinateCoeffA i g))
        (field_degree_smul (coordinateEndpointB_degree i) (coordinateCoeffB i g)))

theorem boundaryCoordinateRepair_degree
    (g : EdgeData (⊤ : Submodule ℝ (Fin 3 → ℝ))) :
    HasDegreeAtMostFour (boundaryCoordinateRepair g) :=
  field_degree_add
    (field_degree_smul coordinateCloserA_degree
      ((coordinateCoeffA 0 - coordinateCoeffA 1 + coordinateCoeffA 2) g))
    (field_degree_smul coordinateCloserB_degree
      ((-coordinateCoeffB 0 + coordinateCoeffB 1 - coordinateCoeffB 2) g))

theorem coordinateLocalLambda_vertex :
    ∀ K i j, MvPolynomial.eval (boundaryCoordinatePatch.vertices K j)
      (coordinateLocalLambda K i) = if i = j then 1 else 0 := by
  norm_num [Fin.forall_fin_succ, coordinateLocalLambda, affinePolynomial,
    coordinateLocalData, boundaryCoordinatePatch, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.succ]

theorem coordinateLambda_vertex :
    ∀ K i a, MvPolynomial.eval (boundaryCoordinatePatch.vertices K i)
      (coordinateLambda K a) = if coordinateVertexIds K i = a then 1 else 0 :=
  fun K i a => by
    simpa only [coordinateLambda, map_sum, apply_ite, coordinateLocalLambda_vertex,
      map_zero, ite_true] using
      (Finset.sum_eq_single i
        (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) hji => by simp [hji])
        (by simp) :
        (∑ j : Fin 4, if coordinateVertexIds K j = a then
          (if j = i then (1 : ℝ) else 0) else 0) =
          (if coordinateVertexIds K i = a then (if i = i then (1 : ℝ) else 0) else 0))

#print axioms coordinateLocalLambda_vertex
#print axioms coordinateLambda_vertex
#print axioms boundaryCoordinateLift_degree
#print axioms boundaryCoordinateRepair_degree

end LeanProject.Quartic.Boundary
