import LeanProject.QuarticProof.FieldStructure
import LeanProject.QuarticProof.BoundaryCoordinateFields

noncomputable section
open scoped BigOperators
open MvPolynomial

namespace LeanProject.Quartic.InteriorFace

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def faceA : Point := ![0,0,0]
def faceB : Point := ![0,1,1]
def faceRing : Fin 4 → Point :=
  ![![0,1,0], ![-1,0,0], ![0,0,1], ![1,1,1]]

def facePatch : Patch 4 4 where
  vertices := ![![faceA,faceB,faceRing 0,faceRing 1],
    ![faceA,faceB,faceRing 1,faceRing 2],
    ![faceA,faceB,faceRing 2,faceRing 3],
    ![faceA,faceB,faceRing 3,faceRing 0]]
  A := faceA
  B := faceB
  targetCells := Function.Embedding.refl _
  preliminaryCells := Finset.univ

def faceCompatibility : Submodule ℝ (Fin 4 → ℝ) :=
  LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0 -
    LinearMap.proj 1 + LinearMap.proj 2 - LinearMap.proj 3)

def InteriorFaceStatement : Prop := QuarticLiftRepairStatement facePatch faceCompatibility

def faceVertexIds : Fin 4 → Fin 4 → Fin 6 :=
  ![![0,1,2,3], ![0,1,3,4], ![0,1,4,5], ![0,1,5,2]]

def faceLambda : Fin 4 → Fin 6 → Poly :=
  ![![Boundary.affinePolynomial ![1,1,-1,0], Boundary.affinePolynomial ![0,0,0,1],
      Boundary.affinePolynomial ![0,0,1,-1], Boundary.affinePolynomial ![0,-1,0,0], 0, 0],
    ![Boundary.affinePolynomial ![1,1,0,-1], Boundary.affinePolynomial ![0,0,1,0],
      0, Boundary.affinePolynomial ![0,-1,0,0], Boundary.affinePolynomial ![0,0,-1,1], 0],
    ![Boundary.affinePolynomial ![1,0,0,-1], Boundary.affinePolynomial ![0,-1,1,0],
      0, 0, Boundary.affinePolynomial ![0,0,-1,1], Boundary.affinePolynomial ![0,1,0,0]],
    ![Boundary.affinePolynomial ![1,0,-1,0], Boundary.affinePolynomial ![0,-1,0,1],
      Boundary.affinePolynomial ![0,0,1,-1], 0, 0, Boundary.affinePolynomial ![0,1,0,0]]]

def faceLocalLambda (K i : Fin 4) : Poly := faceLambda K (faceVertexIds K i)

def faceEndpointA (i : Fin 4) : Field 4 :=
  faceField faceLambda 0 1 (Fin.natAdd 2 i) (faceRing i - faceA)

def faceEndpointB (i : Fin 4) : Field 4 :=
  faceField faceLambda 1 0 (Fin.natAdd 2 i) (faceRing i - faceB)

def facePrev : Fin 4 → Fin 4 := ![3,0,1,2]
def faceNext : Fin 4 → Fin 4 := ![1,2,3,0]

def faceDatum (i : Fin 4) : faceCompatibility →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp faceCompatibility.subtype

def faceAlpha (i : Fin 4) : faceCompatibility →ₗ[ℝ] ℝ :=
  (1/4 : ℝ) • (faceDatum (facePrev i) + (2 : ℝ) • faceDatum i - faceDatum (faceNext i))

def faceCoeffA (i : Fin 4) : EdgeData faceCompatibility →ₗ[ℝ] ℝ :=
  (faceAlpha i).comp (LinearMap.fst ℝ _ _)

def faceCoeffB (i : Fin 4) : EdgeData faceCompatibility →ₗ[ℝ] ℝ :=
  (faceAlpha i).comp (LinearMap.snd ℝ _ _)

def faceLift : EdgeData faceCompatibility →ₗ[ℝ] Field 4 :=
  ∑ i : Fin 4,
    ((faceCoeffA i).smulRight (faceEndpointA i) +
      (faceCoeffB i).smulRight (faceEndpointB i))

def faceRepair : EdgeData faceCompatibility →ₗ[ℝ] Field 4 := 0

theorem faceLambda_degree : ∀ K a, (faceLambda K a).totalDegree ≤ 1 := by
  norm_num [Fin.forall_fin_succ, faceLambda,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, Matrix.head_cons, Matrix.tail_cons,
    Boundary.affinePolynomial_degree]

theorem faceEndpointA_degree (i : Fin 4) : HasDegreeAtMostFour (faceEndpointA i) :=
  Boundary.faceField_degree faceLambda faceLambda_degree 0 1 (Fin.natAdd 2 i) _

theorem faceEndpointB_degree (i : Fin 4) : HasDegreeAtMostFour (faceEndpointB i) :=
  Boundary.faceField_degree faceLambda faceLambda_degree 1 0 (Fin.natAdd 2 i) _

theorem faceCompatibility_eq (z : faceCompatibility) :
    (z : Fin 4 → ℝ) 0 - (z : Fin 4 → ℝ) 1 +
      (z : Fin 4 → ℝ) 2 - (z : Fin 4 → ℝ) 3 = 0 := by
  exact z.property

theorem faceAlpha_apply (i : Fin 4) (z : faceCompatibility) :
    faceAlpha i z = ((z : Fin 4 → ℝ) (facePrev i) +
      2 * (z : Fin 4 → ℝ) i - (z : Fin 4 → ℝ) (faceNext i)) / 4 := by
  simp [faceAlpha, faceDatum, smul_eq_mul, div_eq_mul_inv, mul_comm]

#print axioms faceLambda_degree
#print axioms faceCompatibility_eq
#print axioms faceAlpha_apply

end LeanProject.Quartic.InteriorFace
