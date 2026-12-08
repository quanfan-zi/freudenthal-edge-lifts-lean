import LeanProject.QuarticLiftRepair
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

open scoped BigOperators
open MvPolynomial

namespace LeanProject.Quartic

/-- Global vertex identifiers: A=0, B=1, C_i=i+2. -/
def bodyVertexIds : Fin 8 → Fin 4 → Fin 9 :=
  ![![0,1,2,3], ![0,1,3,4], ![0,1,4,5], ![0,1,5,6],
    ![0,1,6,7], ![0,1,7,2], ![6,7,1,8], ![6,1,8,5]]

def bodyGlobalVertices : Fin 9 → Point :=
  ![bodyA, bodyB, ringVertices 0, ringVertices 1, ringVertices 2,
    ringVertices 3, ringVertices 4, ringVertices 5, ringVertices 6]

/-- Local barycentric polynomials, in the same order as bodyCapVertices. -/
def bodyLocalLambda : Fin 8 → Fin 4 → Poly :=
  ![![1-X 0, X 2, X 0-X 1, X 1-X 2],
    ![1-X 1, X 2, X 0-X 2, X 1-X 0],
    ![1-X 1, X 0, X 1-X 2, X 2-X 0],
    ![1-X 2, X 0, X 1-X 0, X 2-X 1],
    ![1-X 2, X 1, X 2-X 0, X 0-X 1],
    ![1-X 0, X 1, X 2-X 1, X 0-X 2],
    ![1-X 0, X 0-X 1, 1+X 1-X 2, X 2-1],
    ![1-X 1, 1+X 0-X 2, X 2-1, X 1-X 0]]

/-- Global nodal coordinate on each cell; absent vertices have polynomial zero. -/
def bodyLambda (K : Fin 8) (a : Fin 9) : Poly :=
  ∑ i : Fin 4, if bodyVertexIds K i = a then bodyLocalLambda K i else 0

def faceField {n v : ℕ} (lam : Fin n → Fin v → Poly)
    (a b c : Fin v) (d : Point) : Field n :=
  fun K j => C (d j) * (lam K a)^2 * lam K b * lam K c

def edgeField {n v : ℕ} (lam : Fin n → Fin v → Poly)
    (a b : Fin v) (d : Point) : Field n :=
  fun K j => C (d j) * (lam K a)^2 * (lam K b)^2

def dirX : Point := ![1,0,0]
def dirY : Point := ![0,1,0]
def dirZ : Point := ![0,0,1]

/-- Phi on F_i=[A,B,C_i], with A or B as its squared coordinate. -/
def bodyFaceA (i : Fin 6) (d : Point) : Field 8 :=
  faceField bodyLambda 0 1 (⟨i.val + 2, by omega⟩ : Fin 9) d

def bodyFaceB (i : Fin 6) (d : Point) : Field 8 :=
  faceField bodyLambda 1 0 (⟨i.val + 2, by omega⟩ : Fin 9) d

def bodyEndpointA : Fin 6 → Field 8 :=
  ![bodyFaceA 0 dirX - bodyFaceA 5 dirZ,
    bodyFaceA 2 dirY - bodyFaceA 3 dirZ,
    bodyFaceA 3 dirZ,
    bodyFaceA 3 dirY,
    bodyFaceA 4 dirZ - bodyFaceA 3 dirY,
    bodyFaceA 5 dirZ]

def bodyEndpointB : Fin 6 → Field 8 :=
  ![-bodyFaceB 0 dirY, -bodyFaceB 2 dirX, -bodyFaceB 2 dirZ,
    -bodyFaceB 4 dirY, -bodyFaceB 4 dirX, -bodyFaceB 0 dirZ]

def bodyPhi : Fin 4 → Field 8 :=
  ![-bodyFaceB 4 dirY - bodyFaceB 2 dirZ + bodyFaceB 3 dirX,
    -bodyFaceB 0 dirZ - bodyFaceB 4 dirX + bodyFaceB 5 dirY,
    bodyFaceA 1 dirY + bodyFaceA 5 dirZ - bodyFaceA 0 dirX,
    bodyFaceA 3 dirZ + bodyFaceA 1 dirX - bodyFaceA 2 dirY]

def bodyW : Field 8 :=
  edgeField bodyLambda 6 1 dirX +
  (2 : ℝ) • bodyFaceB 2 dirZ + (2 : ℝ) • bodyFaceB 3 dirZ -
  (2 : ℝ) • bodyFaceB 0 dirZ - (2 : ℝ) • bodyFaceB 5 dirZ -
  (2 : ℝ) • faceField bodyLambda 6 5 1 dirY +
  (2 : ℝ) • faceField bodyLambda 1 6 5 dirZ -
  (2 : ℝ) • faceField bodyLambda 1 6 7 (dirY + dirZ)

def bodyWChi : Field 8 :=
  (-270 : ℝ) • bodyW +
  (180 : ℝ) • (bodyPhi 0 - bodyPhi 1 - bodyPhi 2 + bodyPhi 3)

def bodyPreliminary (g : EdgeData (⊤ : Submodule ℝ (Fin 6 → ℝ))) : Field 8 :=
  ∑ i : Fin 6, (((g.1 : Fin 6 → ℝ) i) • bodyEndpointA i +
    ((g.2 : Fin 6 → ℝ) i) • bodyEndpointB i)

@[simp] theorem body_cons_val_five {α : Type*} {m : ℕ}
    (x : α) (u : Fin m.succ.succ.succ.succ.succ → α) :
    Matrix.vecCons x u 5 = Matrix.vecHead
      (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail u)))) := rfl

@[simp] theorem body_cons_val_six {α : Type*} {m : ℕ}
    (x : α) (u : Fin m.succ.succ.succ.succ.succ.succ → α) :
    Matrix.vecCons x u 6 = Matrix.vecHead
      (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail u))))) := rfl

@[simp] theorem body_cons_val_seven {α : Type*} {m : ℕ}
    (x : α) (u : Fin m.succ.succ.succ.succ.succ.succ.succ → α) :
    Matrix.vecCons x u 7 = Matrix.vecHead
      (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail
        (Matrix.vecTail (Matrix.vecTail u)))))) := rfl

@[simp] theorem body_cons_val_eight {α : Type*} {m : ℕ}
    (x : α) (u : Fin m.succ.succ.succ.succ.succ.succ.succ.succ → α) :
    Matrix.vecCons x u 8 = Matrix.vecHead
      (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail
        (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail u))))))) := rfl

end LeanProject.Quartic
