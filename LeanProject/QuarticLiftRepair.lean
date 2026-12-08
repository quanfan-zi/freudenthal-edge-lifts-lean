import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Statements for the quartic lift and repair

These are proposition definitions, not proofs of the paper's constructions.
Fields are families of actual Cartesian vector polynomials. Their divergence,
traces and volume integrals are defined below rather than supplied as axioms.
No mesh, finite element space, Sobolev norm or inf-sup statement is used here.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace LeanProject.Quartic

abbrev Point := Fin 3 → ℝ
abbrev Poly := MvPolynomial (Fin 3) ℝ
abbrev Field (n : ℕ) := Fin n → Fin 3 → Poly

/-- A fixed local region, its target edge, and the cells incident to that edge. -/
structure Patch (n m : ℕ) where
  vertices : Fin n → Fin 4 → Point
  A : Point
  B : Point
  targetCells : Fin m ↪ Fin n
  preliminaryCells : Finset (Fin n)

variable {n m : ℕ}

def cell (P : Patch n m) (K : Fin n) : Set Point :=
  convexHull ℝ (Set.range (P.vertices K))

def region (P : Patch n m) : Set Point :=
  ⋃ K, cell P K

def segmentPoint (a b : Point) (t : ℝ) : Point :=
  fun j => (1 - t) * a j + t * b j

def value (v : Field n) (K : Fin n) (x : Point) : Point :=
  fun j => MvPolynomial.eval x (v K j)

/-- The ordinary Cartesian divergence, as a scalar polynomial. -/
def divergence (v : Field n) (K : Fin n) : Poly :=
  ∑ j : Fin 3, MvPolynomial.pderiv j (v K j)

def divergenceValue (v : Field n) (K : Fin n) (x : Point) : ℝ :=
  MvPolynomial.eval x (divergence v K)

/-- The actual Lebesgue integral over each tetrahedron. -/
def moments (P : Patch n m) (v : Field n) : Fin n → ℝ :=
  fun K => ∫ x in cell P K, divergenceValue v K x

def HasDegreeAtMostFour (v : Field n) : Prop :=
  ∀ K j, (v K j).totalDegree ≤ 4

/-- Matching polynomial values on every cell intersection. -/
def AgreesOnIntersections (P : Patch n m) (v : Field n) : Prop :=
  ∀ K L x, x ∈ cell P K → x ∈ cell P L → value v K x = value v L x

def VanishesOnOuterBoundary (P : Patch n m) (v : Field n) : Prop :=
  ∀ K x, x ∈ cell P K → x ∈ frontier (region P) → value v K x = 0

def IsAdmissibleQuarticField (P : Patch n m) (v : Field n) : Prop :=
  HasDegreeAtMostFour v ∧
  AgreesOnIntersections P v ∧ VanishesOnOuterBoundary P v

def SupportedOnPreliminaryPatch (P : Patch n m) (v : Field n) : Prop :=
  ∀ K, K ∉ P.preliminaryCells → v K = 0

def IsTargetEdge (P : Patch n m) (K : Fin n) (i j : Fin 4) : Prop :=
  (P.vertices K i = P.A ∧ P.vertices K j = P.B) ∨
  (P.vertices K i = P.B ∧ P.vertices K j = P.A)

/-- Endpoint coefficients belong to the geometric compatibility space S_e. -/
abbrev EdgeData (S : Submodule ℝ (Fin m → ℝ)) := S × S

def prescribedTrace {S : Submodule ℝ (Fin m → ℝ)}
    (g : EdgeData S) (i : Fin m) (t : ℝ) : ℝ :=
  (g.1 : Fin m → ℝ) i * (1 - t) ^ 2 * t +
  (g.2 : Fin m → ℝ) i * (1 - t) * t ^ 2

def HasTargetTrace (P : Patch n m) {S : Submodule ℝ (Fin m → ℝ)}
    (v : Field n) (g : EdgeData S) : Prop :=
  ∀ i t, t ∈ Set.Icc (0 : ℝ) 1 →
    divergenceValue v (P.targetCells i) (segmentPoint P.A P.B t) =
      prescribedTrace g i t

def HasZeroOtherEdgeTraces (P : Patch n m) (v : Field n) : Prop :=
  ∀ K i j, i ≠ j → ¬ IsTargetEdge P K i j →
    ∀ t, t ∈ Set.Icc (0 : ℝ) 1 →
      divergenceValue v K (segmentPoint (P.vertices K i) (P.vertices K j) t) = 0

/-- Divergence vanishes on every edge; it may be nonzero inside cells. -/
def HasZeroAllEdgeTraces (P : Patch n m) (v : Field n) : Prop :=
  ∀ K i j, i ≠ j → ∀ t, t ∈ Set.Icc (0 : ℝ) 1 →
    divergenceValue v K (segmentPoint (P.vertices K i) (P.vertices K j) t) = 0

def IsQuarticLift (P : Patch n m) (S : Submodule ℝ (Fin m → ℝ))
    (L : EdgeData S →ₗ[ℝ] Field n) : Prop :=
  ∀ g, IsAdmissibleQuarticField P (L g) ∧
    SupportedOnPreliminaryPatch P (L g) ∧
    HasTargetTrace P (L g) g ∧ HasZeroOtherEdgeTraces P (L g)

/-- R takes edge data; the paper's moment repair is composed with M ∘ L. -/
def IsQuarticRepair (P : Patch n m) (S : Submodule ℝ (Fin m → ℝ))
    (L R : EdgeData S →ₗ[ℝ] Field n) : Prop :=
  ∀ g, IsAdmissibleQuarticField P (R g) ∧
    HasZeroAllEdgeTraces P (R g) ∧ moments P (R g) = moments P (L g)

/-- The construction claim for a chosen patch, not a theorem for arbitrary patches.
It is stated here, not asserted as a proved theorem. -/
def QuarticLiftRepairStatement (P : Patch n m) (S : Submodule ℝ (Fin m → ℝ)) : Prop :=
  ∃ L R : EdgeData S →ₗ[ℝ] Field n,
    IsQuarticLift P S L ∧ IsQuarticRepair P S L R

def correctedLift {S : Submodule ℝ (Fin m → ℝ)}
    (L R : EdgeData S →ₗ[ℝ] Field n) : EdgeData S →ₗ[ℝ] Field n :=
  L - R

/-! ## The paper's body-diagonal six-star with a two-tetrahedron cap -/

def bodyA : Point := ![0, 0, 0]
def bodyB : Point := ![1, 1, 1]

def ringVertices : Fin 7 → Point :=
  ![![1, 0, 0], ![1, 1, 0], ![0, 1, 0],
    ![0, 1, 1], ![0, 0, 1], ![1, 0, 1], ![1, 1, 2]]

def bodyCapVertices : Fin 8 → Fin 4 → Point :=
  ![![bodyA, bodyB, ringVertices 0, ringVertices 1],
    ![bodyA, bodyB, ringVertices 1, ringVertices 2],
    ![bodyA, bodyB, ringVertices 2, ringVertices 3],
    ![bodyA, bodyB, ringVertices 3, ringVertices 4],
    ![bodyA, bodyB, ringVertices 4, ringVertices 5],
    ![bodyA, bodyB, ringVertices 5, ringVertices 0],
    ![ringVertices 4, ringVertices 5, bodyB, ringVertices 6],
    ![ringVertices 4, bodyB, ringVertices 6, ringVertices 3]]

def bodyCapPatch : Patch 8 6 where
  vertices := bodyCapVertices
  A := bodyA
  B := bodyB
  targetCells := Fin.castLEEmb (by decide : 6 ≤ 8)
  preliminaryCells := {0, 1, 2, 3, 4, 5}

/-- A concrete, assumption-free Prop for the central six-star construction.
It uses the full compatibility space R^6. Its existence proof is still to be written. -/
def BodyDiagonalQuarticStatement : Prop :=
  QuarticLiftRepairStatement bodyCapPatch ⊤

/-- The sum of the six original-cell moments, as an actual linear functional. -/
def totalSixMoment : (Fin 6 → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : Fin 6, LinearMap.proj i

abbrev ZeroSumSixMoments := LinearMap.ker totalSixMoment

/-- The stronger moment-only repair claim for the six-star plus cap.
Every zero-sum six-vector is reproduced, with zero moments on the two cap cells.
This proposition is also stated, not proved. -/
def BodyDiagonalMomentRepairStatement : Prop :=
  ∃ repair : ZeroSumSixMoments →ₗ[ℝ] Field 8,
    ∀ z, IsAdmissibleQuarticField bodyCapPatch (repair z) ∧
      HasZeroAllEdgeTraces bodyCapPatch (repair z) ∧
      (∀ i : Fin 6,
        moments bodyCapPatch (repair z) (bodyCapPatch.targetCells i) =
          (z : Fin 6 → ℝ) i) ∧
      moments bodyCapPatch (repair z) 6 = 0 ∧
      moments bodyCapPatch (repair z) 7 = 0

#check QuarticLiftRepairStatement
#check BodyDiagonalQuarticStatement
#check BodyDiagonalMomentRepairStatement

end LeanProject.Quartic
