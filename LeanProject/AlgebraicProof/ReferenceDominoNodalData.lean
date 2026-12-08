import LeanProject.AlgebraicProof.DominoFieldCore
import LeanProject.AlgebraicProof.ReferenceBodyWeight
import LeanProject.AlgebraicProof.ReferenceFaceWeight
import LeanProject.AlgebraicProof.ReferenceCoordinateWeight
import LeanProject.AlgebraicProof.WeightedMomentsBodyGeometry

noncomputable section
open LeanProject.Quartic
open LeanProject.Quartic.Boundary
open LeanProject.Quartic.InteriorFace

namespace LeanProject.Algebraic

theorem reference_triple_zero (a b c : ℝ) (h : a = 0 ∨ b = 0 ∨ c = 0) : a*b*c = 0 :=
  h.elim (fun h => by simp [h])
    (fun h => h.elim (fun h => by simp [h]) (fun h => by simp [h]))

def bodyDominoNodalData (i : Fin 6) :
    DominoNodalData bodyCapPatch bodyLambda 0 1 (weightedBodyNode i) where
  degree := bodyLambda_degree
  agrees := bodyLambda_eval_agrees
  ids := bodyVertexIds
  edge_value := bodyLambda_nodal_edge
  ab := by decide
  ac := fun h => (by omega : (0 : ℕ) ≠ i.val+2) (congrArg Fin.val h)
  bc := fun h => (by omega : (1 : ℕ) ≠ i.val+2) (congrArg Fin.val h)
  boundary := fun J x hx hf => reference_triple_zero _ _ _
    ((body_boundary_AB_zero J x hx hf).elim Or.inl (fun h => Or.inr (Or.inl h)))

def faceDominoNodalData (i : Fin 4) :
    DominoNodalData facePatch faceLambda 0 1 (Fin.natAdd 2 i) where
  degree := faceLambda_degree
  agrees := faceLambda_agrees
  ids := faceVertexIds
  edge_value := faceLambda_nodal_edge
  ab := by decide
  ac := fun h => (by omega : (0 : ℕ) ≠ 2+i.val) (congrArg Fin.val h)
  bc := fun h => (by omega : (1 : ℕ) ≠ 2+i.val) (congrArg Fin.val h)
  boundary := fun J x hx hf => reference_triple_zero _ _ _
    ((face_frontier_factor J x hx hf).elim Or.inl (fun h => Or.inr (Or.inl h)))

def coordinateDominoNodalData3 :
    DominoNodalData boundaryCoordinatePatch coordinateLambda 0 1 3 where
  degree := coordinateLambda_degree
  agrees := coordinateLambda_eval_agrees
  ids := coordinateVertexIds
  edge_value := coordinateLambda_nodal_edge
  ab := by decide
  ac := by decide
  bc := by decide
  boundary := fun J x hx hf => reference_triple_zero _ _ _
    (coordinate_boundary_face_zero 0 J x hx hf)

def coordinateDominoNodalData4 :
    DominoNodalData boundaryCoordinatePatch coordinateLambda 0 1 4 where
  degree := coordinateLambda_degree
  agrees := coordinateLambda_eval_agrees
  ids := coordinateVertexIds
  edge_value := coordinateLambda_nodal_edge
  ab := by decide
  ac := by decide
  bc := by decide
  boundary := fun J x hx hf => reference_triple_zero _ _ _
    (coordinate_boundary_face_zero 1 J x hx hf)

#print axioms bodyDominoNodalData
#print axioms faceDominoNodalData
#print axioms coordinateDominoNodalData3
#print axioms coordinateDominoNodalData4

end LeanProject.Algebraic
