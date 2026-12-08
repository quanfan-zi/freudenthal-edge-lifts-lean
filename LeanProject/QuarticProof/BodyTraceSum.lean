import LeanProject.QuarticProof.BodyTraceLinear

noncomputable section
open scoped BigOperators
namespace LeanProject.Quartic

theorem body_trace_add {n : ℕ} (v w : Field n) (K : Fin n) (x : Point) :
    divergenceValue (v + w) K x = divergenceValue v K x + divergenceValue w K x :=
  (divergenceValueLinearMap K x).map_add v w

theorem body_trace_smul {n : ℕ} (r : ℝ) (v : Field n) (K : Fin n) (x : Point) :
    divergenceValue (r • v) K x = r * divergenceValue v K x :=
  (divergenceValueLinearMap K x).map_smul r v

theorem body_trace_sum {n : ℕ} {α : Type*} (s : Finset α) (f : α → Field n)
    (K : Fin n) (x : Point) :
    divergenceValue (∑ i ∈ s, f i) K x = ∑ i ∈ s, divergenceValue (f i) K x :=
  map_sum (divergenceValueLinearMap K x) f s

def otherEdgeZeroSubmodule {n m : ℕ} (P : Patch n m) : Submodule ℝ (Field n) where
  carrier := HasZeroOtherEdgeTraces P
  zero_mem' := fun K i j hij hn t ht =>
    (divergenceValueLinearMap K (segmentPoint (P.vertices K i) (P.vertices K j) t)).map_zero
  add_mem' := fun hv hw K i j hij hn t ht =>
    ((divergenceValueLinearMap K _).map_add _ _).trans
      ((congrArg₂ (· + ·) (hv K i j hij hn t ht) (hw K i j hij hn t ht)).trans (add_zero 0))
  smul_mem' := fun r v hv K i j hij hn t ht =>
    ((divergenceValueLinearMap K _).map_smul r v).trans
      ((congrArg (r • ·) (hv K i j hij hn t ht)).trans (smul_zero r))

#print axioms otherEdgeZeroSubmodule
end LeanProject.Quartic
