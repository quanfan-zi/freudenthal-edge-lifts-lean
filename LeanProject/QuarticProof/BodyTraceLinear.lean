import LeanProject.QuarticProof.Integrals

noncomputable section
namespace LeanProject.Quartic

def divergenceValueLinearMap {n : ℕ} (K : Fin n) (x : Point) :
    Field n →ₗ[ℝ] ℝ where
  toFun v := divergenceValue v K x
  map_add' v w := by
    simp only [divergenceValue, divergence_add, map_add]
  map_smul' r v := by
    simp only [divergenceValue, divergence_smul, MvPolynomial.smul_eval, smul_eq_mul, RingHom.id_apply]

def allEdgeZeroSubmodule {n m : ℕ} (P : Patch n m) : Submodule ℝ (Field n) where
  carrier := HasZeroAllEdgeTraces P
  zero_mem' := fun K i j hij t ht => (divergenceValueLinearMap K (segmentPoint (P.vertices K i) (P.vertices K j) t)).map_zero
  add_mem' := fun hv hw K i j hij t ht =>
    ((divergenceValueLinearMap K (segmentPoint (P.vertices K i) (P.vertices K j) t)).map_add _ _).trans
      ((congrArg₂ (· + ·) (hv K i j hij t ht) (hw K i j hij t ht)).trans (add_zero 0))
  smul_mem' := fun r v hv K i j hij t ht =>
    ((divergenceValueLinearMap K (segmentPoint (P.vertices K i) (P.vertices K j) t)).map_smul r v).trans
      ((congrArg (r • ·) (hv K i j hij t ht)).trans (smul_zero r))

#print axioms allEdgeZeroSubmodule
end LeanProject.Quartic

