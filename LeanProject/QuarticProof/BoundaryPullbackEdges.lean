import LeanProject.QuarticProof.IntegralAffine

noncomputable section

namespace LeanProject.Quartic.Boundary

theorem tetraAffine_segmentPoint (v : Fin 4 → Point) (i j : Fin 4) (t : ℝ) :
    tetraAffine v (segmentPoint (bodyCapVertices 0 i) (bodyCapVertices 0 j) t) =
      segmentPoint (v i) (v j) t := by
  simpa only [AffineMap.lineMap_apply_module, tetraAffine_vertex] using
    (tetraAffine v).apply_lineMap (bodyCapVertices 0 i) (bodyCapVertices 0 j) t

theorem divergenceValue_edge_eq_pullback {n m : ℕ} (P : Patch n m)
    (v : Field n) (K : Fin n) (i j : Fin 4) (t : ℝ) :
    divergenceValue v K (segmentPoint (P.vertices K i) (P.vertices K j) t) =
      MvPolynomial.eval (segmentPoint (bodyCapVertices 0 i) (bodyCapVertices 0 j) t)
        (tetraPullback (P.vertices K) (divergence v K)) :=
  (congrArg (fun y => MvPolynomial.eval y (divergence v K))
    (tetraAffine_segmentPoint (P.vertices K) i j t)).symm.trans
      (eval_tetraPullback (P.vertices K) (divergence v K)
        (segmentPoint (bodyCapVertices 0 i) (bodyCapVertices 0 j) t)).symm

end LeanProject.Quartic.Boundary
