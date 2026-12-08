import LeanProject.QuarticProof.BoundaryCoordinateFields

noncomputable section

open scoped BigOperators

namespace LeanProject.Quartic.Boundary

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def coordinateLambdaExpanded : Fin 6 → Fin 8 → Poly :=
  ![![affinePolynomial ![1,1,0,-1], affinePolynomial ![-1,0,-1,1],
      affinePolynomial ![1,-1,0,0], affinePolynomial ![0,0,1,0], 0, 0, 0, 0],
    ![affinePolynomial ![2,0,0,-1], affinePolynomial ![-1,0,-1,1], 0,
      affinePolynomial ![1,-1,1,0], affinePolynomial ![-1,1,0,0], 0, 0, 0],
    ![affinePolynomial ![2,0,0,-1], affinePolynomial ![0,-1,0,1], 0, 0,
      affinePolynomial ![0,0,1,0], affinePolynomial ![-1,1,-1,0], 0, 0],
    ![affinePolynomial ![0,1,-1,0], 0, affinePolynomial ![1,-1,0,0],
      affinePolynomial ![-1,0,0,1], 0, 0, affinePolynomial ![1,0,1,-1], 0],
    ![0, affinePolynomial ![0,1,-1,0], affinePolynomial ![2,0,0,-1],
      affinePolynomial ![0,0,1,0], 0, 0, 0, affinePolynomial ![-1,-1,0,1]],
    ![affinePolynomial ![1,0,-1,0], 0, 0, affinePolynomial ![0,-1,0,1],
      affinePolynomial ![-1,1,0,0], 0, affinePolynomial ![1,0,1,-1], 0]]

theorem coordinateLambda_expanded :
    ∀ K a, coordinateLambda K a = coordinateLambdaExpanded K a := by
  norm_num [Fin.forall_fin_succ, coordinateLambda, coordinateLocalLambda,
    coordinateLocalData, coordinateVertexIds, coordinateLambdaExpanded,
    Fin.sum_univ_succ, Fin.ext_iff, -Fin.val_eq_zero_iff,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]

#print axioms coordinateLambda_expanded

end LeanProject.Quartic.Boundary
