import LeanProject.QuarticProof.InteriorFaceFields
import LeanProject.QuarticProof.IntegralAffine

noncomputable section
open MvPolynomial
namespace LeanProject.Quartic.InteriorFace

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def faceReferenceA2 : Poly :=
  (1-X 0)*X 2*((1-X 0)-2*(X 0-X 1))
def faceReferenceA3 : Poly :=
  (1-X 0)*X 2*((1-X 0)-2*(X 1-X 2))
def faceReferenceB2 : Poly :=
  (1-X 0)*X 2*(X 2-2*(X 0-X 1))
def faceReferenceB3 : Poly :=
  (1-X 0)*X 2*(X 2-2*(X 1-X 2))

theorem faceEndpointA_pullback : ∀ i K,
    tetraPullback (facePatch.vertices K) (divergence (faceEndpointA i) K) =
      if i = K then faceReferenceA2 else
        if i = faceNext K then faceReferenceA3 else 0 := by
  intro i K
  fin_cases i <;> fin_cases K
  all_goals norm_num [tetraPullback, tetraCoordinatePolynomial, divergence,
    faceEndpointA, faceField, faceLambda, Boundary.affinePolynomial,
    facePatch, faceA, faceB, faceRing, faceNext, Fin.natAdd,
    faceReferenceA2, faceReferenceA3,
    Fin.sum_univ_succ, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
    Fin.ext_iff, -Fin.val_eq_zero_iff, Pi.single_apply, map_ofNat,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    body_cons_val_five, Matrix.head_cons, Matrix.tail_cons]
  all_goals ring

#print axioms faceEndpointA_pullback

end LeanProject.Quartic.InteriorFace
