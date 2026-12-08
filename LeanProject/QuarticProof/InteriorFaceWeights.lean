import LeanProject.QuarticProof.InteriorFacePullbacks
import LeanProject.QuarticProof.IntegralCalculations

noncomputable section
open MvPolynomial
namespace LeanProject.Quartic.InteriorFace

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def faceCxyz (r : ℝ) (a b c : ℕ) : Poly := C r * X 0 ^ a * X 1 ^ b * X 2 ^ c

def faceExpansionA2 : Poly :=
  faceCxyz 1 0 0 1 + faceCxyz (-4) 1 0 1 + faceCxyz 3 2 0 1 +
    faceCxyz 2 0 1 1 + faceCxyz (-2) 1 1 1
def faceExpansionA3 : Poly :=
  faceCxyz 1 0 0 1 + faceCxyz (-2) 1 0 1 + faceCxyz 1 2 0 1 +
    faceCxyz (-2) 0 1 1 + faceCxyz 2 1 1 1 + faceCxyz 2 0 0 2 + faceCxyz (-2) 1 0 2
def faceExpansionB2 : Poly :=
  faceCxyz 1 0 0 2 + faceCxyz (-1) 1 0 2 + faceCxyz (-2) 1 0 1 +
    faceCxyz 2 2 0 1 + faceCxyz 2 0 1 1 + faceCxyz (-2) 1 1 1
def faceExpansionB3 : Poly :=
  faceCxyz 3 0 0 2 + faceCxyz (-3) 1 0 2 +
    faceCxyz (-2) 0 1 1 + faceCxyz 2 1 1 1

theorem faceReferenceA2_expansion : faceReferenceA2 = faceExpansionA2 := by
  norm_num [faceReferenceA2, faceExpansionA2, faceCxyz, map_ofNat]
  ring
theorem faceReferenceA3_expansion : faceReferenceA3 = faceExpansionA3 := by
  norm_num [faceReferenceA3, faceExpansionA3, faceCxyz, map_ofNat]
  ring
theorem faceReferenceB2_expansion : faceReferenceB2 = faceExpansionB2 := by
  norm_num [faceReferenceB2, faceExpansionB2, faceCxyz, map_ofNat]
  ring
theorem faceReferenceB3_expansion : faceReferenceB3 = faceExpansionB3 := by
  norm_num [faceReferenceB3, faceExpansionB3, faceCxyz, map_ofNat]
  ring

theorem faceReferenceA2_weight : polynomialMomentFormula faceReferenceA2 = 0 := by
  rw [faceReferenceA2_expansion]
  norm_num only [faceExpansionA2, faceCxyz, map_add, polynomialMomentFormula_Cxyz]
theorem faceReferenceA3_weight : polynomialMomentFormula faceReferenceA3 = 0 := by
  rw [faceReferenceA3_expansion]
  norm_num only [faceExpansionA3, faceCxyz, map_add, polynomialMomentFormula_Cxyz]
theorem faceReferenceB2_weight : polynomialMomentFormula faceReferenceB2 = 0 := by
  rw [faceReferenceB2_expansion]
  norm_num only [faceExpansionB2, faceCxyz, map_add, polynomialMomentFormula_Cxyz]
theorem faceReferenceB3_weight : polynomialMomentFormula faceReferenceB3 = 0 := by
  rw [faceReferenceB3_expansion]
  norm_num only [faceExpansionB3, faceCxyz, map_add, polynomialMomentFormula_Cxyz]

theorem face_abs_det : ∀ K : Fin 4,
    |LinearMap.det (tetraAffine (facePatch.vertices K)).linear| = 1 := by
  norm_num [Fin.forall_fin_succ, ← LinearMap.det_toMatrix', tetraAffine,
    LinearMap.toMatrix'_apply, Matrix.det_fin_three, facePatch, faceA, faceB, faceRing,
    smul_eq_mul, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Pi.single_apply, Fin.ext_iff]

#print axioms faceReferenceA2_weight
#print axioms faceReferenceA3_weight
#print axioms faceReferenceB2_weight
#print axioms faceReferenceB3_weight
#print axioms face_abs_det

end LeanProject.Quartic.InteriorFace
