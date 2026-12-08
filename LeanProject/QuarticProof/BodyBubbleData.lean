import LeanProject.QuarticProof.BodyMomentWeights

noncomputable section
open MvPolynomial
namespace LeanProject.Quartic

/-- Cubic face bubbles on the common ordered reference tetrahedron. -/
def referenceBubble : Fin 4 → Poly :=
  ![bodyLocalLambda 0 1 * bodyLocalLambda 0 2 * bodyLocalLambda 0 3,
    bodyLocalLambda 0 0 * bodyLocalLambda 0 2 * bodyLocalLambda 0 3,
    bodyLocalLambda 0 0 * bodyLocalLambda 0 1 * bodyLocalLambda 0 3,
    bodyLocalLambda 0 0 * bodyLocalLambda 0 1 * bodyLocalLambda 0 2]

def bodyFanBubbleIndex : Fin 4 → Fin 8 → Fin 4 :=
  ![![0,2,2,3,3,0,0,0], ![3,0,0,2,2,3,0,0],
    ![3,3,0,0,2,2,0,0], ![2,2,3,3,0,0,0,0]]

def bodyWBubbleIndex : Fin 8 → Fin 4 := ![3,2,0,0,0,0,0,0]

end LeanProject.Quartic
