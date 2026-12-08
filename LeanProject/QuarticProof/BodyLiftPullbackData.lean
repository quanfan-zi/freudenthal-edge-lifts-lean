import LeanProject.QuarticProof.BodyBubbleData

noncomputable section
namespace LeanProject.Quartic

def referenceLiftA : Poly :=
  bodyCxyz 1 0 0 1 + bodyCxyz (-2) 1 0 1 + bodyCxyz 1 2 0 1

def referenceLiftB : Poly :=
  bodyCxyz 1 0 0 2 + bodyCxyz (-1) 1 0 2

def bodyLiftABubble2 : Fin 6 → Fin 8 → ℝ :=
  ![![-2,0,0,0,0,0,0,0],
    ![0,0,-2,2,0,0,0,0],
    ![0,0,0,-2,0,0,0,0],
    ![0,0,0,0,0,0,0,0],
    ![0,0,0,0,-2,0,0,0],
    ![0,0,0,0,0,0,0,0]]

def bodyLiftABubble3 : Fin 6 → Fin 8 → ℝ :=
  ![![0,0,0,0,2,-2,0,0],
    ![0,-2,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0],
    ![0,0,-2,0,0,0,0,0],
    ![0,0,2,-2,0,0,0,0],
    ![0,0,0,0,-2,0,0,0]]

def bodyLiftBBubble2 : Fin 6 → Fin 8 → ℝ :=
  ![![0,0,0,0,0,0,0,0],
    ![0,0,-2,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0],
    ![0,0,0,0,-2,0,0,0],
    ![0,0,0,0,0,0,0,0],
    ![-2,0,0,0,0,0,0,0]]

def bodyLiftBBubble3 : Fin 6 → Fin 8 → ℝ :=
  ![![0,0,0,0,0,-2,0,0],
    ![0,0,0,0,0,0,0,0],
    ![0,-2,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0],
    ![0,0,0,-2,0,0,0,0],
    ![0,0,0,0,0,0,0,0]]

def bodyLiftAMomentData : Fin 6 → Fin 8 → ℝ :=
  ![![0,0,0,0,1,-1,0,0],
    ![0,0,-1,1,0,0,0,0],
    ![0,0,1,-1,0,0,0,0],
    ![0,0,-1,1,0,0,0,0],
    ![0,0,1,-1,0,0,0,0],
    ![0,0,0,0,-1,1,0,0]]

def bodyLiftBMomentData : Fin 6 → Fin 8 → ℝ :=
  ![![1,0,0,0,0,-1,0,0],
    ![0,1,-1,0,0,0,0,0],
    ![0,-1,1,0,0,0,0,0],
    ![0,0,0,1,-1,0,0,0],
    ![0,0,0,-1,1,0,0,0],
    ![-1,0,0,0,0,1,0,0]]

def bodyLiftAPullbackData (i : Fin 6) (K : Fin 8) : Poly :=
  ((if K.val = i.val then 1 else 0) : ℝ) • referenceLiftA +
    bodyLiftABubble2 i K • referenceBubble 3 +
    bodyLiftABubble3 i K • referenceBubble 2

def bodyLiftBPullbackData (i : Fin 6) (K : Fin 8) : Poly :=
  ((if K.val = i.val then 1 else 0) : ℝ) • referenceLiftB +
    bodyLiftBBubble2 i K • referenceBubble 3 +
    bodyLiftBBubble3 i K • referenceBubble 2

end LeanProject.Quartic
