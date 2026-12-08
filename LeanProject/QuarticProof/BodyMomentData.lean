import LeanProject.QuarticProof.BodyFields

noncomputable section
open MvPolynomial
namespace LeanProject.Quartic

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

def bodyCxyz (r : ℝ) (a b c : ℕ) : Poly :=
  C r * X 0 ^ a * X 1 ^ b * X 2 ^ c

def bodyFanPullbackData : Fin 4 → Fin 8 → Poly :=
  ![![0,
      ((bodyCxyz (2 : ℝ) 0 0 2) + (bodyCxyz (-2 : ℝ) 0 1 1) + (bodyCxyz (-2 : ℝ) 1 0 2) + (bodyCxyz (2 : ℝ) 1 1 1)),
      ((bodyCxyz (-2 : ℝ) 0 0 2) + (bodyCxyz (2 : ℝ) 0 1 1) + (bodyCxyz (2 : ℝ) 1 0 2) + (bodyCxyz (-2 : ℝ) 1 1 1)),
      ((bodyCxyz (-2 : ℝ) 0 1 1) + (bodyCxyz (2 : ℝ) 1 0 1) + (bodyCxyz (2 : ℝ) 1 1 1) + (bodyCxyz (-2 : ℝ) 2 0 1)),
      ((bodyCxyz (2 : ℝ) 0 1 1) + (bodyCxyz (-2 : ℝ) 1 0 1) + (bodyCxyz (-2 : ℝ) 1 1 1) + (bodyCxyz (2 : ℝ) 2 0 1)),
      0,
      0,
      0],
    ![((bodyCxyz (2 : ℝ) 0 1 1) + (bodyCxyz (-2 : ℝ) 1 0 1) + (bodyCxyz (-2 : ℝ) 1 1 1) + (bodyCxyz (2 : ℝ) 2 0 1)),
      0,
      0,
      ((bodyCxyz (2 : ℝ) 0 0 2) + (bodyCxyz (-2 : ℝ) 0 1 1) + (bodyCxyz (-2 : ℝ) 1 0 2) + (bodyCxyz (2 : ℝ) 1 1 1)),
      ((bodyCxyz (-2 : ℝ) 0 0 2) + (bodyCxyz (2 : ℝ) 0 1 1) + (bodyCxyz (2 : ℝ) 1 0 2) + (bodyCxyz (-2 : ℝ) 1 1 1)),
      ((bodyCxyz (-2 : ℝ) 0 1 1) + (bodyCxyz (2 : ℝ) 1 0 1) + (bodyCxyz (2 : ℝ) 1 1 1) + (bodyCxyz (-2 : ℝ) 2 0 1)),
      0,
      0],
    ![((bodyCxyz (-2 : ℝ) 0 1 1) + (bodyCxyz (2 : ℝ) 1 0 1) + (bodyCxyz (2 : ℝ) 1 1 1) + (bodyCxyz (-2 : ℝ) 2 0 1)),
      ((bodyCxyz (2 : ℝ) 0 1 1) + (bodyCxyz (-2 : ℝ) 1 0 1) + (bodyCxyz (-2 : ℝ) 1 1 1) + (bodyCxyz (2 : ℝ) 2 0 1)),
      0,
      0,
      ((bodyCxyz (2 : ℝ) 0 0 2) + (bodyCxyz (-2 : ℝ) 0 1 1) + (bodyCxyz (-2 : ℝ) 1 0 2) + (bodyCxyz (2 : ℝ) 1 1 1)),
      ((bodyCxyz (-2 : ℝ) 0 0 2) + (bodyCxyz (2 : ℝ) 0 1 1) + (bodyCxyz (2 : ℝ) 1 0 2) + (bodyCxyz (-2 : ℝ) 1 1 1)),
      0,
      0],
    ![((bodyCxyz (2 : ℝ) 0 0 2) + (bodyCxyz (-2 : ℝ) 0 1 1) + (bodyCxyz (-2 : ℝ) 1 0 2) + (bodyCxyz (2 : ℝ) 1 1 1)),
      ((bodyCxyz (-2 : ℝ) 0 0 2) + (bodyCxyz (2 : ℝ) 0 1 1) + (bodyCxyz (2 : ℝ) 1 0 2) + (bodyCxyz (-2 : ℝ) 1 1 1)),
      ((bodyCxyz (-2 : ℝ) 0 1 1) + (bodyCxyz (2 : ℝ) 1 0 1) + (bodyCxyz (2 : ℝ) 1 1 1) + (bodyCxyz (-2 : ℝ) 2 0 1)),
      ((bodyCxyz (2 : ℝ) 0 1 1) + (bodyCxyz (-2 : ℝ) 1 0 1) + (bodyCxyz (-2 : ℝ) 1 1 1) + (bodyCxyz (2 : ℝ) 2 0 1)),
      0,
      0,
      0,
      0]]

def bodyWPullbackData : Fin 8 → Poly :=
  ![((bodyCxyz (4 : ℝ) 0 1 1) + (bodyCxyz (-4 : ℝ) 1 0 1) + (bodyCxyz (-4 : ℝ) 1 1 1) + (bodyCxyz (4 : ℝ) 2 0 1)),
    ((bodyCxyz (-4 : ℝ) 0 0 2) + (bodyCxyz (4 : ℝ) 0 1 1) + (bodyCxyz (4 : ℝ) 1 0 2) + (bodyCxyz (-4 : ℝ) 1 1 1)),
    0,
    ((bodyCxyz (4 : ℝ) 0 1 2) + (bodyCxyz (-4 : ℝ) 0 2 1) + (bodyCxyz (-4 : ℝ) 1 0 2) + (bodyCxyz (4 : ℝ) 1 1 1)),
    ((bodyCxyz (-4 : ℝ) 0 1 2) + (bodyCxyz (4 : ℝ) 0 2 1) + (bodyCxyz (4 : ℝ) 1 0 2) + (bodyCxyz (-4 : ℝ) 1 1 1)),
    0,
    0,
    0]

end LeanProject.Quartic
