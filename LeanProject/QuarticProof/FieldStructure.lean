import LeanProject.QuarticProof.BoundaryDegrees

noncomputable section
open scoped BigOperators

namespace LeanProject.Quartic

variable {n m v : ℕ}

def CoordinatesAgree (P : Patch n m) (lam : Fin n → Fin v → Poly) : Prop :=
  ∀ K L a x, x ∈ cell P K → x ∈ cell P L →
    MvPolynomial.eval x (lam K a) = MvPolynomial.eval x (lam L a)

theorem faceField_agrees_of_coordinates (P : Patch n m)
    (lam : Fin n → Fin v → Poly) (h : CoordinatesAgree P lam)
    (a b c : Fin v) (d : Point) :
    AgreesOnIntersections P (faceField lam a b c d) := by
  exact fun K L x hx hy => funext fun j => by
    simp [value, faceField, h K L a x hx hy, h K L b x hx hy, h K L c x hx hy]

theorem edgeField_agrees_of_coordinates (P : Patch n m)
    (lam : Fin n → Fin v → Poly) (h : CoordinatesAgree P lam)
    (a b : Fin v) (d : Point) :
    AgreesOnIntersections P (edgeField lam a b d) := by
  exact fun K L x hx hy => funext fun j => by
    simp [value, edgeField, h K L a x hx hy, h K L b x hx hy]

def admissibleQuarticSubmodule (P : Patch n m) : Submodule ℝ (Field n) where
  carrier := {u | IsAdmissibleQuarticField P u}
  zero_mem' := Boundary.admissible_zero P
  add_mem' hu hw := Boundary.admissible_add P hu hw
  smul_mem' c _ hu := Boundary.admissible_smul P hu c

theorem admissible_sub (P : Patch n m) {u w : Field n}
    (hu : IsAdmissibleQuarticField P u) (hw : IsAdmissibleQuarticField P w) :
    IsAdmissibleQuarticField P (u - w) := by
  exact (admissibleQuarticSubmodule P).sub_mem hu hw

theorem admissible_neg (P : Patch n m) {u : Field n}
    (hu : IsAdmissibleQuarticField P u) : IsAdmissibleQuarticField P (-u) := by
  exact (admissibleQuarticSubmodule P).neg_mem hu

theorem admissible_finset_sum {ι : Type*} (P : Patch n m) (s : Finset ι)
    (u : ι → Field n) (h : ∀ i ∈ s, IsAdmissibleQuarticField P (u i)) :
    IsAdmissibleQuarticField P (∑ i ∈ s, u i) := by
  exact (admissibleQuarticSubmodule P).sum_mem h

end LeanProject.Quartic
