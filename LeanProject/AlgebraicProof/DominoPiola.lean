import LeanProject.AlgebraicProof.DominoData
import LeanProject.QuarticProof.PiolaStatements

noncomputable section
open MvPolynomial
namespace LeanProject.Algebraic
open LeanProject.Quartic

variable {n m : ℕ}

theorem piola_polynomial_degree (e : Point ≃ᵃ[ℝ] Point) (v : Field n) (k : ℕ)
    (hv : HasDegreeAtMost k v) : HasDegreeAtMost k (piolaField e v) :=
  fun K i => totalDegree_finsetSum_le (fun j _ =>
    (totalDegree_mul _ _).trans
      ((Nat.add_le_add (totalDegree_C _).le
        ((polynomial_substitution_degree _ (affineCoordinatePolynomial_degree _) _).trans
          (hv K j))).trans (by simp)))

theorem piola_polynomial_admissible (P : Patch n m) (e : Point ≃ᵃ[ℝ] Point)
    (v : Field n) (k : ℕ) (hv : IsAdmissiblePolynomialField P k v) :
    IsAdmissiblePolynomialField (affinePatch P e) k (piolaField e v) :=
  ⟨piola_polynomial_degree e v k hv.1, piola_agrees P e v hv.2.1,
    piola_outer_zero P e v hv.2.2⟩

def DominoCertificate.piola {P : Patch n m} {K L : Fin n}
    (D : DominoCertificate P K L) (e : Point ≃ᵃ[ℝ] Point)
    (hdet : |LinearMap.det e.toAffineMap.linear| = 1) :
    DominoCertificate (affinePatch P e) K L where
  field := piolaField e D.field
  admissible := piola_polynomial_admissible P e D.field 5 D.admissible
  edges := piola_all_edges_zero P e D.field D.edges
  outside J hK hL := funext fun j => by simp [piolaField, D.outside J hK hL]
  moment := (piola_moments P e hdet D.field).trans D.moment

def DominoChain.piola {P : Patch n m} {N : ℕ} (D : DominoChain P N)
    (e : Point ≃ᵃ[ℝ] Point) (hdet : |LinearMap.det e.toAffineMap.linear| = 1) :
    DominoChain (affinePatch P e) N where
  order := D.order
  covers := D.covers
  transfer i := (D.transfer i).piola e hdet

#print axioms DominoCertificate.piola
#print axioms DominoChain.piola
end LeanProject.Algebraic
