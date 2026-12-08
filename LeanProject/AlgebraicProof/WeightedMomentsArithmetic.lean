import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace LeanProject.Algebraic

theorem orderedWeight_difference_zero (a b c : ℕ) :
    (a : ℝ) * (1 / ((a-1+b+c+3 : ℕ) : ℝ) /
      ((b+c+2 : ℕ) : ℝ) / ((c+1 : ℕ) : ℝ)) =
      1 / ((b+c+2 : ℕ) : ℝ) / ((c+1 : ℕ) : ℝ) -
        1 / ((a+b+c+2 : ℕ) : ℝ) / ((c+1 : ℕ) : ℝ) := by
  cases a with
  | zero => norm_num
  | succ a =>
      norm_num [Nat.cast_add, Nat.cast_succ]
      field_simp (disch := positivity)
      ring

theorem orderedWeight_difference_one (a b c : ℕ) :
    (b : ℝ) * (1 / ((a+(b-1)+c+3 : ℕ) : ℝ) /
      (((b-1)+c+2 : ℕ) : ℝ) / ((c+1 : ℕ) : ℝ)) =
      1 / ((a+b+c+2 : ℕ) : ℝ) / ((c+1 : ℕ) : ℝ) -
        1 / ((a+b+c+2 : ℕ) : ℝ) / ((b+c+1 : ℕ) : ℝ) := by
  cases b with
  | zero => norm_num
  | succ b =>
      norm_num [Nat.cast_add, Nat.cast_succ]
      field_simp (disch := positivity)
      ring

theorem orderedWeight_difference_two (a b c : ℕ) :
    (c : ℝ) * (1 / ((a+b+(c-1)+3 : ℕ) : ℝ) /
      ((b+(c-1)+2 : ℕ) : ℝ) / (((c-1)+1 : ℕ) : ℝ)) =
      1 / ((a+b+c+2 : ℕ) : ℝ) / ((b+c+1 : ℕ) : ℝ) -
        (if c = 0 then 1 / ((a+b+2 : ℕ) : ℝ) / ((b+1 : ℕ) : ℝ) else 0) := by
  cases c with
  | zero => norm_num
  | succ c =>
      norm_num [Nat.cast_add, Nat.cast_succ]
      field_simp (disch := positivity)
      ring

#print axioms orderedWeight_difference_zero
#print axioms orderedWeight_difference_one
#print axioms orderedWeight_difference_two

end LeanProject.Algebraic
