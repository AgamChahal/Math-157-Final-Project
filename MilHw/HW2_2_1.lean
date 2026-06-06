import Mathlib.Data.Real.Basic
import Mathlib.Tactic

section Calculating
/-!
For the first exercise, I used `ring` instead of the step-by-step
`rw` proof. This is different because the answer key
rearranges the factors manually using assoc/comm, while mine
lets Lean verify the polynomial identity automatically.
-/
variable {R : Type*} [CommRing R]

example (a b c : R) : c * b * a = b * (a * c) := by
  ring


example (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc]
  rw [mul_comm a b]
  rw [mul_assoc]

example (a b c : R) : a * (b * c) = b * (c * a) := by
  ring

example (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc]
  rw [mul_comm a b]
  rw [mul_assoc]

example (a b c d e f : R) (h : b * c = e * f) :
    a * b * c * d = a * e * f * d := by
  rw [mul_assoc a b c]
  rw [h]
  rw [← mul_assoc a e f]

example (a b c d : R) (hyp : c = b * a - d) (hyp' : d = a * b) :
    c = 0 := by
  rw [hyp, hyp']
  rw [mul_comm b a]
  rw [sub_self]

example : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  calc
    (a + b) * (a + b) = a * a + b * a + (a * b + b * b) := by
      rw [mul_add, add_mul, add_mul]
    _ = a * a + (b * a + a * b) + b * b := by
      rw [← add_assoc, add_assoc (a * a)]
    _ = a * a + 2 * (a * b) + b * b := by
      rw [mul_comm b a, ← two_mul]

example (a b c d : R) : (a + b) * (c + d) = a * c + a * d + b * c + b * d := by
  ring

example (a b : R) : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
  rw [sub_eq_add_neg]
  ring


end Calculating
