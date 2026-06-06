import Mathlib

open Matrix
open scoped BigOperators

-- 1. Pigeonhole principle
def pigeonhole : Prop :=
  ∀ n : ℕ, n > 0 →
    ¬ ∃ f : Fin (n + 1) → Fin n, Function.Injective f

-- 2. 1 + 2 + ... + n = n(n+1)/2
def sum_formula : Prop :=
  ∀ n : ℕ,
    (∑ i in Finset.range n, (i + 1)) = n * (n + 1) / 2

-- 3. Intersection distributes over union
def inter_union_distrib {α : Type} : Prop :=
  ∀ A B C : Set α,
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)

-- 4. A square matrix with a left inverse also has a right inverse
def left_inverse_right_inverse : Prop :=
  ∀ n : ℕ,
    ∀ A B : Matrix (Fin n) (Fin n) ℝ,
      B * A = 1 → A * B = 1

-- 5. One extra proposition: determinant of a product
-- Math version: det(AB) = det(A) det(B)
def det_mul_statement : Prop :=
  ∀ n : ℕ,
    ∀ A B : Matrix (Fin n) (Fin n) ℝ,
      Matrix.det (A * B) = Matrix.det A * Matrix.det B
