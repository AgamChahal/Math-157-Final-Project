import Mathlib

open scoped BigOperators



namespace FinitenessProject

section SetFinite

variable {α β : Type*}

/-!
This file is a working fragment for my final project about finiteness in Lean.
The goal of the project is to study the different ways Lean represents finite
objects, especially through `Set.Finite`, `Finset`, `Finite`, and `Fintype`.

This fragment focuses on basic results about finite sets and finsets. The first
part uses `Set.Finite`, which treats finiteness as a property of a subset. The
second part uses `Finset`, which is Lean's concrete type of finite subsets. These
examples are meant to build toward a small collection of results about images,
unions, and finite constructions.
-/

/-
If `S` and `T` are finite subsets of a type, then their union is finite.
-/
theorem finite_union_of_finite (S T : Set α)
    (hS : S.Finite) (hT : T.Finite) :
    (S ∪ T).Finite := by
  exact hS.union hT

/-
If `S` is a finite subset of `α` and `f : α → β` is any function,
then the image of `S` under `f` is finite. This is important for my
project because it connects finiteness with functions.
-/
theorem finite_image_of_finite (S : Set α) (f : α → β)
    (hS : S.Finite) :
    (f '' S).Finite := by
  exact hS.image f

/-
A singleton set is finite.
-/
theorem finite_singleton (a : α) :
    ({a} : Set α).Finite := by
  exact Set.finite_singleton a

end SetFinite

section Finsets

variable {α β : Type*} [DecidableEq β]

/-
For finsets, membership in the image of a function can be rewritten as
an existential statement. This is one of the main API lemmas for `Finset.image`.
-/
theorem mem_finset_image (S : Finset α) (f : α → β) (y : β) :
    y ∈ S.image f ↔ ∃ x ∈ S, f x = y := by
  exact Finset.mem_image

/-
If `x` is in a finset `S`, then `f x` is in the image of `S`.
This is the forward direction of the previous theorem in a common usable form.
-/
theorem image_contains_value (S : Finset α) (f : α → β)
    (x : α) (hx : x ∈ S) :
    f x ∈ S.image f := by
  exact Finset.mem_image_of_mem f hx

/-
The image operation is monotone: if `S` is contained in `T`, then the image
of `S` is contained in the image of `T`.
-/
theorem finset_image_mono (S T : Finset α) (f : α → β)
    (hST : S ⊆ T) :
    S.image f ⊆ T.image f := by
  intro y hy
  rw [Finset.mem_image] at hy
  rcases hy with ⟨x, hx, rfl⟩
  exact Finset.mem_image_of_mem f (hST hx)

end Finsets

section FiniteTypes

/-
`Fin n` is the standard finite type with exactly `n` elements.
Lean can infer that it is a `Fintype`.
-/
example (n : ℕ) :
    Fintype (Fin n) := by
  infer_instance

/-
Products of finite types are finite. This example uses typeclass inference:
because Lean knows `α` and `β` are finite types, it can infer that `α × β`
is also finite.
-/
example (α β : Type*) [Fintype α] [Fintype β] :
    Fintype (α × β) := by
  infer_instance

/-
`Finset.range n` is the finite set `{0, 1, ..., n - 1}`.
Its cardinality is `n`.
-/
theorem card_range (n : ℕ) :
    (Finset.range n).card = n := by
  simp

/-
A small finite-sum example. Summing `1` over `Finset.range n` gives `n`.
This shows how `Finset` is used for finite sums.
-/
theorem sum_ones_range (n : ℕ) :
    Finset.sum (Finset.range n) (fun _ => (1 : ℕ)) = n := by
  simp

end FiniteTypes
