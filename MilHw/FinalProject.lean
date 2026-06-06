import Mathlib

open scoped BigOperators

/-!
# Representing Finiteness in Lean


-/

namespace FinitenessProject

section SetFinite

variable {α β : Type*}

/-
The empty set is finite. This is the simplest example of a finite subset.
-/
theorem finite_empty :
    (∅ : Set α).Finite := by
  exact Set.finite_empty

/-
A singleton set is finite. This says that a set with one element is finite.
-/
theorem finite_singleton (a : α) :
    ({a} : Set α).Finite := by
  exact Set.finite_singleton a

/-
If `S` and `T` are finite subsets of a type, then their union is finite.
This uses the existing Mathlib lemma for finite unions.
-/
theorem finite_union_of_finite (S T : Set α)
    (hS : S.Finite) (hT : T.Finite) :
    (S ∪ T).Finite := by
  exact hS.union hT

/-
If `S` is a finite subset of `α` and `f : α → β` is any function, then the image
of `S` under `f` is finite. This is an important way that finiteness interacts
with functions.
-/
theorem finite_image_of_finite (S : Set α) (f : α → β)
    (hS : S.Finite) :
    (f '' S).Finite := by
  exact hS.image f

/-
The union of a finite set with a singleton is finite. This combines the previous
facts about finite unions and finite singletons.
-/
theorem finite_union_singleton (S : Set α) (a : α)
    (hS : S.Finite) :
    (S ∪ {a}).Finite := by
  exact hS.union (Set.finite_singleton a)

end SetFinite

section Finsets

variable {α β : Type*} [DecidableEq β]

/-
A `Finset` can be coerced to a `Set`, and the resulting set is finite.
This connects the concrete `Finset` representation with the `Set.Finite`
representation.
-/
theorem finset_to_set_finite (S : Finset α) :
    (S : Set α).Finite := by
  exact S.finite_toSet

/-
For finsets, membership in the image of a function can be rewritten as an
existential statement. This is one of the main API lemmas for `Finset.image`.
-/
theorem mem_finset_image (S : Finset α) (f : α → β) (y : β) :
    y ∈ S.image f ↔ ∃ x ∈ S, f x = y := by
  exact Finset.mem_image

/-
If `x` is in a finset `S`, then `f x` is in the image of `S`.
This is the forward direction of the image membership theorem.
-/
theorem image_contains_value (S : Finset α) (f : α → β)
    (x : α) (hx : x ∈ S) :
    f x ∈ S.image f := by
  exact Finset.mem_image_of_mem f hx

/-
The image operation is monotone: if `S` is contained in `T`, then the image of
`S` is contained in the image of `T`.
-/
theorem finset_image_mono (S T : Finset α) (f : α → β)
    (hST : S ⊆ T) :
    S.image f ⊆ T.image f := by
  intro y hy
  rw [Finset.mem_image] at hy
  rcases hy with ⟨x, hx, rfl⟩
  exact Finset.mem_image_of_mem f (hST hx)

/-
The empty finset maps to the empty finset under any function. This is a small
example of simplifying a `Finset.image` expression.
-/
theorem image_empty (f : α → β) :
    (∅ : Finset α).image f = ∅ := by
  simp

/-
If `S` is contained in `T`, then every value obtained from an element of `S`
is also obtained from an element of `T`. This is a pointwise version of image
monotonicity.
-/
theorem image_value_mem_of_subset (S T : Finset α) (f : α → β)
    (hST : S ⊆ T) (x : α) (hx : x ∈ S) :
    f x ∈ T.image f := by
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

/-
The range of zero is the empty finset. This is a basic example of how
`Finset.range` behaves at the starting value.
-/
theorem range_zero :
    Finset.range 0 = ∅ := by
  simp

/-
The element `0` is in `Finset.range (n + 1)` for every natural number `n`.
This shows that `Finset.range (n + 1)` contains the first natural number.
-/
theorem zero_mem_range_succ (n : ℕ) :
    0 ∈ Finset.range (n + 1) := by
  simp

end FiniteTypes

section MoreFinsets

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
omit [DecidableEq α] in
/-
If every value `f x` coming from an element of `S` lies in `U`,
then the entire image of `S` under `f` is contained in `U`.
This proof uses the membership theorem for `Finset.image` and unpacks
the existential statement it gives.
-/
theorem image_subset_of_forall_mem
    (S : Finset α) (U : Finset β) (f : α → β)
    (h : ∀ x : α, x ∈ S → f x ∈ U) :
    S.image f ⊆ U := by
  intro y hy
  rw [Finset.mem_image] at hy
  rcases hy with ⟨x, hxS, hxy⟩
  rw [← hxy]
  exact h x hxS

/-
The image of a union of finsets is contained in the union of the images.
This is one direction of the usual image-union identity.
-/
theorem image_union_subset
    (S T : Finset α) (f : α → β) :
    (S ∪ T).image f ⊆ S.image f ∪ T.image f := by
  intro y hy
  rw [Finset.mem_image] at hy
  rcases hy with ⟨x, hxUnion, hxy⟩
  rw [Finset.mem_union] at hxUnion
  rw [← hxy]
  cases hxUnion with
  | inl hxS =>
      exact Finset.mem_union_left (T.image f) (Finset.mem_image_of_mem f hxS)
  | inr hxT =>
      exact Finset.mem_union_right (S.image f) (Finset.mem_image_of_mem f hxT)

/-
The other direction: if an element is in one of the two images, then it is
in the image of the union.
-/
theorem subset_image_union
    (S T : Finset α) (f : α → β) :
    S.image f ∪ T.image f ⊆ (S ∪ T).image f := by
  intro y hy
  rw [Finset.mem_union] at hy
  cases hy with
  | inl hyS =>
      rw [Finset.mem_image] at hyS
      rcases hyS with ⟨x, hxS, hxy⟩
      rw [← hxy]
      apply Finset.mem_image_of_mem
      rw [Finset.mem_union]
      exact Or.inl hxS
  | inr hyT =>
      rw [Finset.mem_image] at hyT
      rcases hyT with ⟨x, hxT, hxy⟩
      rw [← hxy]
      apply Finset.mem_image_of_mem
      rw [Finset.mem_union]
      exact Or.inr hxT

/-
Combining the previous two inclusions gives the full equality:
the image of a union is the union of the images.
-/
theorem image_union_eq
    (S T : Finset α) (f : α → β) :
    (S ∪ T).image f = S.image f ∪ T.image f := by
  apply Finset.Subset.antisymm
  · exact image_union_subset S T f
  · exact subset_image_union S T f

end MoreFinsets

end FinitenessProject
