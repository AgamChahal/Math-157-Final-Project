import Mathlib
open scoped BigOperators

/-
Lemma 1
-/
theorem sequence_argument1
    (n : ℕ) (m : ℕ → ℤ)
    (h1 : ∀ i : ℕ, i + 1 < n → m (i + 1) ≤ m i + 1)
    (h2 : ∀ i j : ℕ, i < j → j < n →
      ¬ ∃ z : ℤ, m i = z - 1 ∧ m j = z + 1 ∧
        ∀ k : ℕ, i < k → k < j → m k = z) :
    ∀ i j : ℕ, i < j → j < n → m j ≤ m i + 1 := by
  have hmain :
      ∀ d i j : ℕ, j - i = d → i < j → j < n → m j ≤ m i + 1 := by
    intro d
    induction' d using Nat.strong_induction_on with d ih
    intro i j hd hij hjn
    by_cases hd1 : d = 1
    · have hji : j = i + 1 := by
        omega
      subst hji
      exact h1 i hjn
    · by_contra hbad
      let z : ℤ := m i + 1
      have hmj_lower : z + 1 ≤ m j := by
        dsimp [z]
        linarith
      have hmid : ∀ k : ℕ, i < k → k < j → m k = z := by
        intro k hik hkj
        have hk_lt_n : k < n := lt_trans hkj hjn
        have hkdiff : k - i < d := by
          omega
        have hjdiff : j - k < d := by
          omega
        have hki : m k ≤ m i + 1 := by
          exact ih (k - i) hkdiff i k rfl hik hk_lt_n
        have hjk : m j ≤ m k + 1 := by
          exact ih (j - k) hjdiff k j rfl hkj hjn
        dsimp [z]
        linarith
      have hij1 : i < j - 1 := by
        omega
      have hj1j : j - 1 < j := by
        omega
      have hmj1 : m (j - 1) = z := by
        exact hmid (j - 1) hij1 hj1j
      have hj_eq : j = (j - 1) + 1 := by
        omega
      have hjpred_lt_n : (j - 1) + 1 < n := by
        omega
      have hmj_upper : m j ≤ z + 1 := by
        rw [hj_eq]
        have hstep : m ((j - 1) + 1) ≤ m (j - 1) + 1 := by
          exact h1 (j - 1) hjpred_lt_n
        rw [hmj1] at hstep
        exact hstep
      have hcontra :
          ∃ z : ℤ, m i = z - 1 ∧ m j = z + 1 ∧
            ∀ k : ℕ, i < k → k < j → m k = z := by
        refine ⟨z, ?_, ?_, hmid⟩
        · dsimp [z]
          linarith
        · linarith
      exact h2 i j hij hjn hcontra
  intro i j hij hjn
  exact hmain (j - i) i j rfl hij hjn

/-
Lemma 2
-/
theorem sequence_argument2 (n : ℕ) :
    ∀ m : ℕ → ℤ,
      Finset.sum (Finset.range (n + 1)) (fun i => m i) = 0 →
      (∀ i : ℕ, i < n → Finset.sum (Finset.range (i + 1)) (fun j => m j) ≤ 0) →
      (∀ i j : ℕ, i < j → j < n + 1 → m j ≤ m i + 1) →
      ∀ i : ℕ, i < n + 1 → m i = 0 := by
  induction' n with n ih
  · intro m hsum hprefix hbound i hi
    have : i = 0 := by
      omega
    subst this
    simpa using hsum
  · intro m hsum hprefix hbound
    let s : ℤ := Finset.sum (Finset.range (n + 1)) (fun j => m j)
    have hs_eq : s + m (n + 1) = 0 := by
      dsimp [s]
      simpa [Finset.sum_range_succ, add_assoc, add_left_comm, add_comm] using hsum
    have hs_le : s ≤ 0 := by
      dsimp [s]
      exact hprefix n (by omega)
    have hlast_nonneg : 0 ≤ m (n + 1) := by
      linarith
    have hfirst_nonpos : m 0 ≤ 0 := by
      have h0 : Finset.sum (Finset.range (0 + 1)) (fun j => m j) ≤ 0 := by
        exact hprefix 0 (by omega)
      simpa using h0
    have hlast_le_one : m (n + 1) ≤ 1 := by
      have hb := hbound 0 (n + 1) (by omega) (by omega)
      linarith
    have hlast_zero : m (n + 1) = 0 := by
      by_contra hne
      have hlast_one : m (n + 1) = 1 := by
        omega
      have hnonneg : ∀ i : ℕ, i < n + 1 → 0 ≤ m i := by
        intro i hi
        have hb := hbound i (n + 1) hi (by omega)
        linarith [hb, hlast_one]
      have hs_nonneg : 0 ≤ s := by
        dsimp [s]
        apply Finset.sum_nonneg
        intro j hj
        exact hnonneg j (Finset.mem_range.mp hj)
      linarith [hs_le, hs_nonneg, hs_eq, hlast_one]
    have hs_zero : s = 0 := by
      linarith [hs_eq, hlast_zero]
    have ih' :
        ∀ i : ℕ, i < n + 1 → m i = 0 := by
      apply ih m hs_zero
      · intro i hi
        exact hprefix i (by omega)
      · intro i j hij hj
        exact hbound i j hij (by omega)
    intro i hi
    by_cases hlast : i = n + 1
    · subst hlast
      exact hlast_zero
    · exact ih' i (by omega)
