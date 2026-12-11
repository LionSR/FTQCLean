/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fin.Basic
import Mathlib.Order.Monotone.Basic

/-!
# The Erdős–Szekeres theorem

**Theorem** (`ErdosSzekeres.exists_mono`). An injective sequence `f : Fin n → α` into a linear
order with `r s < n` has a strictly increasing subsequence of length `r + 1` or a strictly
decreasing subsequence of length `s + 1`.

**Proof** (Seidenberg). Label each position `i` by the pair `(a i, b i)`, the lengths of the
longest increasing and longest decreasing subsequences ending at `i`. For `i < j` the labels
differ: if `f i < f j` then every increasing subsequence ending at `i` extends by `j`, so
`a i < a j`, and similarly `b i < b j` if `f j < f i`. If all labels lay in `[1, r] × [1, s]`
there would be at most `r s < n` of them.

## References

* P. Erdős and G. Szekeres, *A combinatorial problem in geometry*, Compositio Math. 2 (1935).
* A. Seidenberg, *A simple proof of a theorem of Erdős and Szekeres*, J. London Math. Soc. 34
  (1959).
-/

open Finset

namespace ErdosSzekeres

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- The subsequences (finite sets of positions) ending at `i` on which `f` is strictly increasing
(`inc = true`) or strictly decreasing (`inc = false`). -/
def ending (f : Fin n → α) (inc : Bool) (i : Fin n) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin n)).powerset.filter fun t => i ∈ t ∧ (∀ j ∈ t, j ≤ i) ∧
    ∀ j ∈ t, ∀ k ∈ t, j < k → (if inc then f j < f k else f k < f j)

theorem singleton_mem (f : Fin n → α) (inc : Bool) (i : Fin n) : {i} ∈ ending f inc i := by
  simp [ending]

/-- The length of the longest monotone subsequence ending at `i`. -/
def len (f : Fin n → α) (inc : Bool) (i : Fin n) : ℕ :=
  (ending f inc i).sup card

theorem exists_eq_len (f : Fin n → α) (inc : Bool) (i : Fin n) :
    ∃ t ∈ ending f inc i, #t = len f inc i := by
  obtain ⟨t, ht, h⟩ := exists_mem_eq_sup _ ⟨_, singleton_mem f inc i⟩ card
  exact ⟨t, ht, h.symm⟩

theorem one_le_len (f : Fin n → α) (inc : Bool) (i : Fin n) : 1 ≤ len f inc i :=
  le_sup (f := card) (singleton_mem f inc i) |>.trans' (by simp)

/-- Extending a monotone subsequence ending at `i` by a later position `j`. -/
theorem len_lt (f : Fin n → α) (inc : Bool) {i j : Fin n} (hij : i < j)
    (hf : if inc then f i < f j else f j < f i) : len f inc i < len f inc j := by
  obtain ⟨t, ht, hcard⟩ := exists_eq_len f inc i
  simp only [ending, mem_filter, mem_powerset, subset_univ, true_and] at ht
  obtain ⟨hit, hle, hmono⟩ := ht
  have hjt : j ∉ t := fun h => absurd (hle j h) (not_le.2 hij)
  have hmem : insert j t ∈ ending f inc j := by
    simp only [ending, mem_filter, mem_powerset, subset_univ, true_and, mem_insert,
      forall_eq_or_imp, le_refl]
    refine ⟨Or.inl trivial, fun k hk => ((hle k hk).trans hij.le), ?_, fun k hk => ?_⟩
    · refine ⟨fun h => absurd h (lt_irrefl _), fun k hk hjk => ?_⟩
      exact absurd ((hle k hk).trans_lt hij) (not_lt.2 hjk.le)
    · refine ⟨fun hkj => ?_, fun l hl hkl => hmono k hk l hl hkl⟩
      have hki : k ≤ i := hle k hk
      rcases hki.lt_or_eq with hki | rfl
      · have h1 := hmono k hk i hit hki
        cases inc
        · simp only [Bool.false_eq_true, ↓reduceIte] at h1 hf ⊢; exact hf.trans h1
        · simp only [↓reduceIte] at h1 hf ⊢; exact h1.trans hf
      · exact hf
  calc len f inc i = #t := hcard.symm
    _ < #(insert j t) := by rw [card_insert_of_notMem hjt]; omega
    _ ≤ len f inc j := le_sup (f := card) hmem

theorem label_injective {f : Fin n → α} (hf : Function.Injective f) :
    Function.Injective fun i => (len f true i, len f false i) := by
  intro i j hij
  simp only [Prod.mk.injEq] at hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · rcases lt_or_gt_of_ne (hf.ne hne) with h' | h'
    · exact absurd hij.1 (len_lt f true h (by simpa using h')).ne
    · exact absurd hij.2 (len_lt f false h (by simpa using h')).ne
  · rcases lt_or_gt_of_ne (hf.ne hne) with h' | h'
    · exact absurd hij.2 (len_lt f false h (by simpa using h')).ne'
    · exact absurd hij.1 (len_lt f true h (by simpa using h')).ne'

/-- **The Erdős–Szekeres theorem.** An injective sequence of length `n > r s` has a strictly
increasing subsequence of length `r + 1` or a strictly decreasing one of length `s + 1`. -/
theorem exists_mono {f : Fin n → α} (hf : Function.Injective f) {r s : ℕ} (hn : r * s < n) :
    (∃ t : Finset (Fin n), #t = r + 1 ∧ ∀ j ∈ t, ∀ k ∈ t, j < k → f j < f k) ∨
      ∃ t : Finset (Fin n), #t = s + 1 ∧ ∀ j ∈ t, ∀ k ∈ t, j < k → f k < f j := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  -- every label lies in `[1, r] × [1, s]`
  have hlab : ∀ i, len f true i ∈ Icc 1 r ∧ len f false i ∈ Icc 1 s := by
    intro i
    refine ⟨mem_Icc.2 ⟨one_le_len f true i, ?_⟩, mem_Icc.2 ⟨one_le_len f false i, ?_⟩⟩
    all_goals by_contra! hlt
    · obtain ⟨t, ht, hcard⟩ := exists_eq_len f true i
      simp only [ending, mem_filter] at ht
      obtain ⟨u, hu, hucard⟩ := exists_subset_card_eq (s := t) (n := r + 1) (by omega)
      exact h1 ⟨u, hucard, fun j hj k hk hjk => by simpa using ht.2.2.2 j (hu hj) k (hu hk) hjk⟩
    · obtain ⟨t, ht, hcard⟩ := exists_eq_len f false i
      simp only [ending, mem_filter] at ht
      obtain ⟨u, hu, hucard⟩ := exists_subset_card_eq (s := t) (n := s + 1) (by omega)
      exact h2 ⟨u, hucard, fun j hj k hk hjk => by simpa using ht.2.2.2 j (hu hj) k (hu hk) hjk⟩
  have hcard := card_le_card_of_injOn (s := (univ : Finset (Fin n))) (t := Icc 1 r ×ˢ Icc 1 s)
    (fun i => (len f true i, len f false i))
    (fun i _ => mem_product.2 (hlab i)) (label_injective hf).injOn
  simp only [card_univ, Fintype.card_fin, card_product, Nat.card_Icc, Nat.add_sub_cancel] at hcard
  omega

end ErdosSzekeres
