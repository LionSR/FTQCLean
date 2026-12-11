/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Reservoir sampling (Algorithm R)

To sample `k` items uniformly from a stream of unknown length, keep the first `k` items; when
item `n` (0-indexed, `n ≥ k`) arrives, with probability `k / (n + 1)` it replaces a uniformly
random reservoir element, otherwise it is discarded.

The reservoir is a `k`-subset of `range n`; `ReservoirSampling.kernel n R S` is the probability
of moving from reservoir `R` to `S` when item `n` arrives, and `ReservoirSampling.law m` is the
distribution of the reservoir after `k + m` items.

* `ReservoirSampling.card_sigma_eq`: the combinatorial core — for a `k`-set `S ∋ n` there are
  exactly `n + 1 - k` pairs `(R, r)` with `r ∈ R` whose replacement of `r` by `n` gives `S`;
* `ReservoirSampling.law_eq`: **uniformity** — every `k`-subset of the first `k + m` items is
  the reservoir with probability `1 / C(k + m, k)`;
* `ReservoirSampling.sum_law`: in particular the law is a probability distribution.

## References

* J. S. Vitter, *Random sampling with a reservoir*, ACM TOMS 11 (1985).
-/

open Finset

namespace ReservoirSampling

variable (k : ℕ)

/-- Transition probability from reservoir `R` to `S` when item `n` arrives: stay with
probability `1 - k/(n+1)`, or replace each `r ∈ R` by `n` with probability `1/(n+1)`. -/
noncomputable def kernel (n : ℕ) (R S : Finset ℕ) : ℝ :=
  (if S = R then 1 - k / (n + 1 : ℝ) else 0) +
    1 / (n + 1 : ℝ) * (R.filter fun r => S = insert n (R.erase r)).card

/-- The law of the reservoir after `k + m` items. -/
noncomputable def law : ℕ → Finset ℕ → ℝ
  | 0, S => if S = range k then 1 else 0
  | m + 1, S => ∑ R ∈ (range (k + m)).powersetCard k, law m R * kernel k (k + m) R S

/-- **Counting replacements**: for a `k`-set `S ⊆ range (n + 1)` containing `n` (with `k ≥ 1`),
the pairs `(R, r)` with `R` a `k`-subset of `range n`, `r ∈ R` and `S = (R \ {r}) ∪ {n}` are in
bijection with the `n + 1 - k` elements of `range n` outside `S`. -/
theorem card_sigma_eq {n : ℕ} {S : Finset ℕ} (hS : S ∈ (range (n + 1)).powersetCard k)
    (hn : n ∈ S) :
    (((range n).powersetCard k).sigma fun R => R.filter fun r => S = insert n (R.erase r)).card =
      n + 1 - k := by
  obtain ⟨hSsub, hScard⟩ := mem_powersetCard.mp hS
  set T := S.erase n with hT
  have hTsub : T ⊆ range n := fun x hx => by
    have hx' := mem_erase.mp hx
    have := mem_range.mp (hSsub hx'.2)
    exact mem_range.mpr (by omega)
  have hTcard : T.card = k - 1 := by rw [hT, card_erase_of_mem hn, hScard]
  have hk : 1 ≤ k := by rw [← hScard]; exact card_pos.mpr ⟨n, hn⟩
  have hnT : n ∉ T := fun h => by simpa using mem_range.mp (hTsub h)
  rw [show n + 1 - k = (range n \ T).card by
    rw [card_sdiff_of_subset hTsub, card_range, hTcard]; omega]
  refine card_nbij' (fun x => x.2) (fun y => ⟨insert y T, y⟩) ?_ ?_ ?_ ?_
  · rintro ⟨R, r⟩ hx
    simp only [mem_coe, mem_sigma, mem_powersetCard, mem_filter] at hx
    obtain ⟨⟨hRsub, _⟩, hr, hSR⟩ := hx
    have hnR : n ∉ R.erase r := fun h => by simpa using mem_range.mp (hRsub (mem_of_mem_erase h))
    have : T = R.erase r := by rw [hT, hSR, erase_insert hnR]
    simp only [mem_coe, mem_sdiff, this, mem_erase, ne_eq, not_true_eq_false, false_and,
      not_false_eq_true, and_true]
    exact hRsub hr
  · intro y hy
    simp only [mem_coe, mem_sdiff] at hy
    simp only [mem_coe, mem_sigma, mem_powersetCard, mem_filter, mem_insert, true_or, true_and]
    refine ⟨⟨insert_subset (hy.1) hTsub, ?_⟩, ?_⟩
    · rw [card_insert_of_notMem hy.2, hTcard]; omega
    · rw [erase_insert hy.2, hT, insert_erase hn]
  · rintro ⟨R, r⟩ hx
    simp only [mem_coe, mem_sigma, mem_powersetCard, mem_filter] at hx
    obtain ⟨⟨hRsub, _⟩, hr, hSR⟩ := hx
    have hnR : n ∉ R.erase r := fun h => by simpa using mem_range.mp (hRsub (mem_of_mem_erase h))
    have : T = R.erase r := by rw [hT, hSR, erase_insert hnR]
    simp only [this, insert_erase hr]
  · intro y _; rfl

theorem sum_card_filter_eq {n : ℕ} {S : Finset ℕ} (hS : S ∈ (range (n + 1)).powersetCard k)
    (hn : n ∈ S) :
    ∑ R ∈ (range n).powersetCard k, ((R.filter fun r => S = insert n (R.erase r)).card : ℝ) =
      (n + 1 - k : ℕ) := by
  rw [← card_sigma_eq k hS hn, card_sigma, Nat.cast_sum]

/-- **Uniformity of reservoir sampling.** -/
theorem law_eq (m : ℕ) {S : Finset ℕ} (hS : S ∈ (range (k + m)).powersetCard k) :
    law k m S = 1 / ((k + m).choose k : ℝ) := by
  induction m generalizing S with
  | zero =>
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hS
    have : S = range k := eq_of_subset_of_card_le hsub (by simp [hcard])
    simp [law, this]
  | succ m ih =>
    obtain ⟨n, hn⟩ : ∃ n, n = k + m := ⟨_, rfl⟩
    rw [← hn] at ih
    have hS' : S ∈ (range (n + 1)).powersetCard k := by rw [hn]; rwa [← add_assoc] at hS
    have hc : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hid : (n.choose k : ℝ) * (n + 1) = ((n + 1).choose k : ℝ) * ((n + 1 - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_mul_succ_eq n k
    have hk : (((n + 1 - k : ℕ)) : ℝ) = n + 1 - k := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    simp only [law]
    rw [← hn, show k + (m + 1) = n + 1 by omega]
    rw [sum_congr rfl fun R hR => by rw [ih hR]]
    simp only [kernel, mul_add, sum_add_distrib]
    rw [← mul_sum, ← mul_sum, ← mul_sum]
    by_cases hnS : n ∈ S
    · have h1 : ∑ R ∈ (range n).powersetCard k, (if S = R then 1 - k / (n + 1 : ℝ) else 0) = 0 :=
        sum_eq_zero fun R hR => by
          have : S ≠ R := fun h => by
            subst h; simpa using mem_range.mp ((mem_powersetCard.mp hR).1 hnS)
          simp [this]
      rw [h1, sum_card_filter_eq k hS' hnS, hk]
      have hpos : (0 : ℝ) < ((n + 1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
      rw [hk] at hid
      field_simp
      linarith
    · have hSn : S ∈ (range n).powersetCard k := by
        obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hS'
        refine mem_powersetCard.mpr ⟨fun x hx => ?_, hcard⟩
        have := mem_range.mp (hsub hx)
        have : x ≠ n := fun h => hnS (h ▸ hx)
        exact mem_range.mpr (by omega)
      have h1 : ∑ R ∈ (range n).powersetCard k, (if S = R then 1 - k / (n + 1 : ℝ) else 0) =
          1 - k / (n + 1 : ℝ) := by
        rw [sum_ite_eq]; simp [hSn]
      have h2 : ∀ R ∈ (range n).powersetCard k,
          ((R.filter fun r => S = insert n (R.erase r)).card : ℝ) = 0 := fun R _ => by
        simp only [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
        intro r _ h; exact hnS (h ▸ mem_insert_self n _)
      rw [h1, sum_eq_zero h2]
      simp only [mul_zero, add_zero]
      have hpos : (0 : ℝ) < ((n + 1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
      rw [hk] at hid
      field_simp
      linarith

/-- The reservoir law is a probability distribution on `k`-subsets. -/
theorem sum_law (m : ℕ) : ∑ S ∈ (range (k + m)).powersetCard k, law k m S = 1 := by
  rw [sum_congr rfl fun S hS => law_eq k m hS, sum_const, card_powersetCard, card_range,
    nsmul_eq_mul]
  have : (0 : ℝ) < ((k + m).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  field_simp

end ReservoirSampling
