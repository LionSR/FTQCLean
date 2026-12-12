/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.MasseyLFSR
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Monotone.Basic

/-!
# The Berlekamp–Massey theorem

For a sequence `s` over a field with linear complexities `L_N = linComplexity s N`:

* `gen_update` (the Berlekamp–Massey update): if `C(x)` (length `L`) generates `s₀, …, s_{N-1}`
  with discrepancy `d ≠ 0` at `N`, and `B(x)` (length `L_b`) generates `s₀, …, s_{m-1}` with
  discrepancy `e ≠ 0` at `m < N`, then `C(x) - (d/e) x^{N-m} B(x)` has length
  `max(L, N - m + L_b)` and generates `s₀, …, s_N`.
* `berlekamp_massey` : if no LFSR of length `L_N` generates `s₀, …, s_N`, then
  `L_{N+1} = max(L_N, N + 1 - L_N)`; otherwise `L_{N+1} = L_N` (`linComplexity_succ_of_gen`).

The lower bound is Massey's lemma (`LFSR.linComplexity_jump`); the upper bound applies the
update with `B` a shortest LFSR at the last length change `m < N`, for which, by strong
induction, `L_N = m + 1 - L_m`.
-/

open Finset

namespace LFSR

variable {K : Type*} [Field K]

/-- The discrepancy `∑_{i ≤ L} Cᵢ s_{n-i}` of a connection polynomial `C` (with `C₀ = 1`). -/
def disc (s : ℕ → K) (L : ℕ) (C : ℕ → K) (n : ℕ) : K := ∑ i ∈ range (L + 1), C i * s (n - i)

lemma sum_Icc_one (L : ℕ) (g : ℕ → K) : ∑ i ∈ Icc 1 L, g i = ∑ i ∈ range L, g (i + 1) := by
  have h : Icc 1 L = Ioc 0 L := by ext i; simp; omega
  rw [h]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le L), ih (by ext i; simp; omega), sum_range_succ]

lemma disc_eq (s : ℕ → K) (L : ℕ) {C : ℕ → K} (hC : C 0 = 1) (n : ℕ) :
    disc s L C n = s n + ∑ i ∈ Icc 1 L, C i * s (n - i) := by
  rw [disc, sum_range_succ', sum_Icc_one, hC, one_mul, Nat.sub_zero, add_comm]

lemma gen_iff (s : ℕ → K) (L : ℕ) {C : ℕ → K} (hC : C 0 = 1) (N : ℕ) :
    Gen s L C N ↔ ∀ n, L ≤ n → n < N → disc s L C n = 0 := by
  simp only [Gen, disc_eq s L hC]

lemma gen_update_zero {s : ℕ → K} {L N : ℕ} {c : ℕ → K} (h : Gen s L c N) :
    Gen s L (Function.update c 0 1) N := by
  intro n hL hn
  rw [← h n hL hn]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (by rw [mem_Icc] at hi; omega)]

lemma sum_trunc (s : ℕ → K) {L L' : ℕ} (hLL : L ≤ L') (C : ℕ → K) (n : ℕ) :
    ∑ i ∈ range (L' + 1), (if i ≤ L then C i else 0) * s (n - i) = disc s L C n := by
  rw [disc, ← sum_subset (range_subset_range.mpr (by omega : L + 1 ≤ L' + 1))]
  · refine sum_congr rfl fun i hi => ?_
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [mem_range] at hi; omega))]
  · intro i _ hi
    rw [mem_range] at hi
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), zero_mul]

lemma sum_shift (s : ℕ → K) {k Lb L' : ℕ} (h : k + Lb ≤ L') (B : ℕ → K) (n : ℕ) :
    ∑ i ∈ range (L' + 1), (if k ≤ i ∧ i - k ≤ Lb then B (i - k) else 0) * s (n - i) =
      disc s Lb B (n - k) := by
  have hmap : ∑ j ∈ range (Lb + 1), B j * s (n - k - j) =
      ∑ i ∈ (range (Lb + 1)).map (addLeftEmbedding k),
        (if k ≤ i ∧ i - k ≤ Lb then B (i - k) else 0) * s (n - i) := by
    rw [sum_map]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    simp only [addLeftEmbedding_apply, Nat.add_sub_cancel_left, Nat.sub_sub]
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Nat.le_add_right k j, by omega⟩)]
  rw [disc, hmap]
  refine (sum_subset (fun i hi => ?_) (fun i _ hi => ?_)).symm
  · simp only [mem_map, mem_range, addLeftEmbedding_apply] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    rw [mem_range]; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ?_), zero_mul]
    rintro ⟨h1, h2⟩
    apply hi
    simp only [mem_map, mem_range, addLeftEmbedding_apply]
    exact ⟨i - k, by omega, by omega⟩

/-- The updated connection polynomial `C(x) - r x^k B(x)` (truncated to the lengths). -/
def upd (L Lb k : ℕ) (C B : ℕ → K) (r : K) : ℕ → K := fun i =>
  (if i ≤ L then C i else 0) - r * (if k ≤ i ∧ i - k ≤ Lb then B (i - k) else 0)

lemma disc_upd (s : ℕ → K) {L Lb k L' : ℕ} (h1 : L ≤ L') (h2 : k + Lb ≤ L') (C B : ℕ → K)
    (r : K) (n : ℕ) :
    disc s L' (upd L Lb k C B r) n = disc s L C n - r * disc s Lb B (n - k) := by
  rw [← sum_trunc s h1, ← sum_shift s h2, mul_sum, ← sum_sub_distrib, disc]
  refine sum_congr rfl fun i _ => ?_
  simp only [upd]; ring

/-- **The Berlekamp–Massey update.** -/
theorem gen_update {s : ℕ → K} {L Lb N m : ℕ} {C B : ℕ → K} (hC0 : C 0 = 1) (hB0 : B 0 = 1)
    (hC : Gen s L C N) (hB : Gen s Lb B m) (hmN : m < N) (he : disc s Lb B m ≠ 0) :
    upd L Lb (N - m) C B (disc s L C N / disc s Lb B m) 0 = 1 ∧
      Gen s (max L (N - m + Lb)) (upd L Lb (N - m) C B (disc s L C N / disc s Lb B m))
        (N + 1) := by
  have h0 : upd L Lb (N - m) C B (disc s L C N / disc s Lb B m) 0 = 1 := by
    simp only [upd, Nat.zero_le, ite_true, hC0]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    ring
  refine ⟨h0, (gen_iff s _ h0 (N + 1)).mpr fun n hn1 hn2 => ?_⟩
  have hl := le_max_left L (N - m + Lb)
  have hr := le_max_right L (N - m + Lb)
  rw [disc_upd s hl hr]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hn2 with hn | rfl
  · rw [(gen_iff s L hC0 N).mp hC n (by omega) hn,
      (gen_iff s Lb hB0 m).mp hB (n - (N - m)) (by omega) (by omega)]
    ring
  · rw [show n - (n - m) = m by omega, div_mul_cancel₀ _ he, sub_self]

lemma linComplexity_zero (s : ℕ → K) : linComplexity s 0 = 0 :=
  Nat.le_zero.mp (linComplexity_le s 0)

lemma linComplexity_monotone (s : ℕ → K) : Monotone (linComplexity s) :=
  monotone_nat_of_le_succ (linComplexity_mono s)

/-- If a shortest LFSR for `s₀, …, s_{N-1}` also generates `s_N`, the complexity stays. -/
theorem linComplexity_succ_of_gen (s : ℕ → K) (N : ℕ) {c : ℕ → K}
    (h : Gen s (linComplexity s N) c (N + 1)) : linComplexity s (N + 1) = linComplexity s N :=
  le_antisymm (linComplexity_le_of_gen h) (linComplexity_mono s N)

/-- **The Berlekamp–Massey theorem**: if no LFSR of length `L_N` generates `s₀, …, s_N`, then
`L_{N+1} = max(L_N, N + 1 - L_N)`. -/
theorem berlekamp_massey (s : ℕ → K) (N : ℕ)
    (hfail : ∀ c, ¬ Gen s (linComplexity s N) c (N + 1)) :
    linComplexity s (N + 1) = max (linComplexity s N) (N + 1 - linComplexity s N) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  have hgt : linComplexity s N < linComplexity s (N + 1) := by
    rcases (linComplexity_mono s N).lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨c, hc⟩ := exists_gen_linComplexity s (N + 1)
      rw [← h] at hc
      exact hfail c hc
  have hjump := linComplexity_jump s N hgt
  refine le_antisymm ?_ (max_le hgt.le (by omega))
  rcases Nat.eq_zero_or_pos (linComplexity s N) with h0 | hpos
  · rw [h0]; simpa using linComplexity_le s (N + 1)
  · set LN := linComplexity s N with hLN
    set m := Nat.findGreatest (fun j => linComplexity s j < LN) N with hm
    have hP0 : linComplexity s 0 < LN := by rw [linComplexity_zero]; exact hpos
    have hPm : linComplexity s m < LN := 
      Nat.findGreatest_spec (P := fun j => linComplexity s j < LN) (Nat.zero_le N) hP0
    have hmN' : m ≤ N := Nat.findGreatest_le N
    have hmN : m < N := lt_of_le_of_ne hmN' fun h => by rw [h] at hPm; exact lt_irrefl _ hPm
    have hnotP : ¬ linComplexity s (m + 1) < LN :=
      Nat.findGreatest_is_greatest (P := fun j => linComplexity s j < LN) (n := N)
        (k := m + 1) (by rw [← hm]; omega) (by omega)
    have hLm1 : linComplexity s (m + 1) = LN :=
      le_antisymm (linComplexity_monotone s (by omega : m + 1 ≤ N)) (not_lt.mp hnotP)
    have hfail_m : ∀ c, ¬ Gen s (linComplexity s m) c (m + 1) := fun c hc => by
      have := linComplexity_le_of_gen hc; omega
    have ihm := ih m hmN hfail_m
    have hLm : LN = m + 1 - linComplexity s m := by omega
    obtain ⟨c, hc⟩ := exists_gen_linComplexity s N
    obtain ⟨b, hb⟩ := exists_gen_linComplexity s m
    have hC := gen_update_zero hc
    have hB := gen_update_zero hb
    have hC0 : Function.update c 0 1 0 = 1 := by simp
    have hB0 : Function.update b 0 1 0 = 1 := by simp
    have hLNN : LN ≤ N := linComplexity_le s N
    have hLmm : linComplexity s m ≤ m := linComplexity_le s m
    have he : disc s (linComplexity s m) (Function.update b 0 1) m ≠ 0 := fun h0 =>
      hfail_m _ ((gen_iff s _ hB0 (m + 1)).mpr fun n h1 h2 => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | rfl
        · exact (gen_iff s _ hB0 m).mp hB n h1 h2
        · exact h0)
    obtain ⟨-, hgen⟩ := gen_update hC0 hB0 hC hB hmN he
    have := linComplexity_le_of_gen hgen
    rwa [show N - m + linComplexity s m = N + 1 - LN by omega] at this

end LFSR
