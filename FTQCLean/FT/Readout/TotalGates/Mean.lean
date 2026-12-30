/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Returns

/-!
# Mean positive resource saving at a fourth-root budget

The sum of all positive-integer tail probabilities telescopes
to three terms. Above the last threshold the resulting mean is
`3c²/14 - 10/3`. This is the mean over all payloads, counting
a failure to save even one unit as zero.
-/

open Finset Real Filter Asymptotics Topology

namespace PauliReadout.Critical

/-- Average over the first `N` payloads, including zero. -/
noncomputable def average (f : ℕ → ℕ) (N : ℕ) := (∑ k ∈ range N, (f k : ℝ)) / N

/-- The limiting mean expressed using the three breakpoints. -/
noncomputable def meanSaving (c : ℝ) :=
  (max 0 (9 * c ^ 2 - 98) + max 0 (9 * c ^ 2 - 140) + max 0 (9 * c ^ 2 - 182)) / 126

variable {c : ℝ} {f : ℕ → ℕ} {L : ℕ}

theorem meanSaving_eq (hc : 182 ≤ 9 * c ^ 2) :
    meanSaving c = 3 / 14 * c ^ 2 - 10 / 3 := by
  rw [meanSaving, max_eq_right (by linarith), max_eq_right (by linarith),
    max_eq_right (by linarith)]
  ring

/-- Even the weaker test has finite support in the saving.
Choose a target strictly beyond the limiting cutoff. A sufficiently
large payload cannot reach it, and small payloads have a bounded cap. -/
theorem bounded (hc : 0 ≤ c) :
    ∃ L : ℕ, 9 * c ^ 2 ≤ 56 + 42 * (L : ℝ) ∧
      ∀ ρ k, Possible c ρ k → ρ ≤ L := by
  obtain ⟨r, hr⟩ := exists_nat_gt ((3 * c + 1) ^ 2)
  obtain ⟨m, hm⟩ := exists_nat_gt (loss c r ^ 2)
  let L := max r (3 * max m (65536 + 5500 * r) + 1)
  have hl : r ≤ L := le_max_left _ _
  refine ⟨L, ?_, ?_⟩
  · have hh : (r : ℝ) ≤ L := by exact_mod_cast hl
    nlinarith only [hc, hh, hr, Nat.cast_nonneg (α := ℝ) L]
  intro ρ k h
  by_contra! hu
  have := h.1
  have ht : m < k.sqrt ∧ 65536 + 5500 * r ≤ k.sqrt := by unfold L at hu; omega
  have hs : loss c r < √(k.sqrt : ℝ) :=
    lt_sqrt_of_sq_lt (hm.trans (Nat.cast_lt.mpr ht.1))
  have hy : √(StabCode.Work.peakDemand k r : ℝ) < (3 * c + 1) * √(k.sqrt : ℝ) := by
    have hh := (h.mono (hl.trans hu.le)).lower hc ht.2
    unfold loss at hs
    linarith only [hh, hs]
  have he := pow_lt_pow_left₀ hy (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    StabCode.Work.peakDemand] at he
  push_cast at he
  linarith only [he, mul_le_mul_of_nonneg_right hr.le (Nat.cast_nonneg k.sqrt),
    Nat.cast_nonneg (α := ℝ) (k - k.sqrt ^ 2), Nat.cast_nonneg (α := ℝ) k.sqrt,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_nonneg k.sqrt)]

private noncomputable def residual (c : ℝ) (n : ℕ) :=
  (max 0 (balance c (n + 1)) + max 0 (balance c (n + 2)) + max 0 (balance c (n + 3))) / 126

private theorem sum_step (c : ℝ) (n : ℕ) :
    share c (n + 1) + residual c (n + 1) = residual c n := by
  have hh : balance c (n + 1 + 3) = balance c (n + 1) - 126 := by
    unfold balance
    push_cast
    ring
  unfold residual share
  rw [hh]
  generalize balance c (n + 1) = y
  rcases le_total y 0 with hl | hl
  · rw [max_eq_left (by linarith : y / 126 ≤ 0), min_eq_right zero_le_one,
      max_eq_left (by linarith : y - 126 ≤ 0), max_eq_left hl]
    ring
  rw [max_eq_right (by linarith : 0 ≤ y / 126), max_eq_right hl]
  rcases le_total y 126 with hu | hu
  · rw [min_eq_right (by linarith), max_eq_left (by linarith : y - 126 ≤ 0)]
    ring
  rw [min_eq_left (by linarith), max_eq_right (by linarith : 0 ≤ y - 126)]
  ring

theorem sum_share (hl : 9 * c ^ 2 ≤ 56 + 42 * (L : ℝ)) :
    ∑ r ∈ range L, share c (r + 1) = meanSaving c := by
  have hs (n : ℕ) : (∑ r ∈ range n, share c (r + 1)) + residual c n = meanSaving c := by
    induction n with
    | zero => norm_num [residual, range_zero, meanSaving, balance]
    | succ n ih => rw [sum_range_succ, add_assoc, sum_step, ih]
  have hl' : residual c L = 0 := by
    unfold residual balance
    push_cast
    rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    norm_num
  simpa only [hl', add_zero] using hs L

private theorem average_eq (hf : ∀ k, f k ≤ L) (N : ℕ) :
    average f N = ∑ r ∈ range L, fraction (fun k => r + 1 ≤ f k) N := by
  have he (r : ℕ) : fraction (fun k => r + 1 ≤ f k) N =
      (∑ k ∈ range N, if r + 1 ≤ f k then (1 : ℝ) else 0) / N := by
    rw [fraction, Nat.count_eq_card_filter_range, sum_boole]
    congr 3
    ext
    simp
  simp_rw [he]
  rw [← Finset.sum_div, sum_comm, average]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have hh : ((range L).filter fun r => r + 1 ≤ f k) = range (f k) := by
    ext r
    have := hf k
    simp only [mem_filter, mem_range]
    omega
  rw [sum_boole, hh, card_range]

namespace Savings

variable (h : Savings c f)
include h

theorem average_rate (hc : 0 ≤ c) :
    (fun N => average f N - meanSaving c) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (-7 / 32 : ℝ)) := by
  obtain ⟨L, hl, hu⟩ := bounded hc
  have hf (k : ℕ) : f k ≤ L := by
    rcases Nat.eq_zero_or_pos (f k) with he | he
    · omega
    exact hu _ _ (h.possible he le_rfl)
  have hh : (∑ r ∈ range L, fun N => fraction (fun k => r + 1 ≤ f k) N - share c (r + 1))
      =O[atTop] (fun N : ℕ => (N : ℝ) ^ (-7 / 32 : ℝ)) :=
    IsBigO.sum fun r _ => h.rate hc (Nat.le_add_left 1 r)
  apply hh.congr' _ EventuallyEq.rfl
  refine Eventually.of_forall fun N => ?_
  rw [Finset.sum_apply, sum_sub_distrib, sum_share hl, ← average_eq hf]

theorem average_limit (hc : 0 ≤ c) : Tendsto (average f) atTop (𝓝 (meanSaving c)) :=
  Prefix.density_of_rate (h.average_rate hc)

end Savings

end PauliReadout.Critical
