/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.LatinSquare.PremiumMoment
import FTQCLean.Stabilizer.CheckCost.LatinSquare.Trim

/-!
# The universal gate premium within a factor 16/15

Dropping one Latin row improves the leading upper constant to
eight. The second moment lower constant is fifteen halves,
giving a ratio of at most `16/15` in the large-payload limit.
Both bounds below have explicit finite corrections.
-/

namespace StabCode.Batched

/-- Three batches of at most `w` slots each, with simultaneous
redundancy and excess budgets. -/
def Fits (k w R e : ℕ) : Prop := ∃ n ≤ k + R, Batched n k 3 w (n + 2 * k + e)

variable {k l w v R P e u b n : ℕ}

theorem Fits.work (h : Fits k w R e) : Work.Fits k R e := by
  obtain ⟨n, hn, S, M, hm, hd, hk, hg, _⟩ := h
  exact ⟨n, hn, S, M, hm, hd, hk, hg⟩

theorem Fits.at_length (h : Fits k w R e) (hw : 0 < w) (hn : k + R ≤ n) :
    Batched n k 3 w (n + 2 * k + e) := by
  obtain ⟨s, hs, hb⟩ := h
  have he := hb.extend (by decide) hw (n - s)
  rw [Nat.add_sub_of_le (hs.trans hn)] at he
  exact he.mono le_rfl le_rfl (by omega)

theorem Fits.mono (h : Fits k w R e) (hv : w ≤ v) (hr : R ≤ P) (he : e ≤ u) : Fits k v P u := by
  obtain ⟨s, hs, hw⟩ := h
  exact ⟨s, by omega, hw.mono le_rfl hv (by omega)⟩

theorem Fits.add (h : Fits k w R e) (h' : Fits l w P u) : Fits (k + l) w (R + P) (e + u) := by
  obtain ⟨s, hs, hw⟩ := h
  obtain ⟨t, ht, hv⟩ := h'
  exact ⟨s + t, by omega, (hw.add hv).mono le_rfl le_rfl (by omega)⟩

/-- Budget for a single trimmed block, ready to combine with
other blocks via `Fits.add`. -/
theorem Fits.trim (hb : 2 ≤ b) (hk : k + 3 * b ≤ b ^ 2 + 2)
    (hr : b ^ 2 + 1 ≤ k + R) (he : 2 * b ^ 2 + 2 * b ≤ 2 * k + e + 2) (hw : b + 1 ≤ w) :
    Fits k w R e := by
  refine ⟨_, hr, (Symp.Checks.Latin.trim_batched hb hk).mono le_rfl hw ?_⟩
  have ht : (3 * b - 1) * (b + 1) + (b + 1) = 3 * b * (b + 1) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ 3 * b)]
  linarith

theorem Fits.trim_one (k : ℕ) : Fits k (k.sqrt + 4) (5 * k.sqrt + 9) (12 * k.sqrt + 20) := by
  have hh := Nat.sqrt_le k
  have hi := Nat.lt_succ_sqrt k
  rw [Nat.succ_eq_add_one] at hi
  by_cases h : k ≤ k.sqrt ^ 2 + k.sqrt
  · apply trim (b := k.sqrt + 2) (by omega) <;> linarith
  apply trim (b := k.sqrt + 3) (by omega) <;> linarith

/-- Split at the largest feasible product of consecutive integers. -/
theorem Fits.reduce (hk : 1 ≤ k) :
    ∃ l ≤ 2 * k.sqrt, l ≤ k ∧ Fits (k - l) (k.sqrt + 4) (3 * k.sqrt + 5) (8 * k.sqrt + 10) := by
  have ht : 1 ≤ k.sqrt := Nat.le_sqrt.mpr hk
  have hh := Nat.sqrt_le' k
  have hi : k < k.sqrt ^ 2 + 2 * k.sqrt + 1 := by
    have := Nat.lt_succ_sqrt k
    rw [Nat.succ_eq_add_one] at this
    linarith
  have hm : k.sqrt ≤ k.sqrt ^ 2 := Nat.le_self_pow (by decide) _
  by_cases h : k.sqrt ^ 2 + k.sqrt ≤ k
  · refine ⟨k - (k.sqrt ^ 2 + k.sqrt), by omega, by omega, ?_⟩
    rw [Nat.sub_sub_self h]
    apply trim (b := k.sqrt + 2) (by omega) <;> linarith
  refine ⟨k - (k.sqrt ^ 2 - k.sqrt), by omega, by omega, ?_⟩
  rw [Nat.sub_sub_self (by omega : k.sqrt ^ 2 - k.sqrt ≤ k)]
  have := Nat.sub_add_cancel hm
  apply trim (b := k.sqrt + 1) (by omega) <;> linarith

/-- Leading redundancy `3√k` and leading excess `8√k`, with
only an explicit fourth-root surcharge. -/
theorem Fits.trim_two (k : ℕ) :
    Fits k (k.sqrt + 4) (3 * k.sqrt + 5 * (2 * k.sqrt).sqrt + 14)
      (8 * k.sqrt + 12 * (2 * k.sqrt).sqrt + 30) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (trim_one 0).mono le_rfl (by decide) (by decide)
  obtain ⟨l, hl, hl', he⟩ := reduce hk
  have h₀ := Nat.sqrt_le_sqrt hl'
  have hh := he.add ((trim_one l).mono (Nat.add_le_add_right h₀ 4) le_rfl le_rfl)
  rw [Nat.sub_add_cancel hl'] at hh
  have := Nat.sqrt_le_sqrt hl
  exact hh.mono le_rfl (by omega) (by omega)

end StabCode.Batched

namespace StabCode.Work

variable {k R e b : ℕ}

/-- Budget for a single trimmed block, ready to combine with
other blocks via `Fits.add`. -/
theorem Fits.trim (hb : 2 ≤ b) (hk : k + 3 * b ≤ b ^ 2 + 2)
    (hr : b ^ 2 + 1 ≤ k + R) (he : 2 * b ^ 2 + 2 * b ≤ 2 * k + e + 2) : Fits k R e := by
  exact (Batched.Fits.trim hb hk hr he le_rfl).work

/-- Leading redundancy `3√k` and leading excess `8√k`, with
only an explicit fourth-root surcharge. -/
theorem Fits.trim_two (k : ℕ) :
    Fits k (3 * k.sqrt + 5 * (2 * k.sqrt).sqrt + 14)
      (8 * k.sqrt + 12 * (2 * k.sqrt).sqrt + 30) := by
  exact (Batched.Fits.trim_two k).work

/-- **Finite two-sided estimate** for the optimum over all
lengths, with a constructive upper bound at small redundancy. -/
theorem premium_bounds (k : ℕ) :
    225 * k ≤ 4 * premium k ^ 2 + 600 * premium k ∧
    premium k ≤ 8 * k.sqrt + 12 * (2 * k.sqrt).sqrt + 30 :=
  ⟨premium_moment_lower k, (Fits.trim_two k).premium_le⟩

/-- A direct comparison with the unknown optimum. -/
theorem Fits.competitive (k : ℕ) : ∃ e, Fits k (3 * k.sqrt + 5 * (2 * k.sqrt).sqrt + 14) e ∧
    15 * e ≤ 16 * premium k + 180 * (2 * k.sqrt).sqrt + 1650 := by
  refine ⟨_, trim_two k, ?_⟩
  have he : 15 * k.sqrt ≤ 2 * premium k + 150 := by
    by_contra! h
    have h₁ := Nat.pow_lt_pow_left h (show 2 ≠ 0 by decide)
    linarith [premium_moment_lower k, Nat.sqrt_le' k]
  omega

end StabCode.Work
