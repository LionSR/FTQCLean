/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.CornerParity.Rigidity
import FTQCLean.Stabilizer.CheckCost.LatinSquare.TrimBudget

/-!
# Attaining the exact premium in less space

Retaining the physical redundancy in the rank bound gives a
second quadratic inequality. The gate excess and the redundancy
are now separate variables. This reduces the sufficient length
for the exact affine price law to `k+3√k+O(k^{1/4})`.
-/

open Finset

namespace StabCode.Work

variable {k n r q L B z e G : ℕ}

namespace CoreProfile

variable (h : CoreProfile k e r q L B z)

include h

private theorem narrow_charge (hb : 10 * B ≤ L) :
    784 * k ≤ (9 * L + 2 * B + z) ^ 2 + 2464 * e := by
  have hz := h.narrow
  have hx : 3 * z * (L - z) + 3 * z * z = 3 * z * L := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  linarith only [h.moment, h.cut, hx, Nat.mul_le_mul_left B hb,
    sq_nonneg ((L : ℤ) - 3 * z), Nat.zero_le (z * B), Nat.zero_le (B ^ 2)]

private theorem middle_charge (hl : L ≤ 10 * B) (hu : 5 * B ≤ 4 * L) :
    784 * k ≤ (9 * L + 6 * B) ^ 2 + 2464 * e := by
  have hx : 50 * B ^ 2 + 4 * L ^ 2 ≤ 45 * L * B := by
    have h₁ : (L : ℤ) ≤ 10 * B := by omega
    have h₂ : 5 * (B : ℤ) ≤ 4 * L := by omega
    linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  linarith only [h.moment, hx, Nat.mul_le_mul_left L hu, Nat.mul_le_mul_left L hl,
    Nat.zero_le (L ^ 2), Nat.zero_le e]

/-- A second constraint, in which one unit of physical
redundancy costs a full unit of premium. -/
theorem compression :
    784 * k ≤ (6 * (e + 3 - r)) ^ 2 + 2464 * e := by
  have hh := h.space
  have hq := h.load
  rcases le_total (10 * B) L with hb | hb
  · apply (h.narrow_charge hb).trans
    exact Nat.add_le_add_right (Nat.pow_le_pow_left (by have := h.balance; omega) _) _
  rcases le_total (5 * B) (4 * L) with hu | hu
  · apply (h.middle_charge hb hu).trans
    exact Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) _) _
  by_cases hc : 2 * q ≤ e + 3 - r
  · have ha := Nat.pow_le_pow_left hc 2
    linarith only [h.capacity, ha, Nat.zero_le e,
      Nat.zero_le ((e + 3 - r) ^ 2)]
  have ha : 4 * (L + B) ≤ 3 * (e + 3 - r) := by omega
  linarith only [h.capped, Nat.pow_le_pow_left ha 2, Nat.mul_le_mul_right (L + B) hu,
    Nat.zero_le e, Nat.zero_le ((e + 3 - r) ^ 2)]

end CoreProfile

/-- Space allowance for exact work optimization. The argument
`e` can be any upper bound for the optimal premium. -/
def allowance (k e : ℕ) := min (2 * e) (e + 3 - ((784 * k - 2464 * e).sqrt + 5) / 6)

theorem allowance_mono (k : ℕ) : Monotone (allowance k) := by
  intro a b hab
  have := Nat.sqrt_le_sqrt (show 784 * k - 2464 * b ≤ 784 * k - 2464 * a by omega)
  unfold allowance
  omega

theorem CoreProfile.redundancy (h : CoreProfile k e r q L B z) :
    r ≤ e + 3 - ((784 * k - 2464 * e).sqrt + 5) / 6 := by
  have hh : 784 * k - 2464 * e ≤ (6 * (e + 3 - r)) ^ 2 :=
    Nat.sub_le_iff_le_add.mpr h.compression
  have hs := Nat.sqrt_le_sqrt hh
  rw [sq, Nat.sqrt_eq] at hs
  have := h.space
  omega

/-- The exact premium can be attained after deleting the
singly touched sites of any optimizer. -/
theorem optimum_fits (k : ℕ) : Fits k (allowance k (premium k)) (premium k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨_, Nat.add_le_add_left (Nat.zero_le (allowance 0 (premium 0))) 0,
      by simpa [(premium_zero_iff 0).mpr rfl] using optimum 0⟩
  obtain ⟨S, M, hb, hd, hl, hg⟩ := optimum k
  have hm := hb.isGeneratedBy
  have hf := (stability hm hd hl hg).2
  obtain ⟨_, _, _, _, h⟩ := core_profile hm hd hl hg
    (fun i t ht => (hf i).mp ⟨t, ht⟩) (by omega)
  have hr := h.redundancy
  obtain ⟨W, hw, he⟩ := hm.drop_singles hd le_rfl
  rw [Fintype.card_fin] at hw
  refine ⟨_, ?_, hw.mono hl (by omega)⟩
  unfold allowance
  omega

/-- **Tighter onset of the affine gate law**, with an optional
replacement of the unknown optimum by any sufficient price. -/
theorem iff_of_allowance (he : premium k ≤ e) (hn : k + allowance k e ≤ n) :
    Work n k 3 G ↔ n + 2 * k + premium k ≤ G := by
  refine ⟨lower, fun h => ((optimum_fits k).at_length ?_).mono le_rfl h⟩
  exact (Nat.add_le_add_left (allowance_mono k he) _).trans hn

/-- The allowance is at most the available premium less
`(14/3)√k`, with an absolute constant for the integer floors. -/
theorem allowance_charge (he : premium k ≤ e) (hu : e ≤ 9 * k.sqrt + 102) :
    3 * allowance k e + 14 * k.sqrt ≤ 3 * e + 527 := by
  have hs : 28 * k.sqrt ≤ (784 * k - 2464 * e).sqrt + 1036 := by
    by_contra! hh
    let v := (784 * k - 2464 * e).sqrt
    have h : v + 1 + 1036 ≤ 28 * k.sqrt := by unfold v; omega
    have hx : 784 * k - 2464 * e < (v + 1) ^ 2 := Nat.lt_succ_sqrt' _
    have hy : 784 * k < (v + 1) ^ 2 + 2464 * e := by omega
    linarith only [Nat.mul_le_mul_left (28 * k.sqrt + v + 1) h, Nat.zero_le v, hy, hu,
      Nat.sqrt_le' k, show 38 ≤ k.sqrt by omega]
  have := premium_parity_lower k
  unfold allowance
  omega

theorem premium_linear (k : ℕ) : premium k ≤ 9 * k.sqrt + 102 := by
  apply (premium_bounds k).2.trans
  linarith only [Nat.sqrt_le' (2 * k.sqrt), sq_nonneg (((2 * k.sqrt).sqrt : ℤ) - 12)]

theorem optimum_allowance (k : ℕ) :
    3 * allowance k (premium k) + 14 * k.sqrt ≤ 3 * premium k + 527 :=
  allowance_charge le_rfl (premium_linear k)

/-- An easy-to-use sufficient condition without a second
square root. It accepts any upper bound for the premium. -/
theorem iff_of_compression (he : premium k ≤ e)
    (hn : 3 * k + 3 * e + 527 ≤ 3 * n + 14 * k.sqrt) :
    Work n k 3 G ↔ n + 2 * k + premium k ≤ G :=
  iff_of_allowance le_rfl (by have := optimum_allowance k; omega)

end StabCode.Work
