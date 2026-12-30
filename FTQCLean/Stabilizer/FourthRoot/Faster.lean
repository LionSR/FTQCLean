/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.FourthRoot.Shortfall

/-!
# Gate cost of a deadline below three square roots

The cap `3t-m` forces a squared correction
`63(k-t²) + (98+42m)t` in three times the gate premium,
up to an additive `320+38m` before squaring. Both the
coefficient of the saving and the variation between squares
will be attained by the batched construction.
-/

namespace StabCode.Work

/-- Price term for a cap of `3⌊√k⌋ - m` on the peak. -/
def fastDemand (k m : ℕ) := 63 * (k - k.sqrt ^ 2) + (98 + 42 * m) * k.sqrt

variable {k e r q L B z l J m : ℕ}

theorem fastDemand_bounds (k m : ℕ) :
    (98 + 42 * m) * k.sqrt ≤ fastDemand k m ∧
    fastDemand k m ≤ (224 + 42 * m) * k.sqrt := by
  have ht : k < (k.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' k
  have hx : k - k.sqrt ^ 2 ≤ 2 * k.sqrt := Nat.sub_le_iff_le_add.mpr (by nlinarith only [ht])
  unfold fastDemand
  rw [add_mul, add_mul]
  constructor <;> omega

private theorem over_limit (hk : 65536 * (m + 2) ≤ k.sqrt)
    (hs : (232 + 42 * m) * k.sqrt < slack k e ^ 2) :
    fastDemand k m ≤ (slack k e + 38 * m - 40) ^ 2 := by
  have hx := (fastDemand_bounds k m).2
  by_cases hm : 2 ≤ m
  · have ht : slack k e ≤ slack k e + 38 * m - 40 := by omega
    exact (hx.trans (Nat.mul_le_mul_right _ (by omega))).trans
      (hs.le.trans (Nat.pow_le_pow_left ht 2))
  have hp : 5000 ≤ slack k e := by
    by_contra! hn
    nlinarith only [hk, hs, Nat.pow_le_pow_left hn.le 2, Nat.zero_le m, Nat.zero_le (m * k.sqrt)]
  have he := Nat.sub_add_cancel (show 40 ≤ slack k e by omega)
  refine le_trans ?_ (Nat.pow_le_pow_left (show slack k e - 40 ≤ slack k e + 38 * m - 40
    by omega) 2)
  have hy : 125 * (224 + 42 * m) ≤ 123 * (232 + 42 * m) := by omega
  nlinarith only [Nat.mul_le_mul_right k.sqrt hy, hx, hs, he, congrArg (· ^ 2) he,
    Nat.mul_le_mul_right (slack k e) hp, hp]

private theorem compare_census (h : CappedProfile k e r q L B z l J)
    (hk : 65536 * (m + 2) ≤ k.sqrt) (hl : l ≤ 3 * k.sqrt - m)
    (hs : slack k e ^ 2 ≤ (232 + 42 * m) * k.sqrt) :
    fastDemand k m ≤ (slack k e + 38 * m - 40) ^ 2 := by
  let U := 3 * k.sqrt - m
  let Y := 2 * slack k e + 74 * m - 158
  let S := slack k e + 38 * m - 40
  have hu : U + m = 3 * k.sqrt := Nat.sub_add_cancel (by omega)
  have hv : U ^ 2 + 6 * m * k.sqrt = 9 * k.sqrt ^ 2 + m ^ 2 := by
    nlinarith only [congrArg (· ^ 2) hu, congrArg (· * m) hu]
  have hp := h.slack_ge
  have hy : Y + 158 = 2 * slack k e + 74 * m := Nat.sub_add_cancel (by omega)
  have ht : S + 40 = slack k e + 38 * m := Nat.sub_add_cancel (by omega)
  have hh := h.shortfall_test hk hl hs
  change 252 * k + 1848 * U ≤ 28 * U ^ 2 + Y ^ 2 + 36 * Y + 672 * e + 8668 at hh
  change fastDemand k m ≤ S ^ 2
  unfold fastDemand
  nlinarith only [hh, hu, hv, hy, ht, h.slack_eq, hp, Nat.sub_add_cancel (Nat.sqrt_le' k),
    congrArg (· ^ 2) hy, congrArg (· ^ 2) ht, Nat.zero_le m, Nat.zero_le (m ^ 2),
    Nat.zero_le (slack k e * m)]

/-- A test on the original checks suffices, even for a redundant list. -/
theorem faster_lower {n : ℕ} {κ : Type*} [Fintype κ] {S : StabCode (Fin n)}
    {M : κ → Pauli (Fin n)} (hm : S.IsGeneratedBy M)
    (hd : S.DistGE 3) (hk : k ≤ S.numLogical) (hg : ∑ j, (M j).weight ≤ n + 2 * k + e)
    (ht : ∀ i, Symp.Checks.siteLoad (fun j => (M j).toSymp) i ≤ 3 * k.sqrt - m)
    (hx : 65536 * (m + 2) ≤ k.sqrt) :
    23 * k.sqrt + (fastDemand k m - 1).sqrt + 1 ≤ 3 * e + 320 + 38 * m := by
  have hp : 0 < k := by have := Nat.sqrt_le_self k; omega
  have hh : fastDemand k m ≤ (slack k e + 38 * m - 40) ^ 2 := by
    by_cases hs : slack k e ^ 2 ≤ (232 + 42 * m) * k.sqrt
    · have hu : 11 * slack k e ≤ k.sqrt := by
        by_contra! hn
        have hl : 121 * (232 + 42 * m) ≤ k.sqrt := by omega
        nlinarith only [hs, Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0),
          Nat.mul_le_mul_right k.sqrt hl]
      obtain ⟨_, _, _, _, _, _, _, h, hl, _⟩ := capped_profile hm hd hk hg ht hp hu
      exact compare_census h hx hl hs
    exact over_limit hx (by omega)
  have he : 0 < fastDemand k m := (Nat.mul_pos (by omega : 0 < 98 + 42 * m)
    (by omega : 0 < k.sqrt)).trans_le (fastDemand_bounds _ _).1
  have hu : (fastDemand k m - 1).sqrt < slack k e + 38 * m - 40 :=
    Nat.sqrt_lt'.mpr (by omega)
  have hfit : Fits k n e := ⟨n, by omega, of_rows hm hd hk hg⟩
  have := hfit.premium_le
  have := premium_parity_lower k
  unfold slack at hu
  omega

end StabCode.Work
