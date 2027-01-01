/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Profile

/-!
# A fourth-root lower bound on the gate premium

An original converse in the direct readout model. The integer
gap above the leading term controls the off-peak parity charge.
At the same time, the signed tests force the square of this
charge to absorb a term of order the peak load. The argument
starts with an optimal basis and allows degenerate codes.
-/

open Finset

namespace StabCode.Work

/-- **A fourth-root correction is unavoidable** for the least
premium over `n+2k`, including degenerate stabilizers of any
physical length. Here `slack k e = 3e + 360 − 23⌊√k⌋`. -/
theorem premium_fourth_square (k : ℕ) :
    14 * k.sqrt ≤ (slack k (premium k) + 154) ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  by_cases hs : 11 * slack k (premium k) ≤ k.sqrt
  · obtain ⟨S, M, hb, hd, hl, hg⟩ := optimum k
    obtain ⟨_, _, _, _, _, _, _, h, _⟩ :=
      capped_profile hb.isGeneratedBy hd hl hg (U := S.rank)
        (fun _ => (card_le_univ _).trans_eq (Fintype.card_fin _)) hk hs
    have := h.full
    have := h.charge
    exact h.net_lower h.net (by omega) fun _ => h.imbalance
  nlinarith only [show k.sqrt < 11 * slack k (premium k) by omega,
    Nat.zero_le (slack k (premium k)), Nat.zero_le (slack k (premium k) ^ 2)]

/-- Integer form of the lower bound, rounding the positive
fourth-root term up to the next integer. -/
theorem premium_fourth_lower (k : ℕ) :
    23 * k.sqrt + ((14 * k.sqrt - 1).sqrt + if k.sqrt = 0 then 0 else 1) ≤
      3 * premium k + 514 := by
  have hh := premium_fourth_square k
  have hl := premium_parity_lower k
  by_cases hk : k.sqrt = 0
  · simp [hk]
  rw [ite_eq_right hk]
  have : (14 * k.sqrt - 1).sqrt < slack k (premium k) + 154 :=
    Nat.sqrt_lt'.mpr (by omega)
  unfold slack at this
  omega

end StabCode.Work
