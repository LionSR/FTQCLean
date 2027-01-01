/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.SharpCap

/-!
# Gate cost of a deadline below three square roots

The cap `3t-m` forces a squared correction
`63(k-t²) + (98+42m)t` in three times the gate premium,
up to an additive `58+10m` before squaring. Both the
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

theorem peakDemand_succ (k m : ℕ) : peakDemand k (m + 1) = fastDemand k m := by
  unfold peakDemand fastDemand
  rw [show 56 + 42 * (m + 1) = 98 + 42 * m by omega]

/-- A test on the original checks suffices, even for a redundant list. -/
theorem faster_lower {n : ℕ} {κ : Type*} [Fintype κ] {S : StabCode (Fin n)}
    {M : κ → Pauli (Fin n)} (hm : S.IsGeneratedBy M)
    (hd : S.DistGE 3) (hk : k ≤ S.numLogical) (hg : ∑ j, (M j).weight ≤ n + 2 * k + e)
    (ht : ∀ i, Symp.Checks.siteLoad (fun j => (M j).toSymp) i ≤ 3 * k.sqrt - m)
    (hx : 65536 * (m + 2) ≤ k.sqrt) :
    23 * k.sqrt + (fastDemand k m - 1).sqrt + 1 ≤ 3 * e + 58 + 10 * m := by
  have hh := peak_lower (ρ := m + 1) hm hd hk hg (fun i => (ht i).trans (by omega))
    (peak_size (ρ := m + 1) hx)
  rw [peakDemand_succ] at hh
  omega

end StabCode.Work
