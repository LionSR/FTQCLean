/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.WeightFloor.ShellCost
import FTQCLean.Stabilizer.CheckCost.Incidence.CheckBudget
import FTQCLean.Stabilizer.CheckCost.Priority.FreeReadout

/-!
# A discrete low-density bound at any redundancy budget

Selecting the lightest possible distinct binary syndromes on
a register of free sites gives a converse for *all* one-error
stabilizers. At price `2u` per column the per-site load is at
least `3u` less an explicit finite-size correction.
-/

open Finset F2.WeightFloor

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {S : StabCode ι} {M : κ → Pauli ι}
  {r : ℕ}

/-- Lightest-layer count with neither a purity nor a minimal-list
hypothesis. -/
theorem IsGeneratedBy.free_incidence (hM : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hr : S.rank ≤ r) (s : ℕ) :
    (3 * S.numLogical + 1) * s ≤ 2 * (∑ j, (M j).weight) + saving r s := by
  obtain ⟨e, hb, hw⟩ := hM.exists_basis_embedding
  obtain ⟨g, hg, hp⟩ := hb.isGeneratedBy.exists_restricted_checks hd
  have hh := (Symp.Checks.separate_iff.mpr hp).incidence_lower s
  rw [Fintype.card_fin, Fintype.card_fin] at hh
  exact hh.trans (Nat.add_le_add
    (Nat.mul_le_mul_left 2 ((sum_le_sum fun j _ => hg j).trans hw)) (saving_mono hr s))

/-- Maximum possible load saving below `3u` per site, including
the cost of dropping up to `r` sites to remove degeneracy. -/
def allowance (r u : ℕ) := saving r (2 * u) / 2 + 3 * u * r

theorem IsGeneratedBy.sparse_work (hM : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hr : S.rank ≤ r) (u : ℕ) :
    3 * u * Fintype.card ι ≤ ∑ j, (M j).weight + allowance r u := by
  have hh := hM.free_incidence hd hr (2 * u)
  have hn := S.rank_add_numLogical
  have hi : 3 * u * S.numLogical ≤ ∑ j, (M j).weight + saving r (2 * u) / 2 := by
    have h : 2 * (3 * u * S.numLogical) ≤ 2 * ∑ j, (M j).weight + saving r (2 * u) := by
      linarith
    omega
  have hc := Nat.mul_le_mul_left (3 * u) hr
  rw [← hn, allowance]
  linarith

/-- An explicit fixed-degree estimate. -/
theorem allowance_le {u : ℕ} (hu : 0 < u) (hr : 3 * (2 * u - 1) ≤ r + 1) :
    allowance r u ≤ 2 * r ^ (2 * u - 1) + 3 * u * r := by
  have hh := saving_le_power hr
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * u)] at hh
  unfold allowance
  omega

theorem latin_exp_dom (u : ℕ) (hu : 1 ≤ u) : 18 * u ^ 2 ≤ 27 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    rw [pow_succ 27]
    nlinarith

/-- Exponential dependence only on the number of symbol pairs.
The ratio to the block length is at most `27^u/b`. -/
theorem allowance_latin {u b : ℕ} (hu : 1 ≤ u) (hb : 2 ≤ b) :
    allowance (3 * u * b) u ≤ 27 ^ u * b ^ (2 * u - 1) := by
  have ht := Nat.le_mul_of_pos_right (3 * u) (show 0 < b by omega)
  have hh := saving_blocks hb (show 2 * u - 1 ≤ 3 * u * b by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * u), pow_mul] at hh
  have hl : 18 * u ^ 2 * b ≤ 27 ^ u * b ^ (2 * u - 1) :=
    Nat.mul_le_mul (latin_exp_dom _ hu) (Nat.le_self_pow (by omega) _)
  have hv : 2 * (3 * u * (3 * u * b)) ≤ 27 ^ u * b ^ (2 * u - 1) :=
    le_trans (le_of_eq (by ring)) hl
  unfold allowance
  change saving (3 * u * b) (2 * u) ≤ 27 ^ u * b ^ (2 * u - 1) at hh
  omega

/-- Closed allowance for the six-incidence construction. -/
theorem allowance_six {b : ℕ} (hb : 0 < b) :
    allowance (6 * b) 2 = 18 * b ^ 3 + 9 * b ^ 2 + 43 * b + 2 := by
  have h : 6 * saving (6 * b) 4 = 216 * b ^ 3 + 108 * b ^ 2 + 84 * b + 24 := by
    have h₂ := Nat.choose_succ_right_eq (6 * b) 1
    have h₃ := Nat.choose_succ_right_eq (6 * b) 2
    norm_num [saving, sum_range_succ] at h₂ h₃ ⊢
    zify [show 1 ≤ 6 * b by omega, show 2 ≤ 6 * b by omega] at h₂ h₃ ⊢
    linarith [congrArg (· * (b : ℤ)) h₂]
  rw [allowance, show 2 * 2 = 4 by rfl]
  omega

theorem allowance_six_le {b : ℕ} (hb : 13 ≤ b) : allowance (6 * b) 2 ≤ 19 * b ^ 3 := by
  rw [allowance_six (by omega)]
  have h : 4 * b ^ 2 ≥ 43 * b + 2 := by nlinarith
  linarith [Nat.mul_le_mul_right (b ^ 2) hb]

end StabCode
