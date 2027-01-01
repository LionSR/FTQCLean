/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.GroupLoss.Rate
import FTQCLean.FT.Erasure.GroupLoss.RecoveryFloor

/-!
# An explicit improvement over the bounded-check erasure ceiling

The correction from local recovery already gives a strict improvement at
zero trials. It is present for every positive loss probability below one
half, every check weight w ≥ 2, and any group density. Keeping nonempty
loss classes gives an additional choice of lines.
-/

open binomialExcess

namespace GroupLoss

variable {p : ℝ} {w a : ℕ}

/-- Slope of the affine leakage comparison including local recovery. -/
noncomputable def recoverySlope (p : ℝ) (w a t : ℕ) : ℝ :=
  lineSlope p (recoveryGain p w) w a t

/-- Rate ceiling with local recovery and the line at t independent trials. -/
noncomputable def recoveryCeiling (p : ℝ) (w a t : ℕ) (γ : ℝ) : ℝ :=
  lineCeiling p (recoveryGain p w) w a t γ

theorem recoverySlope_pos (hp : 0 < p) (hp' : p ≤ 1 / 2) (hw : 2 ≤ w) (a t : ℕ) :
    0 < recoverySlope p w a t :=
  lineSlope_pos hp.le (by linarith) (recoveryGain_nonneg hp.le hp' _)
    (recoveryGain_lt_one hp hp' hw) _ _ _

/-- The loss-group sizes enter neither the denominator nor the numerator
of the zero-trial ceiling. -/
noncomputable def recoveryBase (p : ℝ) (w : ℕ) : ℝ :=
  1 - 2 * p / (1 - (1 - 2 * p) * (1 - p) ^ (w - 1) - p * (1 - 2 * p) ^ (w - 1))

theorem recoverySlope_zero (hp' : p ≤ 1 / 2) (hw : 2 ≤ w) (ha : 0 < a) :
    recoverySlope p w a 0 =
      1 - (1 - 2 * p) * (1 - p) ^ (w - 1) - p * (1 - 2 * p) ^ (w - 1) := by
  have hq : 0 < 1 - p := by linarith
  have he : (1 - p) ^ w = (1 - p) ^ (w - 1) * (1 - p) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ w)]
  simp only [recoverySlope, lineSlope, slope_no_trials ha, mul_zero, zero_mul, add_zero,
    recoveryGain_eq hp', he, div_pow]
  field_simp
  ring

theorem recoveryCeiling_zero (hp' : p ≤ 1 / 2) (hw : 2 ≤ w) (ha : 0 < a) (γ : ℝ) :
    recoveryCeiling p w a 0 γ = recoveryBase p w := by
  simp only [recoveryCeiling, lineCeiling, Nat.cast_zero, zero_mul, eq_zero_of_le (Nat.zero_le a),
    sub_zero, mul_zero, ← recoverySlope.eq_def, recoverySlope_zero hp' hw ha, recoveryBase]

/-- **Strict separation at every nontrivial erasure rate.** Compare
Delfosse and Zémor, *Upper Bounds on the Rate of Low Density Stabilizer
Codes for the Quantum Erasure Channel*, Theorem 3.8. -/
theorem recoveryBase_lt_delfosseZemor (hp : 0 < p) (hp' : p < 1 / 2) (hw : 2 ≤ w) :
    recoveryBase p w < delfosseZemor p w := by
  rw [← recoveryCeiling_zero hp'.le hw (by decide : 0 < 1) 1,
    ← rateCeiling_zero hp hp'.le (by omega : 0 < w) (by decide : 0 < 1) 1]
  simp only [recoveryCeiling, rateCeiling, lineCeiling, Nat.cast_zero, zero_mul,
    eq_zero_of_le (by decide : 0 ≤ 1), sub_zero, mul_zero, sub_lt_sub_iff_left]
  refine div_lt_div_of_pos_left (by positivity) (recoverySlope_pos hp hp'.le hw 1 0) ?_
  simp only [lineSlope, slope_no_trials (by decide : 0 < 1), mul_zero, zero_mul, add_zero,
    sub_lt_sub_iff_left]
  exact mul_lt_mul_of_pos_right (recoveryGain_strict hp hp' w)
    (pow_pos (by linarith) _)

variable {ι β κ : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
  (b : ι → β) {S : StabCode ι} {M : κ → Pauli ι}

/-- The leakage certificate in rate units. -/
theorem meanLogical_ge_recoveryRate (hM : S.IsGeneratedBy M)
    (hp : 0 < p) (hp' : p ≤ 1 / 2) (hw : 2 ≤ w)
    (hg : ∀ k, (blocks b (M k).toSymp).card ≤ w)
    (ha : ∀ j, 2 * (Fintype.preimage b {j}).card ≤ a)
    {γ : ℝ} (hγ : γ * Fintype.card ι = Fintype.card β) (t : ℕ) :
    recoverySlope p w a t * (S.numLogical - recoveryCeiling p w a t γ * Fintype.card ι) ≤
      lossFactor b S * meanLogical b S (fun _ => p) := by
  have hk : (S.rank : ℝ) + S.numLogical = Fintype.card ι := by
    exact_mod_cast S.rank_add_numLogical
  rw [recoverySlope, recoveryCeiling, ← line_identity (recoverySlope_pos hp hp' hw a t) hk hγ]
  exact meanLogical_ge_recovery b S hM hp.le hp' hw hg ha t

end GroupLoss
