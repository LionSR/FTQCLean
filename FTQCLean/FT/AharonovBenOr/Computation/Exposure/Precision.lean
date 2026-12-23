/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Exposure.Distance
import FTQCLean.FT.AharonovBenOr.Computation.Input.Clock
import FTQCLean.FT.AharonovBenOr.Computation.Run.Execution

/-!
# A common recursion depth pays for both boundary comparisons
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {L R : Reader G S m}

theorem amount_at_depth (m w v : ℕ) {ε : ℝ} (hε : 0 < ε) :
    2 * amount m w (PhysicalClock.depth 1 v (precision ε)) v ≤ ε / 2 := by
  let d := PhysicalClock.depth 1 v (precision ε)
  let a := w * m
  have hp := limit_pos a
  have hc := limit_gain a Nat.one_pos
  have hl : 2 * limit a ≤ 1 := by
    have hh := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := a)
    rw [pow_one] at hc
    nlinarith
  have ht : 2 * ((v : ℝ) * rate a 1 (limit a) d) ≤ precision ε := by
    rw [rate_eq, ← mul_assoc, ← mul_assoc]
    apply le_trans _ (geometric_at_depth v Nat.one_pos (precision_pos hε))
    exact mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg v)])
      (pow_le_pow_left₀ (by positivity) hc _) (by positivity) (by positivity)
  have he := rate_bounds hp.le (limit_le a) (hc.trans (by norm_num)) d
  have h₁ : (v : ℝ) * rate a 1 (limit a) d ≤ 1 / 2 := by
    unfold precision at ht
    linarith [min_le_right ε (1 : ℝ)]
  have hh := (nonempty_estimate v he.1 h₁).trans ht
  change 2 * ((1 + rate a 1 (limit a) d) ^ v - 1) ≤ ε / 2
  unfold precision at hh
  linarith [min_le_left ε (1 : ℝ)]

open Entrance

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty A] [Nonempty B]
    [Fintype O] [DecidableEq O] {u : Net G J A B}
    {t : Chain m w r (gates (initial J A B))} {s : Chain m w r (gates (final J A B))}

theorem signed_rows [Nonempty Q] (hr : RecoveryRange c v)
    (ht : Compares c v P L (front u) (initial J A B) t)
    (hs : Observed c v P R (front u) (Terminal.root _ (final J A B)) s)
    (hn : u.Numbered) (hz : (executed P L R r u).Timed)
    (ho : (executed P L R r u).events.Nodup) (x : Wire A Q) (f : Wire B Q → O) :
    (fullTimeline P L R r u hz).net.LocalOutput (repetition S r x)
      (f ∘ R.ballot r B) (expected u x f) (strength m w) (2 * amount m w r (volume u)) := by
  apply input_on_rows hz x
  intro η _ hη d hd
  refine ⟨Net.noisy_dist _ _ (density_psd _) ?_ _, ?_⟩
  · rw [density_trace, Complex.one_re]
  exact signed_distance hr ht hs hn ho x f d (hd.mono hη.le)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
