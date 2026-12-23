/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.Hardware
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Signed

/-!
# A signed expansion on selected inputs with the original occurrence ledger
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder

open PhysicalClock Entrance SupportedChannel

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {L R : Reader G S m}
    {D : Companion G} [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B]
    [DecidableEq J] [Fintype J] [Fintype O] [DecidableEq O] {E : Ports}

open SignedClock

theorem Corrects.selected_diamond (a : Adapter Q (words E T))
    (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hb : radius + 1 ≤ q) (hp : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (hv : Consistent R c k radius) (ha : P.Aligned D)
    (hk : 0 < k) {ε : ℝ}
    (u : Net G J A B) (hu : Completed D (front u)) (hn : u.Numbered)
    (hph : (physical P L R r u).Numbered) (x : Wire A Q) (f : Wire B Q → O)
    (j : InputMap.Plan T (grid (region S r A) E)) (y : Wire (grid (region S r A) E) T)
    (hy : InputMap.value j y = a.load (repetition S r x))
    (he : 0 < ε) (hd : r = SignedClock.depth k (volume u) ε) :
    ((a.expand (physical P L R r u)).primeInputs j).LocalOutput y
      (f ∘ R.ballot r B ∘ a.read) (expected u x f) (limit m) ε := by
  intro η _ hη d h
  refine ⟨Net.noisy_dist _ _ (density_psd _) ?_ _, ?_⟩
  · rw [density_trace, Complex.one_re]
  have ho : ((a.expand (physical P L R r u)).primeInputs j).events.Nodup := by
    rw [Net.prime_events, a.events]
    exact hph.once
  refine (Net.noisy_error (locate P L R r u) (once P L R r u) hk _ ho d (h.mono hη.le)
    _ ?_ _ _ ?_).trans ?_
  · rw [rectangularTraceNorm_eq_re_trace_of_posSemidef (density_psd _),
      density_trace, Complex.one_re]
  · intro F hF
    have heq : enabled (mask (fun _ => .actual) F) = fun i => decide (i ∈ F) := by
      funext i
      by_cases hi : i ∈ F <;> simp [enabled, mask, hi]
    rw [Net.reports, heq]
    exact hc.selected_hardware a hr hb hp hl hv ha u hu x f F hF j y hy (Net.run_accounts _ _ _)
  rw [← volume_eq u hn, hd]
  exact (mul_le_mul_of_nonneg_left (rate_at_depth m _ hk he)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (by linarith)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
