/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Masks
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Physical
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerSimulation

/-!
# Signed comparison on the actual first-gate schedule

The same physical event mask controls the entire first channel,
including the input conversion. The signed hybrid expansion is
performed on the converted alphabet.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

open PhysicalClock SignedClock SupportedChannel

namespace Entrance

variable (a : Adapter Q (words E T)) [Nonempty S] [Nonempty A] [Nonempty B]

open scoped ComplexOrder

variable {P : Book G S m} {L R : Reader G S m} {c : Coding Q S} {D : Companion G}
    [Fintype O] [DecidableEq O]

theorem primed_threshold [DecidableEq J] [Fintype J]
    (l : P.LocalRule c.cut k) (hc : c.Margin) (hl : L.Writes c k) (hr : R.Correct c k)
    (ha : P.Aligned D) (hk : 0 < k)
    (u : Net G J A B) (hu : Completed D (front u)) (hn : u.Numbered)
    (hp : (physical P L R r u).Numbered) (x : Wire A Q) (f : Wire B Q → O)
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
    exact hp.once
  refine (Net.noisy_error (locate P L R r u) (once P L R r u) hk _ ho d (h.mono hη.le)
    _ ?_ _ _ ?_).trans ?_
  · rw [rectangularTraceNorm_eq_re_trace_of_posSemidef (density_psd _),
      density_trace, Complex.one_re]
  · intro F hF
    have heq : enabled (mask (fun _ => .actual) F) = fun i => decide (i ∈ F) := by
      funext i
      by_cases hi : i ∈ F <;> simp [enabled, mask, hi]
    rw [Net.reports, heq]
    exact sparse_inputs P L R a l hc hl hr ha u hu x f F hF j y hy (Net.run_accounts _ _ _)
  rw [← volume_eq u hn, hd]
  exact (mul_le_mul_of_nonneg_left (rate_at_depth m _ hk he)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (by linarith)

theorem Simulation.local_inputs {I : Type} [Fintype I] [DecidableEq I] {p : ℕ}
    {u : Net K J A B} {v : Net G I A B} (h : Simulation P L R u v w d t p r q η ε)
    (l : P.LocalRule c.cut 1) (hc : c.Margin) (hl : L.Writes c 1) (hr : R.Correct c 1)
    (ha : P.Aligned D) (hv : Completed D (front v))
    (x : Wire A Q) (f : Wire B Q → O)
    (j : InputMap.Plan T (grid (region S r A) E)) (y : Wire (grid (region S r A) E) T)
    (hy : InputMap.value j y = a.load (repetition S r x)) (he : 0 < ε) :
    ((a.expand (physical P L R r v)).primeInputs j).LocalOutput y
      (f ∘ R.ballot r B ∘ a.read) (expected u x f) (limit m) ε := by
  have hμ : 0 < min ε 1 := lt_min he zero_lt_one
  have hδ : min ε 1 / 2 / 2 ≤ 1 / 2 := by linarith [min_le_right ε 1]
  have ht : r = SignedClock.depth 1 (volume v) (min ε 1 / 2) := by
    rw [SignedClock.depth, min_eq_left hδ, h.depth_eq]
  have hg := primed_threshold a l hc hl hr ha (by decide) v hv
    h.translation.numbered h.packed x f j y hy (by positivity) ht
  exact hg.transfer (source_error u v h.translation.close hμ.le x f)
    (by linarith [min_le_left ε 1])

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
