/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Rate
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Signed
import FTQCLean.FT.AharonovBenOr.Computation.Supply.Plan

/-!
# Calibrated hardware with a joint stochastic record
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

open Entrance

variable {E : Ports} {V : Alphabet T} {p a : ℕ} {ε : ℝ} {ρ : Script H S S}
    [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B]
    [Fintype I] [DecidableEq I] [DecidableEq O] [Fintype O]

theorem compiled_joint {u : Net K J A B} {v : Net G I A B}
    (h : SupplyPlan P L R u v w d t p n r ε) (hr : RecoveryRange c ρ)
    {t₁ : Chain m a r (gates (initial I A B))} {t₂ : Chain m a r (gates (final I A B))}
    (h₁ : Retains c ρ P L (front v) (initial I A B) t₁)
    (h₂ : Observed c ρ P R (front v) (Terminal.root _ (final I A B)) t₂) (he : 0 < ε)
    {g : Adapter Q (words F T)}
    (Y : JointBackend (InputMap.alphabet (g.gates G)) V (accuracyIndex m a))
    (j : InputMap.Plan T (grid (region S r A) F)) (y : Wire (grid (region S r A) F) T)
    (z : Y.compiler.Schedule ((g.expand (physical P L R r v)).primeInputs j) true)
    (x : Wire A Q) (f : Wire B Q → O)
    (hy : InputMap.value j y = g.load (repetition S r x)) :
    z.rows.Accurate y (f ∘ R.ballot r B ∘ g.read)
      (expected u x f) Y.threshold ε := by
  have hn : ((g.expand (physical P L R r v)).primeInputs j).Numbered := by
    constructor
    · rw [Net.prime_events, g.events]
      exact h.packed.once
    rw [Net.prime_events, g.events]
    exact h.packed.covered
  have hq := jointLimit_pos (accuracyIndex m a)
  have hu := jointLimit_le (accuracyIndex m a)
  have hg := replay_pair t₁ t₂ Y.calibration z hn y
    (f ∘ R.ballot r B ∘ g.read) (expected_dist v x f)
    (locate P L R r v) (once P L R r v)
    (fun F hF hG _ hM => selected_joint g hr h₁ h₂ x f F hF hG j y hy hM)
    (by positivity) (by linarith) Y.positive.le (calibrated Y)
  have hμ : 0 < min ε 1 := lt_min he zero_lt_one
  intro Ω _ law hb e
  obtain ⟨ht, hδ⟩ := hg Ω law hb e
  refine ⟨ht, (statDist_triangle _ (expected v x f) _).trans ?_⟩
  refine (add_le_add hδ (source_error u v h.translation.close hμ.le x f)).trans ?_
  rw [← volume_eq v h.translation.numbered, h.depth_eq]
  exact (add_le_add (amount_at_depth m a (volume v) he)
    (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))).trans (by linarith)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
