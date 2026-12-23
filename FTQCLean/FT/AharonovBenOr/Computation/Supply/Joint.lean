/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Supply.Plan
import FTQCLean.FT.AharonovBenOr.Computation.Input.Hardware
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Stochastic

/-!
# Calibrated hardware with joint faults and shared occurrence labels
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder

open PhysicalClock Entrance

variable {E : Ports} {V : Alphabet T} {p : ℕ} {ε : ℝ}
    {P : Book G S m} {L R : Reader G S m} {c : Code Q S} {Z : Companion G}
    {ρ : Script H S S} [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B]
    [Fintype I] [DecidableEq I] [DecidableEq O] [Fintype O]

theorem SupplyPlan.joint_inputs {u : Net K J A B} {v : Net G I A B}
    (h : SupplyPlan P L R u v w d t p n r ε)
    (hc : Corrects c q ρ) (hr : RecoveryRange c ρ) (hb : radius + 1 ≤ q)
    (l : P.LocalRule (cut c radius) 1) (hl : Loads L c 1 radius) (hd : Consistent R c 1 radius)
    (ha : P.Aligned Z) (hv : Completed Z (front v)) (he : 0 < ε)
    {g : Adapter Q (words F T)} (Y : JointBackend (InputMap.alphabet (g.gates G)) V m)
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
  have hq := jointLimit_pos m
  have hu := jointLimit_le m
  have hg := Y.calibration.transfer z hn y
    (f ∘ R.ballot r B ∘ g.read) (expected_dist v x f)
    (locate P L R r v) (once P L R r v) 1
    (fun F hF _ hM => hc.selected_hardware g hr hb l hl hd ha v hv x f F hF j y hy hM)
    (by positivity) (by linarith) Y.positive.le (cap_pos m 1).le (cap_le_one m 1) Y.stochastic
  have hμ : 0 < min ε 1 := lt_min he zero_lt_one
  intro Ω _ law hb e
  obtain ⟨ht, hδ⟩ := hg Ω law hb e
  refine ⟨ht, (statDist_triangle _ (expected v x f) _).trans ?_⟩
  refine (add_le_add hδ (source_error u v h.translation.close hμ.le x f)).trans ?_
  rw [← volume_eq v h.translation.numbered, h.depth_eq]
  have hp := bound_at_depth m (volume v) (by decide : 0 < 1)
    (by positivity : 0 < min ε 1 / 2 / 2)
  linarith [min_le_left ε 1]

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
