/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.Backend
import FTQCLean.FT.AharonovBenOr.Threshold.Replacement.Packed
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.DimensionDeployment

/-!
# Stochastic correctness through both alphabet changes

Apply the physical ledger estimate to the actual sparse theorem.
The protected computation uses the same depth as the signed bound.
Account separately for approximation of the source computation.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

open PhysicalClock

namespace Entrance

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} {V : Alphabet T}
    {P : Book G S m} {L R : Reader G S m} {c : Coding Q S} {Z : Companion G}
    [Nonempty S] [Nonempty A] [Nonempty B] [DecidableEq O] [Fintype O]

theorem Simulation.joint_digits {u : Net K J A B} {v : Net G I A B}
    (h : Simulation P L R u v w d t p r q η ε)
    (l : P.LocalRule c.cut 1) (hc : c.Margin) (hl : L.Writes c 1) (hr : R.Correct c 1)
    (ha : P.Aligned Z) (hv : Completed Z (front v)) (he : 0 < ε)
    {g : Adapter Q (words F T)} (Y : JointBackend (g.gates G) V m)
    (z : Y.compiler.Schedule (g.expand (physical P L R r v)) true)
    (x : Wire A Q) (f : Wire B Q → O) :
    z.rows.Accurate (g.load (repetition S r x)) (f ∘ R.ballot r B ∘ g.read)
      (expected u x f) Y.threshold ε := by
  have hn : (g.expand (physical P L R r v)).Numbered := by
    constructor
    · rw [g.events]
      exact h.packed.once
    rw [g.events]
    exact h.packed.covered
  have hq := jointLimit_pos m
  have hu := jointLimit_le m
  have hg := Y.calibration.transfer z hn (g.load (repetition S r x))
    (f ∘ R.ballot r B ∘ g.read) (expected_dist v x f)
    (locate P L R r v) (once P L R r v) 1
    (fun F hF _ hM => sparse_digits P L R g l hc hl hr ha v hv x f F hF hM)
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

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
