/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.ClockCoherence

/-!
# One hardware library and a positive common threshold

Reserve a quarter of the smaller of the signed and stochastic
budgets for the exact mixture. The physical slot multiplier appears
only on the actual hardware noise.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

open PhysicalClock

def jointLimit (m : ℕ) := min (cap m 1) (SignedClock.limit m)

theorem jointLimit_pos (m : ℕ) : 0 < jointLimit m :=
  lt_min (cap_pos _ _) (SignedClock.limit_pos _)

theorem jointLimit_le (m : ℕ) : jointLimit m ≤ 1 :=
  (min_le_left _ _).trans (cap_le_one _ _)

structure JointBackend (G H : Alphabet Q) (m : ℕ) where
  blank : Q
  slots : ℕ
  ticks : ℕ
  width : ℕ
  compiler : Implementation G H slots
  schedule : compiler.Fits ticks width
  calibration : compiler.Calibration (jointLimit m / 4)

namespace JointBackend

theorem exists_of_valid {T : Target.SetUp Q} (h : T.Valid) (hk : G.Bounded b) (m : ℕ) :
    Nonempty (JointBackend G (Target.alphabet T) m) := by
  let : Nonempty Q := ⟨T.blank⟩
  have hp := jointLimit_pos m
  have hn := jointLimit_le m
  obtain ⟨_, _, _, L, hc, ⟨ha⟩⟩ := Calibrate.install (Target.complete T h) hk
    (by positivity : 0 < jointLimit m / 4) (by linarith)
  exact ⟨T.blank, _, _, _, L, hc, ha⟩

variable (Y : JointBackend G H m)

def threshold := reducedRate (jointLimit m) (2 * (jointLimit m / 4)) Y.slots

theorem positive : 0 < Y.threshold :=
  reducedRate_pos _ (by linarith [jointLimit_pos m])

theorem stochastic : Y.slots * Y.threshold + jointLimit m / 4 ≤ cap m 1 := by
  have h : Y.threshold * (Y.slots + 1) = jointLimit m - 2 * (jointLimit m / 4) :=
    div_mul_cancel₀ _ (by positivity)
  have hq : jointLimit m ≤ cap m 1 := min_le_left _ _
  linarith [Y.positive, jointLimit_pos m]

variable {u : Net G J A B}

def clock (u : Net G J A B) (ht : u.Timed) (hn : u.events.Nodup) :
    Y.compiler.Schedule u true := Implementation.plan Y.blank Y.schedule u ht hn

theorem costs (p : Y.compiler.Schedule u true) (hn : u.events.Nodup) (ht : u.Timed) :
    p.rows.net.events.Nodup ∧ p.rows.net.Timed ∧
    p.rows.net.ticks = u.ticks * Y.ticks ∧ p.rows.net.space ≤ u.space * Y.width ∧
    p.rows.net.events.length ≤ u.events.length * Y.slots :=
  ⟨p.orders.events.nodup_iff.mp (Y.schedule.nodup u hn),
    p.orders.timed (Y.schedule.timed_expand u ht),
    p.orders.ticks.symm.trans (Y.schedule.ticks_expand u),
    p.orders.space.trans (Y.schedule.space_expand u),
    p.orders.events.length_eq.symm.trans_le (Y.schedule.volume u)⟩

theorem coherent [Fintype O] [DecidableEq O] (p : Y.compiler.Schedule u true)
    {x : Wire A Q} {f : Wire B Q → O} {ideal : O → ℝ}
    (h : u.LocalOutput x f ideal (SignedClock.limit m) ε) :
    p.rows.net.LocalOutput x f ideal Y.threshold ε := by
  have hp := jointLimit_pos m
  refine p.local_output Y.schedule Y.calibration (by positivity) ?_
  intro η hη hr
  exact h η hη (hr.trans_le (min_le_right _ _))

end JointBackend

end

end FTQCLean.AharonovBenOr.LevelReduction
