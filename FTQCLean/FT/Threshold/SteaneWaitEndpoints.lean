/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneWaitSite
import FTQCLean.FT.Threshold.SteaneWaitFilter

/-!
# Frames at the first and last physical waits

An entrance pulse changes the syndrome used by the controller. A pulse after
the last observation changes the measured data with the earlier frame already
fixed. These equations retain the multiplication order and its complex phase.
-/

open Steane713.Ancilla Steane713.Syndrome.HadamardRect Steane713.Syndrome.PauliHistory

namespace Steane713.Syndrome.WaitHistory

theorem silent_out (f : ECLabel) (P : Pauli Wire) : (silent f).out P = (canon P)⁻¹ * P := by
  simp only [EC.out, EC.picked, EC.beforeFrame, EC.lastIn, EC.middleIn, Round.words, Round.out,
    Check.word, Check.exiting, Check.ofHalf, component, Half.seen,
    Half.out, silent, no_clocks, ite_self]
  rfl

theorem entrance_out (f : ECLabel) (v : Label) (P : Pauli Wire) : (entrance f v).out P =
    (canon (pauli v * P))⁻¹ * (pauli v * P) := by
  have eq b : accumulate (pulse (.factory 0) v) (early b) P = pauli v * P := by
    rw [accumulate_pulse, (first_counts b).1, pow_one]
  have later b (Q : Pauli Wire) : accumulate (pulse (.factory 0) v) (late b) Q = Q := by
    rw [accumulate_pulse, (first_counts b).2, pow_zero, one_mul]
  simp only [EC.out, EC.picked, EC.beforeFrame, EC.lastIn, EC.middleIn, Round.words, Round.out,
    Check.word, Check.exiting, Check.ofHalf, component, Half.seen,
    Half.out, entrance, no_clocks, eq, later, ite_self]
  rfl

def exitPulse (f : ECLabel) (v : Label) : EC
  | .last, .phase => .ofHalf ⟨f .last .phase, pulse .read v⟩
  | p, a => .ofHalf ⟨f p a,0⟩

theorem last_counts : ∀ b : Bool, (early b).count .read = 0 ∧ (late b).count .read = 1 := by decide

theorem exit_out (f : ECLabel) (v : Label) (P : Pauli Wire) :
    (exitPulse f v).out P = (canon P)⁻¹ * (pauli v * P) := by
  have earlyId b (Q : Pauli Wire) : accumulate (pulse .read v) (early b) Q = Q := by
    rw [accumulate_pulse, (last_counts b).1, pow_zero, one_mul]
  have latePulse b (Q : Pauli Wire) : accumulate (pulse .read v) (late b) Q = pauli v * Q := by
    rw [accumulate_pulse, (last_counts b).2, pow_one]
  simp only [EC.out, EC.picked, EC.beforeFrame, EC.lastIn, EC.middleIn, Round.words, Round.out,
    Check.word, Check.exiting, Check.ofHalf, component, Half.seen,
    Half.out, exitPulse, no_clocks,
    earlyId, latePulse, ite_self]
  rfl

end Steane713.Syndrome.WaitHistory
