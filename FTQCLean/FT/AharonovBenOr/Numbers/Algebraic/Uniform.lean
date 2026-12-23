/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Print

/-!
# Uniform printed approximations and their physical charges
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

open Program

def clock (w d k : ℕ) := w * (k + 1) ^ d

theorem clock_base (w d k : ℕ) : w ≤ clock w d k :=
  Nat.le_mul_of_pos_right _ (by positivity)

theorem clock_mono {w' d' : ℕ} (hw : w ≤ w') (hd : d ≤ d') (k : ℕ) :
    clock w d k ≤ clock w' d' k :=
  Nat.mul_le_mul hw (Nat.pow_le_pow_right (by omega) hd)

theorem clock_fast (w d : ℕ) : Fast unary unary (clock w d) :=
  Fast₂.mul.comp (Fast.const w) (Fast.succ.power_unary d)

theorem overhead (h : n ≤ m * (t + 1 + 1) ^ d) :
    w * (n + 1) ≤ clock (w * (m * 2 ^ d + 1)) d t := by
  rw [clock, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.succ_mul, Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.add_le_add (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
    (show 0 < (t + 1) ^ d by positivity)

variable {X Y Z : Type} {L : Layout Q X} {M : Layout Q Y} {N : Layout Q Z}
    [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

def Generates (G : Alphabet Q) (L : Layout Q X) (M : Layout Q Y) (T : Process X Y) :=
  ∃ (w d : ℕ) (P : ℕ → Program G L M), 0 < w ∧ Printed (fun k => (P k).net) ∧
    ∀ k, (P k).Within w (clock w d k) ∧ Diamond ((P k).channel.map - T) (FinitePrecision.radius k)

omit [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem framed_bound (P : Program G L M) (R : Program G M N)
    {T : Program G M M} (h : T.Within w (clock w d t)) :
    ((P.seq T).seq R).Within (cost P R w) (clock (cost P R w) d t) := by
  have hh := ((P.own_charge.mono (show P.charge ≤ cost P R w by unfold cost; omega)
      (clock_base _ d t)).seq (h.mono (by unfold cost; omega) le_rfl)).seq
    (R.own_charge.mono (by unfold cost; omega) (clock_base _ d t))
  simpa only [cost, clock, Nat.add_mul] using hh

theorem Generates.frame (P : Program G L M) (R : Program G M N) {T : Process Y Y}
    (h : Generates G M M T) : Generates G L N (R.channel.map.comp (T.comp P.channel.map)) := by
  obtain ⟨w, d, v, hw, hv, he⟩ := h
  refine ⟨cost P R w, d, fun k => (P.seq (v k)).seq R, by unfold cost; omega,
    ((Printed.fixed P.net).thenDo hv).thenDo (Printed.fixed R.net), fun k => ?_⟩
  refine ⟨framed_bound P R (he k).1, ?_⟩
  rw [Program.channel_seq, Program.channel_seq]
  exact frame_error P R (he k).2 (FinitePrecision.radius_pos k).le

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
