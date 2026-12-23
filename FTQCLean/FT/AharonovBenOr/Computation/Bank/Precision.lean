/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Width

/-!
# One approximation per source symbol before the input is chosen
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Launch

open Selector PhysicalClock SupportedChannel

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

def multiple (k : ℕ) := 3 * k + 1

def volume (k n : ℕ) := n * multiple k

def perGate (k n : ℕ) (ε : ℝ) := Entrance.tolerance (volume k n) (min ε 1)

def duration (k w d n : ℕ) (ε : ℝ) := Entrance.period w d (volume k n) (min ε 1)

def count (k w d n : ℕ) (ε : ℝ) := Entrance.factor w d (volume k n) (min ε 1)

def scale (k w d n : ℕ) (ε : ℝ) := Entrance.scale w d (volume k n) (min ε 1)

theorem perGate_pos (k n : ℕ) (he : 0 < ε) : 0 < perGate k n ε :=
  Entrance.tolerance_pos _ (lt_min he zero_lt_one)

theorem perGate_error (hv : s ≤ volume k n) (he : 0 < ε) :
    (↑s : ℝ) * perGate k n ε ≤ ε :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) (perGate_pos _ _ he).le).trans
    ((Entrance.tolerance_error _ (lt_min he zero_lt_one)).trans (min_le_left _ _))

theorem get_library (h : Script.Library G H w d) (k n : ℕ) (he : 0 < ε) :
    ∃ L : Implementation G H (count k w d n ε),
      L.Fits (duration k w d n ε) w ∧ L.Approximates (perGate k n ε) :=
  h _ (perGate_pos _ _ he) (Entrance.tolerance_one _ _)

variable [Fintype J] [Nonempty A] {u : Net G J A B}

theorem selected_size (hg : G.Bounded k) (hn : u.Numbered) (x : Q) (b : Wire A Q) :
    (chosenRun (first G J x A) x b (rest x u)).events.length ≤ volume k u.events.length :=
  (program_once x u hn.once).length_le_card.trans
    ((Nat.le_add_right _ _).trans (labels_volume u hg hn))

end Launch

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
