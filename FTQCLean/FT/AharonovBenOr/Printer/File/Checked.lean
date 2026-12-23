/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Translation
import FTQCLean.FT.AharonovBenOr.Printer.File.Schedule
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ReplayClock

/-!
# The physical program prints the scheduled hardware graph

Scheduling admits only the certified synchronous regroupings. In
particular each predecessor edge and every tick number is checked.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable {W : Alphabet U}
    (a : Adapter Q (words X T)) (g : Adapter T (words Y U))
    (R : Bank (a.gates G) K w d)
    (P : Book K S m) (D L' : Reader K S m)
    (Z : Implementation (g.gates K) W t)


def hardwareOrder (X S Y : Ports) (r : ℕ) (A : Ports) :=
  blocksOf Y (regionOrder S r (blocksOf X (position A)))

theorem hardware_order (X S Y : Ports) (r : ℕ) (A : Ports) :
    Numbering (A := grid (region S r (grid A X)) Y) (hardwareOrder X S Y r A) :=
  (((natural_order A).blocks X).region S r).blocks Y

variable [Nonempty S] [Nonempty A] [Nonempty B] [Nonempty X]

def protectedNet (c : ℕ) (u : Net G J A B) (k : ℕ) :=
  Entrance.physical P D L' (rounds c k u.events.length) (translated a R c u k)

theorem shield_file (c : ℕ) (u : Net G J A B) (k : ℕ) :
    Spells (protectedNet a R P D L' c u k)
      (regionOrder S (rounds c k u.events.length) (blocksOf X (position A)))
      (regionOrder S (rounds c k u.events.length) (blocksOf X (position B)))
      (shield a R P D L' c (query u k)) := by
  have he := protect_file P D L' (enter_file a R c u k) (rounds c k u.events.length)
  rw [grid_card, grid_card] at he
  have hc : shield a R P D L' c (query u k) =
      protect P D L' (rounds c k u.events.length)
        (Fintype.card A * Fintype.card X) (Fintype.card B * Fintype.card X)
        (enter a R c (query u k)) := by
    change protect P D L' (rounds c k (count (encode u)))
      (Fintype.card A * Fintype.card X) (Fintype.card B * Fintype.card X)
      (enter a R c (query u k)) = _
    rw [count_encode]
  rw [hc]
  exact he

theorem scheduled_file (c : ℕ) (u : Net G J A B) (k : ℕ)
    (z : Z.Schedule (g.expand (protectedNet a R P D L' c u k)) true) :
    Scheduled z.rows
      (hardwareOrder X S Y (rounds c k u.events.length) A)
      (hardwareOrder X S Y (rounds c k u.events.length) B)
      (printHardware a g R P D L' Z c (query u k)) :=
  ⟨_, expand_file Z (digit_file g (shield_file a R P D L' c u k)), z.orders⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
