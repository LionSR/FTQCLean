/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.MatchedSchedule
import FTQCLean.FT.AharonovBenOr.Computation.Run.TimedLocal

/-!
# Charging each terminal block to the finite fan-in of its source
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open PhysicalClock

variable {ε : ℝ} {p : ℕ} {W : Target.SetUp Q}

def maxPorts (W : Target.SetUp Q) : ℕ := Fintype.card W.arity + 1

theorem ports_bound (g : (Target.alphabet W).clocked.Symbol) :
    max (Fintype.card ((Target.alphabet W).clocked.input g))
        (Fintype.card ((Target.alphabet W).clocked.output g)) ≤ maxPorts W := by
  have h : 1 ≤ maxPorts W := Nat.succ_pos _
  have ha : Fintype.card W.arity ≤ maxPorts W := Nat.le_succ _
  rcases g with _ | (_ | _ | _ | _)
  · exact max_le (by exact h) (by exact h)
  · exact max_le ha ha
  · exact max_le (by exact h) (by exact h)
  · exact max_le (Nat.zero_le _) (by exact h)
  exact max_le (by exact h) (Nat.zero_le _)

theorem native_space (u : Net (Target.alphabet W).clocked J A B) :
    u.space ≤ maxPorts W * u.events.length := by
  induction u with
  | gate _ g => rw [Net.space, Net.events, List.length_singleton, mul_one]; exact ports_bound g
  | thenDo _ _ ha hb =>
    rw [Net.events, List.length_append, Net.space, Nat.mul_add]
    exact max_le (ha.trans (Nat.le_add_right _ _)) (hb.trans (Nat.le_add_left _ _))
  | both _ _ ha hb =>
    rw [Net.events, List.length_append, Net.space, Nat.mul_add]
    exact Nat.add_le_add ha hb
  | wires _ _ _ hu => exact hu

theorem native_volume (u : Net (Target.alphabet W).clocked J A B) (ε : ℝ) :
    Release.volume u ≤ u.events.length * Entrance.scale (maxPorts W) 0 u.events.length ε := by
  have hu := u.output_space.trans (native_space u)
  have hp : maxPorts W + 1 ≤ Entrance.price (maxPorts W) := by unfold Entrance.price; omega
  refine le_trans ?_ (Nat.mul_le_mul_left u.events.length
    (hp.trans (Entrance.price_scale _ _ _ _)))
  rw [Release.volume, Nat.mul_add, Nat.mul_one, Nat.mul_comm u.events.length]
  omega

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
