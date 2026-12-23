/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.Library
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Charge
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerBudget

/-!
# The translated volume includes the input and output labels
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target PhysicalClock Entrance

variable {W : SetUp Q} {ε δ μ η : ℝ}

variable {u : Net K J A B} {y : Net (alphabet W).clocked I A B}

structure PriceBound (u : Net K J A B) (y : Net (alphabet W).clocked I A B)
    (w d : ℕ) (ε : ℝ) : Prop where
  space : y.space ≤ u.space * scale w d u.events.length (min ε 1)
  time : y.ticks ≤ u.ticks * scale w d u.events.length (min ε 1)
  size : y.events.length ≤ u.events.length * scale w d u.events.length (min ε 1)

theorem price_own (u : Net (alphabet W).clocked J A B) (ε : ℝ) :
    PriceBound u (canonical u) 0 0 ε := by
  refine ⟨?_, ?_, ?_⟩
  · rw [canonical_space]
    exact flat_bound _ _ _ _ _
  · rw [canonical_ticks]
    exact flat_bound _ _ _ _ _
  rw [canonical_length]
  exact flat_bound _ _ _ _ _

theorem price_translation [Fintype I] (h : Translation u y w d (min ε 1)) :
    PriceBound u y w d ε := by
  refine ⟨h.space.trans (Nat.mul_le_mul_left _ (width_scale _ _ _ _)),
    h.time.le.trans (Nat.mul_le_mul_left _ (period_scale _ _ _ _)), ?_⟩
  exact (Nat.le_mul_of_pos_left _ (show 0 < 7 by decide)).trans (scale_bound h.size)

def registerPrice (W : SetUp Q) (w : ℕ) := (1 + 2 * maxPorts W) * price w

theorem register_scale (W : SetUp Q) (w d n : ℕ) (ε : ℝ) :
    (1 + 2 * maxPorts W) * scale w d n ε ≤ scale (registerPrice W w) d n ε := by
  unfold scale
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  change registerPrice W w ≤ price (registerPrice W w)
  unfold price
  omega

theorem PriceBound.volume_bound (h : PriceBound u y w d ε) :
    volume y ≤ u.events.length * scale (registerPrice W w) d u.events.length (min ε 1) := by
  have hs := (input_space y).trans (native_space y)
  have ho := y.output_space.trans (native_space y)
  let a := 1 + 2 * maxPorts W
  calc
    _ ≤ a * y.events.length := by
      rw [volume, show a = 1 + 2 * maxPorts W from rfl, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      omega
    _ ≤ a * (u.events.length * scale w d u.events.length (min ε 1)) :=
      Nat.mul_le_mul_left a h.size
    _ ≤ _ := by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ (register_scale _ _ _ _ _)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
