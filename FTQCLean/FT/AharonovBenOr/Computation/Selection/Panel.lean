/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Pins

/-!
# An executed panel with real raw input and output pins
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

/-- A fixed physical circuit. Every input pin receives an unencoded
copy from a named source port. -/
structure Panel (H : Alphabet Q) (A B : Ports) where
  pins : Ports
  outputs : Ports
  names : Ports
  rows : Rows H names pins outputs
  source : pins → A
  read : Wire outputs Q → Wire B Q

namespace Panel

variable (z : Panel H A B) [Fintype O] [DecidableEq O] (b : Wire A Q)
    (f : Wire B Q → O) (ideal : O → ℝ) (μ ε : ℝ)

def Gives : Prop :=
  z.rows.Accurate (b ∘ z.source) (f ∘ z.read) ideal μ ε ∧
  z.rows.net.LocalOutput (b ∘ z.source) (f ∘ z.read) ideal μ ε

structure Fits (inPins outPins space time size : ℕ) : Prop where
  once : z.rows.net.events.Nodup
  timed : z.rows.net.Timed
  input : Fintype.card z.pins ≤ inPins
  output : Fintype.card z.outputs ≤ outPins
  width : z.rows.net.space ≤ space
  ticks : z.rows.net.ticks ≤ time
  volume : z.rows.net.events.length ≤ size

end Panel

theorem occupied [Nonempty S] [Nonempty A] (r : ℕ) : Nonempty (region S r A).Carrier := by
  apply Fintype.card_pos_iff.mp
  rw [Entrance.region_count]
  exact Nat.mul_pos Fintype.card_pos (pow_pos Fintype.card_pos _)

theorem no_pins (S : Ports) (r : ℕ) : Fintype.card (region S r start) = 0 := by
  let _ := region_empty S start r ⟨fun i => Empty.elim i⟩
  exact Fintype.card_eq_zero

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
