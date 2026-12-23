/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Control

/-!
# All five resource bounds for an arbitrary timed source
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

open Seam Target

variable (Z : Installation W S H) {u : Net G J A B}

def widthPrice := (Fintype.card Q + (5 + (1 + Fintype.card Q))) * Z.device.width
def timePrice := 4 * Z.device.ticks
def sizePrice (k : ℕ) := (multiple k + k * 6) * Z.device.slots

def Priced (k M : ℕ) (u : Net G J A B) (z : Seam.Panel H A B) :=
  z.Fits (Fintype.card A * (5 * M ^ 5)) (Fintype.card B * (1 * M ^ 5))
    (u.space * (widthPrice Z * M ^ 5)) (u.ticks * (timePrice Z * M ^ 5))
    (u.events.length * (sizePrice Z k * M ^ 5))

variable [Nonempty A] [Fintype J] {L : Implementation (symbols G W.blank) (alphabet W).clocked
    (count k w d u.events.length ε)} {z : Seam.Panel H A B}

theorem priced (hg : G.Bounded k) (hn : u.Numbered)
    (hs : L.Fits (duration k w d u.events.length ε) w)
    (hz : Z.Cost r (L.expand (first G J W.blank A)) (L.expand (rest W.blank u)) z) :
    Priced Z k (multiplier Z k w d u.events.length r ε) u z := by
  have hi := columns_bound Z k w d u.events.length r ε
  have hl := compiled_bank Z hs A J r
  have hm := multiplier_pos Z k w d u.events.length r ε
  refine ⟨hz.once, hz.timed, hz.input.trans (raw_bound hi hl hm _),
    hz.output.trans ?_, hz.width.trans ?_, hz.ticks.trans ?_, hz.volume.trans ?_⟩
  · rw [one_mul]
    exact Nat.mul_le_mul_left _ (hi.trans (power_five _))
  · exact width_bound (compiled_space Z hs r u) (Entrance.input_space u) hi hl hm _
  · exact time_bound (compiled_ticks Z hs r u) u.ticks_pos hm _
  exact volume_bound (compiled_volume Z (translated_size hg hn w d ε) r)
    ((Entrance.input_space u).trans (bounded_space hg u)) hi hl hm _

end Launch

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
