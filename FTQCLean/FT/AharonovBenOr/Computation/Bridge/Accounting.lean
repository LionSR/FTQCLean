/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Source

/-!
# Counting the protected program against the unexpanded source
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Transit

open Selector PhysicalClock SupportedChannel

open Seam

variable {c : Code Q S} {v : Script H S S} {P : Book G S m} {R : Reader G S m}
    {E : Ports}

open Target

variable {W : SetUp Q} {Y : Alphabet T} {ε μ : ℝ} {g : Adapter Q (words E T)}
    {a : Adapter T (words X Q)} {Z : Installation W S H}
    {h : Definition20 (alphabet W) W S q ℓ}

open Launch

variable {D : Backend Z g Y} {V : Alphabet T} {u : Net V J A B}

def inputPrice (X E : Ports) := Fintype.card X * 5 * Fintype.card E

def outputPrice (X E : Ports) := Fintype.card X * Fintype.card E

def spacePrice (D : Backend Z g Y) (X : Ports) :=
  Fintype.card X * ((Fintype.card Q + (5 + (1 + Fintype.card Q))) * (Fintype.card E * D.width))

def eventPrice (D : Backend Z g Y) (k : ℕ) := (multiple k + k * 6) * D.slots

def Priced (D : Backend Z g Y) (X : Ports) (k M : ℕ) (u : Net V J A B) (z : Seam.Panel Y A B) :=
  z.Fits (Fintype.card A * (inputPrice X E * M ^ 5))
    (Fintype.card B * (outputPrice X E * M ^ 5))
    (u.space * (spacePrice D X * M ^ 5)) (u.ticks * ((4 * D.ticks) * M ^ 5))
    (u.events.length * (eventPrice D k * M ^ 5))

variable [Nonempty A] [Nonempty X] [Fintype J] {z : Seam.Panel Y A B}
    {L : Implementation (symbols (a.gates V) W.blank) (alphabet W).clocked
      (count k w d (a.expand u).events.length ε)}

theorem priced (hg : (a.gates V).Bounded k) (hn : u.Numbered)
    (hs : L.Fits (duration k w d (a.expand u).events.length ε) w)
    (hz : Costed D r (L.expand (first (a.gates V) J W.blank (grid A X)))
      (L.expand (rest W.blank (a.expand u))) z) :
    Priced D X k (multiplier Z k w d (a.expand u).events.length r ε) u z := by
  let v := a.expand u
  have hi := columns_bound Z k w d v.events.length r ε
  have hl := compiled_bank Z hs (grid A X) J r
  have hm := multiplier_pos Z k w d v.events.length r ε
  refine ⟨hz.once, hz.timed, hz.input.trans ?_, hz.output.trans ?_,
    hz.width.trans ?_, hz.ticks.trans ?_, hz.volume.trans ?_⟩
  · have hh := Nat.mul_le_mul_right (Fintype.card E) (raw_bound hi hl hm (Fintype.card (grid A X)))
    refine hh.trans ?_
    unfold inputPrice
    rw [grid_card]
    exact le_of_eq (by ring)
  · have hh := Nat.mul_le_mul_left (Fintype.card (grid B X)) (hi.trans (power_five _))
    refine (Nat.mul_le_mul_right (Fintype.card E) hh).trans ?_
    unfold outputPrice
    rw [grid_card]
    exact le_of_eq (by ring)
  · refine (width_bound (compiled_space Z hs r v) (Entrance.input_space v) hi hl hm _).trans ?_
    unfold spacePrice
    rw [show v.space = _ from a.space u]
    exact le_of_eq (by ring)
  · have hh := time_bound (compiled_ticks Z hs r v) v.ticks_pos hm D.ticks
    rw [show v.ticks = _ from a.ticks u] at hh
    exact hh
  have hh := volume_bound (compiled_volume Z (translated_size hg (numbered a hn) w d ε) r)
    ((Entrance.input_space v).trans (bounded_space hg v)) hi hl hm D.slots
  rw [← show v.events = _ from a.events u]
  exact hh

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
