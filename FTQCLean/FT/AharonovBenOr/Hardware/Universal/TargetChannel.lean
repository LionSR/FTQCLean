/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.TargetSynthesis
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Ancilla

/-!
# Every finite channel admits a timed target implementation

These constants are chosen before the channel, its Kraus presentation
and the accuracy. Empty input and output registers are included.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {I J O X Y Z : Type}

open PolynomialDensity

namespace Target

variable (T : SetUp Q)

local notation "T₁" => alphabet T
local notation "Cell" => Layout.atom Q
local notation "Vacuum" => Layout.nil Q
local notation "Active" => Script.bus Q T.arity

variable (L : Layout Q X) (M : Layout Q Y) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y]

theorem compile_channel (h : T.Valid) :
    ∃ w d : ℕ, 0 < w ∧ ∀ K : KrausFamily X Y, K.IsTP →
      Program.Achieves T₁ L M w d K.map := by
  let : DecidableEq (Wire T.arity Q × (Option (Y × X) → Q)) := inferInstance
  let : Fintype (Wire T.arity Q × (Option (Y × X) → Q)) := inferInstance
  let W := environment T (Y × X)
  let : Nonempty X := ⟨origin T L⟩
  let : Nonempty W.ports.Carrier := ⟨Sum.inr (none : Option (Y × X))⟩
  let := occupied L W
  let := occupied M (L.pair W)
  let C := side M.ports (side L.ports (Ports.of (Option (Y × X))))
  let : Nonempty C.Carrier := ⟨Sum.inr (Sum.inr (none : Option (Y × X)))⟩
  have hs := synthesize T (M.pair (L.pair W)) C h
    (expose M.ports L.ports T.arity (Option (Y × X)))
  let P := enter T L M W
  let R := returnWork T M (L.pair W)
  obtain ⟨w, d, hw, hh⟩ := hs.dilate P R
  refine ⟨w, d, hw, fun K hk => ?_⟩
  obtain ⟨D, ht, he, ⟨i⟩⟩ := Program.bounded_environment K hk
  obtain ⟨j⟩ := environment_code T h L (Y × X)
  have ha : (basisInclusion (inset T L M W))ᴴ * basisInclusion (inset T L M W) = 1 :=
    basisInclusion_isIsometry _
  obtain ⟨U, hu⟩ := Program.realizes_environment P R ha
    ((enter_exact T L M W).line.channel ha)
    (return_channel T M (L.pair W)) D ht (i.trans j)
  rw [← he, ← hu]
  exact hh U

theorem complete (h : T.Valid) : Script.Complete T₁ := by
  refine Script.complete_of_programs ?_ ?_
  · intro A ha
    let B := Script.bus Q A
    let : Nonempty B.ports.Carrier := ha
    let : Nonempty Q.Carrier := ⟨T.blank⟩
    exact ⟨_, Script.pulse_of_line (hold T B) (hold_time T B) (hold_exact T B).line⟩
  intro A B
  exact compile_channel T (Script.bus Q A) (Script.bus Q B) h

end Target

end

end FTQCLean.AharonovBenOr.LevelReduction
