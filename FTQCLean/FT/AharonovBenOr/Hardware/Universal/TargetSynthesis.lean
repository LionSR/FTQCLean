/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.TimedWord

/-!
# Solovay–Kitaev on the actual target net

Neither the cost per layer nor the word bound needs a finite alphabet.
A requested unitary can use every wire including the spectator ports of
any particular layer.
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

variable (L : Layout Q X) (C : Ports) [Nonempty C] [Nonempty L.ports]
    [Fintype X] [DecidableEq X]

local notation "UX" => Matrix.unitaryGroup X ℂ

open Program SolovayKitaev

theorem builder (h : T.Valid) (e : L.ports ≃ T.arity ⊕ C) :
    Nonempty (Program.Builder T₁ L (letters T L C) (layerCost T L C)) := by
  let : Nonempty X := ⟨origin T L⟩
  apply build_synthesizer (letters_universal T L C h e)
  intro V hv
  rcases hv with rfl | hv
  · obtain ⟨P, hl, _, hc⟩ := word T L C [] (by simp)
    exact ⟨P, hl, by simpa using hc⟩
  obtain ⟨P, hl, _, hc⟩ := letter T L C V hv
  exact ⟨P, hl, hc⟩

theorem synthesize (h : T.Valid) (e : L.ports ≃ T.arity ⊕ C) :
    Program.Synthesis T₁ L := by
  let : Nonempty X := ⟨origin T L⟩
  obtain ⟨B⟩ := builder T L C h e
  exact B.synthesis (layerCost_pos _ _ _)

end Target

end

end FTQCLean.AharonovBenOr.LevelReduction
