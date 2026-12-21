/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.UniversalTimedWord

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

theorem synthesize (h : T.Valid) (e : L.ports ≃ T.arity ⊕ C) :
    Program.Synthesis T₁ L := by
  let : Nonempty X := ⟨origin T L⟩
  obtain ⟨K, _, hK⟩ := (letters_universal T L C h e).words
  let w := layerCost T L C
  have hw : 0 < w := layerCost_pos _ _ _
  let d := ⌈skExponentM (Fintype.card X - 1)⌉₊
  refine ⟨w * (⌈K⌉₊ + 1), d, by positivity, fun U ε hp hb => ?_⟩
  obtain ⟨u, z, hu, hz, ha, ht⟩ := hK U (ε / 2) (by positivity) (by linarith)
  obtain ⟨P, hl, _, hc⟩ := word T L C u hu
  refine ⟨P, hc.mono (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) ?_, ?_⟩
  · rw [budget, Nat.mul_assoc]
    exact Nat.mul_le_mul_left w (length_le_clock _ hp hb ht)
  have hh := Diamond.of_phase u.prod U hz ha.le
  rw [hl.unitary_channel]
  exact hh.mono (by linarith)

end Target

end

end FTQCLean.AharonovBenOr.LevelReduction
