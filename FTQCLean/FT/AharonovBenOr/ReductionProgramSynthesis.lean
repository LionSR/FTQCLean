/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ReductionSynthesisLength
import FTQCLean.FT.AharonovBenOr.ReductionUnitaryDiamond

/-!
# Unitary synthesis with explicit clocks and physical channels

The universal set supplies a finite menu of implemented letters.
Each compiled program is a timed net with a uniform space bound.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open PolynomialDensity SolovayKitaev

namespace Program

variable {X Y Z : Type} {L : Layout Q X} {M : Layout Q Y} {N : Layout Q Z}
    {w t a b d : ℕ} {ε δ : ℝ}


theorem Within.mono {P : Program G L M} (h : P.Within w t) (hw : w ≤ a) (ht : t ≤ b) :
    P.Within a b := ⟨h.space.trans hw, h.time.trans ht, h.size.trans ht⟩

variable [Fintype X] [DecidableEq X]

local notation "Mat" => Matrix X X ℂ
local notation "Un" => Matrix.unitaryGroup X ℂ

def Synthesis (G : Alphabet Q) (L : Layout Q X) : Prop :=
  ∃ w d : ℕ, 0 < w ∧ ∀ U : Un, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ P : Program G L L, P.Within w (budget w d ε) ∧
      Diamond (P.channel.map - (KrausFamily.single (U : Mat)).map) ε

theorem Available.synthesis [Nonempty X] {S : Set Un}
    (h : Available G L (insert 1 S)) (hf : S.Finite) (hs : Universal S) :
    Synthesis G L := by
  obtain ⟨w, hw, hl⟩ := h.compile hf
  obtain ⟨K, _, hK⟩ := hs.words
  let d := ⌈skExponentM (Fintype.card X - 1)⌉₊
  refine ⟨w * (⌈K⌉₊ + 1), d, by positivity, fun U ε hp hb => ?_⟩
  obtain ⟨u, z, hu, hz, ha, ht⟩ := hK U (ε / 2) (by positivity) (by linarith)
  obtain ⟨P, hp', hc⟩ := hl u hu
  refine ⟨P, hc.mono (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) ?_, ?_⟩
  · rw [budget, Nat.mul_assoc]
    exact Nat.mul_le_mul_left w (length_le_clock _ hp hb ht)
  have hh := Diamond.of_phase u.prod U hz ha.le
  rw [hp'.unitary_channel]
  exact hh.mono (by linarith)

end Program

end

end FTQCLean.AharonovBenOr.LevelReduction
