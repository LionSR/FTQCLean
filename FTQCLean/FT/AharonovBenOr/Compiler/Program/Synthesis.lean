/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Program.TimedAccuracy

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

theorem Builder.synthesis [Nonempty X] {S : Set Un} (B : Builder G L S w)
    (hw : 0 < w) : Synthesis G L := by
  refine ⟨w * B.charge, B.degree, Nat.mul_pos hw B.charge_pos, fun U ε hp _ => ?_⟩
  obtain ⟨p, hk, hv⟩ := B.valid U ε
  obtain ⟨hc, he⟩ := B.correct hp hk hv
  exact ⟨B.compile p, hc.mono (Nat.le_mul_of_pos_right _ B.charge_pos) le_rfl, he⟩

theorem Available.builder [Nonempty X] {S : Set Un}
    (h : Available G L (insert 1 S)) (hf : S.Finite) (hs : Universal S) :
    ∃ w : ℕ, 0 < w ∧ Nonempty (Builder G L S w) := by
  obtain ⟨w, hw, hl⟩ := h.bounded (hf.insert 1)
  exact ⟨w, hw, build_synthesizer hs hl⟩

theorem Available.synthesis [Nonempty X] {S : Set Un}
    (h : Available G L (insert 1 S)) (hf : S.Finite) (hs : Universal S) :
    Synthesis G L := by
  obtain ⟨w, hw, ⟨B⟩⟩ := h.builder hf hs
  exact B.synthesis hw

end Program

end

end FTQCLean.AharonovBenOr.LevelReduction
