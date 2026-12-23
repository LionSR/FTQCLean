/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Program.Frame
import FTQCLean.FT.AharonovBenOr.Network.Channel.Distances

/-!
# Compiling through a fixed unitary dilation

The dilation is used at zero physical error to synthesize the
source. The fault-tolerant compiler subsequently protects every
one of the resulting preparation, trace and work locations.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
namespace Program

variable {X Y Z : Type} {L : Layout Q X} {M : Layout Q Y} {N : Layout Q Z}
    {w t a b d : ℕ} {ε δ : ℝ}
variable [Fintype X] [Fintype Y] [Fintype Z]


variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

local notation "Un" => Matrix.unitaryGroup Y ℂ
local notation "Mat" => Matrix Y Y ℂ

def Achieves (G : Alphabet Q) (L : Layout Q X) (N : Layout Q Z)
    (w d : ℕ) (T : Process X Z) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ P : Program G L N, P.Within w (budget w d ε) ∧
    Diamond (P.channel.map - T) ε

theorem Achieves.mono {T : Process X Z} (h : Achieves G L N w d T) (hw : w ≤ a)
    (hd : d ≤ b) : Achieves G L N a b T := by
  intro ε hp hb
  obtain ⟨P, he, hu⟩ := h ε hp hb
  exact ⟨P, he.mono hw (budget_mono hw hd hp le_rfl), hu⟩

theorem achieves_self (P : Program G L N) : Achieves G L N P.charge 0 P.channel.map :=
  fun _ hp _ => ⟨P, P.own_charge.mono le_rfl (budget_base _ _ _), (Diamond.refl _).mono hp.le⟩

def realizes (P : Program G L M) (R : Program G M N) (U : Un) : Process X Z :=
  R.channel.map.comp ((KrausFamily.single (U : Mat)).map.comp P.channel.map)

theorem Synthesis.dilate (h : Synthesis G M) (P : Program G L M) (R : Program G M N) :
    ∃ w d : ℕ, 0 < w ∧ ∀ U : Un, Achieves G L N w d (realizes P R U) := by
  obtain ⟨w, d, hw, hv⟩ := h
  refine ⟨cost P R w, d, by unfold cost; omega, fun U ε hp hb => ?_⟩
  obtain ⟨T, ht, hs⟩ := hv U ε hp hb
  refine ⟨(P.seq T).seq R, ht.frame P R, ?_⟩
  rw [channel_seq, channel_seq, realizes]
  exact frame_error P R hs hp.le

theorem Synthesis.reduce (h : Synthesis G M) (P : Program G L M) (R : Program G M L)
    (he : ∀ V : Matrix.unitaryGroup X ℂ, ∃ U : Un, realizes P R U =
      (KrausFamily.single (V : Matrix X X ℂ)).map) : Synthesis G L := by
  obtain ⟨w, d, hw, hh⟩ := h.dilate P R
  refine ⟨w, d, hw, fun V => ?_⟩
  obtain ⟨U, hu⟩ := he V
  rw [← hu]
  exact hh U

end Program

end

end FTQCLean.AharonovBenOr.LevelReduction
