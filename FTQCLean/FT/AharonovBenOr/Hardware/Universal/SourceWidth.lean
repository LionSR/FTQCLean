/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Alphabet

/-!
# Counting input width for a circuit over a unitary alphabet

A location in the source holds either a letter of the given set or
an explicit one-wire wait. All such locations preserve live width.
Mixed circuits with extra blank wires use the workspace version.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

namespace Target

variable {W : SetUp Q}

def sourceLetter (W : SetUp Q) : Option W.letters → Instruction W
  | none => .wait
  | some u => .apply u

def source (W : SetUp Q) : Alphabet Q where
  Symbol := Option W.letters
  input g := (sourceLetter W g).input
  output g := (sourceLetter W g).output
  gate g := (sourceLetter W g).operation
  complete g := (sourceLetter W g).tp

theorem source_bounded (h : W.Valid) : (source W).Bounded (Fintype.card W.arity) := by
  let : Nontrivial W.arity := h.fan_in
  have hp : 0 < Fintype.card W.arity := Fintype.card_pos
  intro g
  rcases g with _ | u
  · change 0 < arity one one ∧ arity one one ≤ _
    rw [show arity one one = 1 by decide]
    exact ⟨Nat.one_pos, hp⟩
  change 0 < arity W.arity W.arity ∧ arity W.arity W.arity ≤ _
  rw [arity, max_self]
  exact ⟨hp, le_rfl⟩

theorem source_fixed (W : SetUp Q) (g : (source W).Symbol) :
    (source W).output g = (source W).input g := by
  cases g <;> rfl

theorem source_width (u : Net (source W) J A B) :
    u.space = Fintype.card A ∧ Fintype.card B = Fintype.card A := by
  induction u with
  | gate _ g =>
    rw [Net.space, source_fixed W g, max_self]
    exact ⟨rfl, rfl⟩
  | thenDo u v hu hv =>
    rw [Net.space, hu.1, hv.1, hv.2, hu.2, max_self]
    exact ⟨rfl, rfl⟩
  | @both A B C D u v hu hv =>
    have he (A B : Ports) : Fintype.card (side A B) = Fintype.card A + Fintype.card B :=
      Fintype.card_sum
    rw [Net.space, hu.1, hv.1, he, he, hu.2, hv.2]
    exact ⟨rfl, rfl⟩
  | wires u i o hu =>
    rw [Net.space, Fintype.card_congr i, Fintype.card_congr o]
    exact hu

theorem source_ports (h : W.Valid) (u : Net (source W) J A B) :
    Nonempty A ∧ Nonempty B := by
  have hp : 0 < u.space := by
    induction u with
    | gate _ g => exact (source_bounded h g).1
    | thenDo u v hu _ => exact hu.trans_le (le_max_left _ v.space)
    | both u v hu _ => exact Nat.add_pos_left hu v.space
    | wires u i o hu => exact hu
  obtain ⟨he, hf⟩ := source_width u
  rw [he] at hp
  exact ⟨Fintype.card_pos_iff.mp hp, Fintype.card_pos_iff.mp (hf.symm ▸ hp)⟩

end Target

end

end FTQCLean.AharonovBenOr.LevelReduction
