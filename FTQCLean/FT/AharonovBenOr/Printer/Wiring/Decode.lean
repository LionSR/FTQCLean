/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Panels
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Route
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Parallel

/-!
# A deterministic file reader reconstructs every certified network
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable {u : Net G J A B} {x : A → ℕ} {y : B → ℕ} {p : Wiring G}

theorem Spells.parses {l : List (Token G.Symbol)} (h : Spells u x y l) :
    ∃ p : Wiring G, p.Parses l ∧ Describes u x y p := by
  induction h with
  | gate j g => exact ⟨Wiring.gate g, fun _ => rfl, gate_description j g⟩
  | seq _ _ a b =>
    obtain ⟨p, hp, hu⟩ := a
    obtain ⟨q, hq, hv⟩ := b
    exact ⟨_, hp.seq hq, hu.seq hv⟩
  | par h _ a b =>
    obtain ⟨p, hp, hu⟩ := a
    obtain ⟨q, hq, hv⟩ := b
    exact ⟨_, hp.par hq, hu.par hv h.numbered.2⟩
  | wires _ i o a =>
    obtain ⟨p, hp, hu⟩ := a
    exact ⟨p, hp, hu.wires i o⟩
  | numbers h i o a =>
    obtain ⟨p, hp, hu⟩ := a
    exact ⟨_, hp.route _ _, hu.route h.numbered.1 i o⟩
  | @tiles I J X A B C D _ u v x y l z i o h g hz _ _ a =>
    obtain ⟨p, hp, hu⟩ := a
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
      (Fintype.card_pos (α := X)).ne'
    refine ⟨p.copies n, ?_, hu.tiles h.numbered.2 g hz hn⟩
    rw [hn]
    exact hp.copies n

theorem decode_unique {l : List (Token G.Symbol)} (h : Spells u x y l) (hl : p.Parses l) :
    Describes u x y p := by
  obtain ⟨p', hp, hu⟩ := h.parses
  rwa [hl.unique hp]

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
