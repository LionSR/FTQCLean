/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Gates

/-!
# Source locations in the same alphabet

Every nonempty square instruction of bounded arity can appear.
The source uses only actual gates or single-wire waits. Its peak
wire count equals its number of input symbols.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

namespace Alphabet

def letters (G : Alphabet Q) (b : ℕ) : Alphabet Q where
  Symbol := {g : G.Symbol // 0 < Fintype.card (G.input g) ∧
    Fintype.card (G.input g) ≤ b ∧ Fintype.card (G.input g) = Fintype.card (G.output g)}
  input g := G.input g.val
  output g := G.output g.val
  gate g := G.gate g.val
  complete g := G.complete g.val

theorem letters_bounded (G : Alphabet Q) (b : ℕ) :
    (G.letters b).clocked.Bounded (max 1 b) := by
  apply clocked_bound
  rintro ⟨g, h, hb, he⟩
  change 0 < arity (G.input g) (G.output g) ∧ arity (G.input g) (G.output g) ≤ b
  rw [arity, ← he, max_self]
  exact ⟨h, hb⟩

theorem letters_size (g : (G.letters b).clocked.Symbol) :
    Fintype.card ((G.letters b).clocked.input g) =
      Fintype.card ((G.letters b).clocked.output g) := by
  rcases g with _ | g
  · rfl
  exact g.property.2.2

theorem letters_width (u : Net (G.letters b).clocked J A B) :
    u.space = Fintype.card A ∧ Fintype.card B = Fintype.card A := by
  induction u with
  | gate _ g =>
    rw [Net.space, ← letters_size g, max_self]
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

theorem letters_ports (u : Net (G.letters b).clocked J A B) :
    Nonempty A ∧ Nonempty B := by
  have hp : 0 < u.space := by
    induction u with
    | gate _ g => exact (letters_bounded G b g).1
    | thenDo u v hu _ => exact hu.trans_le (le_max_left _ v.space)
    | both u v hu _ => exact Nat.add_pos_left hu v.space
    | wires u i o hu => exact hu
  obtain ⟨he, hf⟩ := letters_width u
  rw [he] at hp
  exact ⟨Fintype.card_pos_iff.mp hp, Fintype.card_pos_iff.mp (hf.symm ▸ hp)⟩

end Alphabet

end

end FTQCLean.AharonovBenOr.LevelReduction
