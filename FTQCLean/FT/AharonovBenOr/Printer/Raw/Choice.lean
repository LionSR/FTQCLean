/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Index
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Addressed
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Decode

/-!
# The expanded first clock uses the selected digit for every input copy
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

open InputMap Entrance

variable [Nonempty X] {u : Net G I B B} {v : Net G J C D} {x : B → ℕ}
    (Z : Implementation (alphabet G) H m) (π : X → B → Q → Q)

def addressedFile (u : Net G I B B) (hx : Numbering (A := B) x) (j : X) :=
  expandFile Z (specify (u.primeInputs (some (π j))) hx hx)

structure Tags (X : Ports) [Nonempty X] (z : A → ℕ) (f : A → X) (a k : ℕ) : Prop where
  columns : 0 < a
  copies : 0 < k
  width : Fintype.card A = a * (Fintype.card X * k)
  digit : ∀ i, portAt X (z i / k) = f i

variable {z : A → ℕ} {f : A → X} {a k : ℕ}

theorem Tags.more [Nonempty S] (h : Tags X z f a k) :
    Tags X (blocksOf S z) (fun i => f i.1) a (k * Fintype.card S) := by
  refine ⟨h.columns, Nat.mul_pos h.copies Fintype.card_pos, ?_, ?_⟩
  · rw [grid_card, h.width, mul_assoc, mul_assoc]
  intro i
  rw [Nat.mul_comm k, ← Nat.div_div_eq_div_mul, blocksOf, productOrder,
    Nat.add_comm, Nat.add_mul_div_right _ _ Fintype.card_pos,
    Nat.div_eq_of_lt ((natural_order S).lt _), zero_add, h.digit]

theorem Tiling.choices {i : C → A × B} {o : D → A × B}
    (g : Tiling u A univ v i o) (hx : Numbering (A := B) x) (ht : Z.Fits t w)
    (hz : Numbering (A := A) z) (hf : Tags X z f a k) :
    let P := addressedInput (fun j => π (f j)) i
    ∃ p : Wiring H, p.Parses (registerFile (addressedFile Z π u hx) a k) ∧
      Describes (Z.expand (v.primeInputs P))
        (productOrder (A := A) (B := B) z x ∘ i)
        (productOrder (A := A) (B := B) z x ∘ o) p := by
  intro P
  have hh (j : X) := (expand_file Z (specified (u.primeInputs (some (π j))) hx hx)).parses
  choose R hp hd using hh
  have htick (j : X) : (R j).ticks = u.ticks * t := by
    rw [(hd j).ticks, ht.ticks_expand, Net.prime_ticks]
  obtain ⟨p, hp, hb⟩ := register_parses hp (fun j => (hd j).inputs)
    (fun j => (hd j).outputs) htick hf.columns hf.copies
  rw [← hf.width] at hb
  refine ⟨p, hp, g.addressed Z _ ?_ hx hz ht hb⟩
  intro j
  rw [hf.digit]
  exact hd _

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
