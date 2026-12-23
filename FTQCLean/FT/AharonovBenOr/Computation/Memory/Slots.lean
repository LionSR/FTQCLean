/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Stripe

/-!
# A shared occurrence ledger for three ticks of a repetition rectangle
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

abbrev Slots (A : Ports) := grid A Cell ⊕ grid A Cell ⊕ Cell

theorem slot_count (g : Op) : Fintype.card (Slots g.take) ≤ Fintype.card (Fin 55) := by
  cases g <;> decide

def assign (g : Op) : Slots g.take ↪ Fin 55 :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (slot_count g))

def first (e : Slots A ↪ Fin m) : grid A Cell ↪ Fin m :=
  ⟨fun i => e (.inl i), fun _ _ h => Sum.inl.inj (e.injective h)⟩

def second (e : Slots A ↪ Fin m) : grid A Cell ↪ Fin m :=
  ⟨fun i => e (.inr (.inl i)), fun _ _ h => Sum.inl.inj (Sum.inr.inj (e.injective h))⟩

def third (e : Slots A ↪ Fin m) : Cell ↪ Fin m :=
  ⟨fun i => e (.inr (.inr i)), fun _ _ h => Sum.inr.inj (Sum.inr.inj (e.injective h))⟩

theorem exceptions {h : Fin m → Bool} (hh : tally h ≤ 1) (e : Slots A ↪ Fin m)
    (f : Slots A → Cell) : Except 1 (fun i => ∀ j, f j = i → h (e j) = false) := by
  by_cases hn : ∀ j, h (e j) = false
  · exact Except.all fun _ j _ => hn j
  push Not at hn
  obtain ⟨j, hj⟩ := hn
  apply Except.single (f j)
  intro k hk l hl
  by_contra hb
  rw [tally_eq_filter_card] at hh
  have he := Finset.card_le_one.mp hh
    (e l) (mem_filter.mpr ⟨mem_univ _, Bool.eq_true_of_not_eq_false hb⟩)
    (e j) (mem_filter.mpr ⟨mem_univ _, Bool.eq_true_of_not_eq_false hj⟩)
  exact hk (hl.symm.trans (congrArg f (e.injective he)))

theorem clean_columns {h : Fin m → Bool} (hh : tally h ≤ 1) (e : Slots A ↪ Fin m) :
    Except 1 (fun i => ∀ a, h (first e (a, i)) = false) ∧
    Except 1 (fun j => h (third e j) = false ∧ ∀ a, h (second e (a, j)) = false) := by
  have he := exceptions hh e (Sum.elim Prod.snd (Sum.elim Prod.snd id))
  exact ⟨he.weaken (fun i hi a => hi (.inl (a, i)) rfl) le_rfl,
    he.weaken (fun j hj => ⟨hj (.inr (.inr j)) rfl,
      fun a => hj (.inr (.inl (a, j))) rfl⟩) le_rfl⟩

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
