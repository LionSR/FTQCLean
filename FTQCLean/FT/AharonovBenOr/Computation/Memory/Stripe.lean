/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Signal

/-!
# The five-column wiring at the level of individual input pins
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

theorem stripe_pass (x : Q) (g : Op) (h : Fin m → Bool)
    (n : ℕ) (j : stripe n ↪ Fin m) (p : grid g.take (stripe n) → Prop)
    (b : g.give) (s : stripe n) :
    pass h (symbolStripe (G := alphabet x) g n j) p (b, s) ↔
      h (j s) = false ∧ g.need (fun a => p (a, s)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases s with s | s
    · exact ih (leftSlots j) (fun z => p (z.1, .inl z.2)) s
    rfl

theorem line_pass (x : Q) (g : Op) (h : Fin m → Bool) [Nonempty S] (j : S ↪ Fin m)
    (p : grid g.take S → Prop) (b : g.give) (s : S) :
    pass h (lineOf (G := alphabet x) g j) p (b, s) ↔
      h (j s) = false ∧ g.need (fun a => p (a, s)) := by
  let e := stripeOrder S
  have hh := stripe_pass x g h _ (e.symm.toEmbedding.trans j)
    (fun z => p (z.1, e.symm z.2)) b (e s)
  simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply] at hh
  exact hh

variable {p q : Cell → Prop}

theorem Except.and (h : Except n p) (g : Except m q) :
    Except (n + m) (fun i => p i ∧ q i) := by
  obtain ⟨s, hs, hf⟩ := h
  obtain ⟨t, ht, hg⟩ := g
  refine ⟨s ∪ t, (card_union_le _ _).trans (Nat.add_le_add hs ht), ?_⟩
  intro i hi
  exact ⟨hf i (fun h => hi (mem_union_left _ h)), hg i (fun h => hi (mem_union_right _ h))⟩

theorem Except.all (h : ∀ i, p i) : Except n p :=
  ⟨∅, Nat.zero_le _, fun i _ => h i⟩

theorem Except.single (s : Cell) (h : ∀ i, i ≠ s → p i) : Except 1 p :=
  ⟨{s}, by simp, fun i hi => h i fun he => hi (mem_singleton.mpr he)⟩

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
