/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Pins

/-!
# Splitting the predecessor graph at a tick boundary
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

theorem record_bounds (u : Net G J A B) (t : ℕ) (z : A → Tip G J E) (p : Node G J E)
    (hp : p ∈ (diagram u t z).2) : t ≤ p.1 ∧ p.1 < t + u.ticks := by
  induction u generalizing t with
  | gate =>
    rw [diagram, Multiset.mem_singleton] at hp
    subst p
    exact ⟨le_rfl, Nat.lt_succ_self _⟩
  | thenDo u v hu hv =>
    rw [diagram, Multiset.mem_add] at hp
    rw [Net.ticks]
    rcases hp with a | b
    · have h := hu t z a
      omega
    have h := hv (t + u.ticks) (diagram u t z).1 b
    omega
  | both u v hu hv =>
    rw [diagram, Multiset.mem_add] at hp
    rw [Net.ticks]
    rcases hp with a | b
    · have h := hu t (fun i => z (.inl i)) a
      omega
    have h := hv t (fun i => z (.inr i)) b
    omega
  | wires u i o hu => exact hu t _ hp

theorem front_tick (u : Net G J A B) (v : Net G J B C) (hu : u.ticks = 1)
    (t : ℕ) (z : A → Tip G J E) :
    (diagram (u.thenDo v) t z).2.filter (fun p => p.1 = t) = (diagram u t z).2 := by
  rw [diagram, Multiset.filter_add]
  have first : (diagram u t z).2.filter (fun p => p.1 = t) = (diagram u t z).2 := by
    apply Multiset.filter_eq_self.mpr
    intro p hp
    have h := record_bounds u t z p hp
    omega
  rw [first, Multiset.filter_eq_nil.mpr, add_zero]
  intro p hp
  have h := record_bounds v _ _ p hp
  omega

theorem matching_boundaries {P : Type} {a : A → P} {b : B → P}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hr : Set.range a = Set.range b) : ∃ i : A ≃ B, ∀ j, a j = b (i j) := by
  choose f hf using fun j => show a j ∈ Set.range b from hr ▸ Set.mem_range_self (f := a) j
  have hi : Function.Injective f := by
    intro j k e
    exact ha ((hf j).symm.trans ((congrArg b e).trans (hf k)))
  have hs : Function.Surjective f := by
    intro j
    obtain ⟨i, h⟩ : b j ∈ Set.range a := hr.symm ▸ Set.mem_range_self (f := b) j
    exact ⟨i, hb ((hf i).trans h)⟩
  exact ⟨Equiv.ofBijective f ⟨hi, hs⟩, fun j => (hf j).symm⟩

theorem middle_order {u : Net G J A B} {v : Net G J C D}
    (hu : u.ticks = 1) (hv : v.ticks = 1)
    (hn : u.events.Nodup) (hm : v.events.Nodup) {z : A → Tip G J E} {w : C → Tip G J E}
    (he : (diagram u t z).2 = (diagram v t w).2) :
    ∃ o : B ≃ D, ∀ j, (diagram u t z).1 j = (diagram v t w).1 (o j) := by
  apply matching_boundaries (unique_pins u hn t z) (unique_pins v hm t w)
  ext p
  rw [emits_iff u hu, emits_iff v hv, he]

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
