/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Unique
import FTQCLean.FT.AharonovBenOr.Network.Channel.Struck

/-!
# Output pins and their physical occurrence labels

The same incidence data determines the joint support after each tick.
A discarded output has no pin.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def emits (p : Tip G J E) (r : Node G J E) :=
  ∃ j : G.output r.2.2.1, Sum.inr (r.2.1, ⟨r.2.2.1, j⟩) = p

theorem emits_iff (u : Net G J A B) (ht : u.ticks = 1) (t : ℕ)
    (z : A → Tip G J E) (p : Tip G J E) :
    p ∈ Set.range (diagram u t z).1 ↔ ∃ r ∈ (diagram u t z).2, emits p r := by
  induction u with
  | gate =>
    rw [diagram]
    simp only [Set.mem_range, Multiset.mem_singleton, exists_eq_left]
    rfl
  | thenDo u v _ _ =>
    have hu := u.ticks_pos
    have hv := v.ticks_pos
    rw [Net.ticks] at ht
    omega
  | both u v hu hv =>
    have hs := u.ticks_pos
    have hr := v.ticks_pos
    rw [Net.ticks] at ht
    rw [diagram]
    simp only [Multiset.mem_add, or_and_right, exists_or,
      ← hu (by omega) (fun i => z (.inl i)), ← hv (by omega) (fun i => z (.inr i))]
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | inl j => exact Or.inl ⟨j, rfl⟩
      | inr j => exact Or.inr ⟨j, rfl⟩
    rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨.inl i, rfl⟩
    exact ⟨.inr i, rfl⟩
  | wires u i o hu =>
    rw [diagram, ← hu ht]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨o j, rfl⟩
    rintro ⟨j, rfl⟩
    exact ⟨o.symm j, by simp only [Equiv.apply_symm_apply]⟩

theorem pin_origin (u : Net G J A B) (t : ℕ) (z : A → Tip G J E) (j : B) :
    ∃ k ∈ u.events, ∃ p, (diagram u t z).1 j = .inr (k, p) ∧
      ∀ h : J → Bool, u.struck h j = h k := by
  induction u generalizing t with
  | gate k g => exact ⟨k, List.mem_cons_self, ⟨g, j⟩, rfl, fun _ => rfl⟩
  | thenDo u v _ hv =>
    obtain ⟨k, hk, p, hp⟩ := hv (t + u.ticks) (diagram u t z).1 j
    exact ⟨k, List.mem_append_right _ hk, p, hp⟩
  | both u v hu hv =>
    cases j with
    | inl j =>
      obtain ⟨k, hk, p, hp⟩ := hu t (fun i => z (.inl i)) j
      exact ⟨k, List.mem_append_left _ hk, p, hp⟩
    | inr j =>
      obtain ⟨k, hk, p, hp⟩ := hv t (fun i => z (.inr i)) j
      exact ⟨k, List.mem_append_right _ hk, p, hp⟩
  | wires u i o hu => exact hu t (z ∘ i.symm) (o j)

theorem unique_pins (u : Net G J A B) (hn : u.events.Nodup)
    (t : ℕ) (z : A → Tip G J E) : Function.Injective (diagram u t z).1 := by
  induction u generalizing t with
  | gate j g =>
    intro i k h
    change Sum.inr (α := E) (β := J × (Σ g, (G.output g).Carrier)) (j, ⟨g, i⟩) =
      .inr (j, ⟨g, k⟩) at h
    simpa using (Prod.mk.inj (Sum.inr.inj h)).2
  | thenDo u v _ hv =>
    exact hv (List.nodup_append.mp hn).2.1 (t + u.ticks) (diagram u t z).1
  | both u v hu hv =>
    obtain ⟨ha, hb, hp⟩ := List.nodup_append.mp hn
    let a := fun i => z (.inl i)
    let b := fun j => z (.inr j)
    have sep : ∀ i j, (diagram u t a).1 i ≠ (diagram v t b).1 j := by
      intro i j e
      obtain ⟨k, hk, x, hx, _⟩ := pin_origin u t a i
      obtain ⟨l, hl, y, hy, _⟩ := pin_origin v t b j
      rw [hx, hy] at e
      exact hp k hk l hl (Prod.mk.inj (Sum.inr.inj e)).1
    rintro (i | j) (k | l) he
    · exact congrArg Sum.inl (hu ha t a he)
    · exact (sep _ _ he).elim
    · exact (sep _ _ he.symm).elim
    exact congrArg Sum.inr (hv hb t b he)
  | wires u i o hu => exact (hu hn t (z ∘ i.symm)).comp o.injective

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
