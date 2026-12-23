/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Pins

/-!
# Workspace, timing and faulty pins from the same graph
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def pinCount (r : Node G J E) : ℕ :=
  max (Fintype.card (G.input r.2.2.1)) (Fintype.card (G.output r.2.2.1))

theorem slice_resources (u : Net G J A B) (ht : u.ticks = 1)
    (t : ℕ) (z : A → Tip G J E) :
    u.Timed ∧ u.space = ((diagram u t z).2.map pinCount).sum := by
  induction u with
  | gate =>
    refine ⟨trivial, ?_⟩
    rw [diagram, Multiset.map_singleton, Multiset.sum_singleton]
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
    obtain ⟨ha, he⟩ := hu (by omega) fun i => z (.inl i)
    obtain ⟨hb, hf⟩ := hv (by omega) fun i => z (.inr i)
    refine ⟨⟨ha, hb, by omega⟩, ?_⟩
    rw [diagram, Multiset.map_add, Multiset.sum_add, Net.space, he, hf]
  | wires u i o hu => exact hu ht (z ∘ i.symm)

theorem indexed_struck (u : Net G J A B) (f : J → L) (a : L → Bool) (b : J → Bool)
    (h : ∀ j ∈ u.events, a (f j) = b j) : (u.index f).struck a = u.struck b := by
  induction u with
  | gate j g => rw [Net.index, Net.struck, Net.struck, h j (List.mem_cons_self)]
  | thenDo u v _ hv =>
    exact hv (fun _ he => h _ (List.mem_append_right _ he))
  | both u v hu hv =>
    rw [Net.index, Net.struck, Net.struck,
      hu (fun _ he => h _ (List.mem_append_left _ he)),
      hv (fun _ he => h _ (List.mem_append_right _ he))]
  | wires u i o hu => rw [Net.index, Net.struck, Net.struck, hu h]

theorem matching_strikes (u : Net G J A B) (v : Net G J C D)
    {z : A → Tip G J E} {w : C → Tip G J E} {o : B ≃ D}
    (hout : ∀ j, (diagram u t z).1 j = (diagram v t w).1 (o j))
    (h : J → Bool) (j : B) :
    u.struck h j = v.struck h (o j) := by
  have e := hout j
  obtain ⟨a, _, p, hp, ha⟩ := pin_origin u t z j
  obtain ⟨b, _, q, hq, hb⟩ := pin_origin v t w (o j)
  rw [hp, hq] at e
  exact (ha h).trans ((congrArg h (Prod.mk.inj (Sum.inr.inj e)).1).trans (hb h).symm)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
