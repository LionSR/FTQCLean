/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Extension

/-!
# Retaining all discarded outputs in a comparison circuit

This is a construction by recursion on the source. The auxiliary
vertices can reuse a label. They take no part in the clock, cost
or probability calculations for the executed circuit.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

/-- The last two witnesses allow a subsequent stage to carry
unobserved outputs forward without changing any visible wire. -/
def Retainable (u : Net G J A B) : Prop :=
  ∃ T : Ports, ∃ v : Net G J A (side B T), v.Simple ∧
    Extension id (onLeft T id) u v ∧ ∃ w : Net G J T T, w.Simple

def padRight (A : Ports) : A ≃ side A start :=
  ⟨Sum.inl, Sum.elim id Empty.elim, fun _ => rfl,
    by rintro (x | y) <;> first | rfl | cases y⟩

def hideAll (A : Ports) : side start A ≃ A :=
  ⟨Sum.elim Empty.elim id, Sum.inr, (by rintro (x | y) <;> first | rfl | cases x), fun _ => rfl⟩

variable {u : Net G J A B}

theorem Retainable.simple (h : u.Simple) (v : Net G J start C) (hv : v.Simple)
    (w : Net G J C C) (hw : w.Simple) : Retainable u := by
  refine ⟨C, .wires (.both u v) (padRight A) (Equiv.refl _), ⟨h, hv⟩,
    ?_, w, hw⟩
  exact ((Extension.same u).attach v).reroute _ _ (fun _ => rfl) (fun _ => rfl)

theorem Retainable.drop (v : Net G J A start) (w : Net G J A A) (hw : w.Simple) :
    Retainable v :=
  ⟨A, .wires w (Equiv.refl _) (hideAll A), hw, Extension.sink ⟨fun x => Empty.elim x⟩, w, hw⟩

theorem Retainable.thenDo {w : Net G J B C} (h : Retainable u) (k : Retainable w) :
    Retainable (.thenDo u w) := by
  obtain ⟨T, v, hv, e, l, hl⟩ := h
  obtain ⟨U, z, hz, d, n, hn⟩ := k
  refine ⟨side U T, .wires (.thenDo v (.both z l)) (Equiv.refl _) (Equiv.sumAssoc C U T).symm,
    ⟨hv, hz, hl⟩, ?_, .both n l, hn, hl⟩
  exact (e.thenDo (d.attach l)).reroute _ _ (fun _ => rfl) (fun _ => rfl)

theorem Retainable.both {w : Net G J C D} (h : Retainable u) (k : Retainable w) :
    Retainable (.both u w) := by
  obtain ⟨T, v, hv, e, l, hl⟩ := h
  obtain ⟨U, z, hz, d, n, hn⟩ := k
  refine ⟨side T U, .wires (.both v z) (Equiv.refl _) (Equiv.sumSumSumComm B D T U),
    ⟨hv, hz⟩, ?_, .both l n, hl, hn⟩
  refine (e.both d).reroute _ _ ?_ ?_ <;> rintro (x | y) <;> rfl

theorem Retainable.wires (h : Retainable u) (a : C ≃ A) (b : D ≃ B) :
    Retainable (.wires u a b) := by
  obtain ⟨T, v, hv, e, l, hl⟩ := h
  exact ⟨T, .wires v a (b.sumCongr (Equiv.refl _)), hv,
    e.wires a b _ _ (fun _ => rfl) (fun _ => rfl), l, hl⟩

theorem Retainable.of_symbols (h : ∀ j : J, ∀ g : G.Symbol,
    Retainable (Net.gate (G := G) j g)) (v : Net G J A B) : Retainable v := by
  induction v with
  | gate j g => exact h j g
  | thenDo _ _ a b => exact a.thenDo b
  | both _ _ a b => exact a.both b
  | wires _ i o a => exact a.wires i o

end

end FTQCLean.AharonovBenOr.LevelReduction
