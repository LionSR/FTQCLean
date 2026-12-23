/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Reorder

/-!
# Extracting a sequence of layers without padding

Each extraction peels precisely one physical tick from every
live branch. No names, ticks or new symbols are supplied by the user.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
theorem Net.peel (u : Net G J A B) (ht : u.Timed) (hn : 1 < u.ticks) :
    ∃ C : Ports, ∃ s : Net G J A C, ∃ t : Net G J C B, s.ticks = 1 ∧ Reorders u (s.thenDo t) := by
  induction u with
  | gate => exact (lt_irrefl 1 hn).elim
  | thenDo u v hu _ =>
    by_cases he : u.ticks = 1
    · exact ⟨_, u, v, he, .refl _⟩
    have hp := u.ticks_pos
    obtain ⟨_, s, t, hs, hr⟩ := hu ht.1 (by omega)
    exact ⟨_, s, t.thenDo v, hs, (hr.seq (.refl v)).trans (.assoc _ _ _)⟩
  | both u v hu hv =>
    rw [ticks] at hn
    have he := ht.2.2
    obtain ⟨_, a, b, ha, h⟩ := hu ht.1 (by omega)
    obtain ⟨_, c, d, hc, k⟩ := hv ht.2.1 (by omega)
    have hb : b.ticks = d.ticks := by
      rw [h.ticks, k.ticks, ticks, ticks, ha, hc] at he
      omega
    exact ⟨_, a.both c, b.both d, by rw [ticks, ha, hc, max_self],
      (h.par k).trans (.swap _ _ _ _ (ha.trans hc.symm) hb)⟩
  | wires u i o hu =>
    obtain ⟨C, s, t, hs, h⟩ := hu ht hn
    exact ⟨_, s.wires i (Equiv.refl C), t.wires (Equiv.refl C) o, hs,
      (h.ports i o).trans (.spread _ _ _ _)⟩

inductive Rows (G : Alphabet Q) (J : Type) : Ports → Ports → Type 1
  | last {A B : Ports} (s : Net G J A B) (ht : s.ticks = 1) : Rows G J A B
  | cons {A B C : Ports} (s : Net G J A B) (ht : s.ticks = 1) (t : Rows G J B C) :
      Rows G J A C

def Rows.net : {A B : Ports} → Rows G J A B → Net G J A B
  | _, _, .last s _ => s
  | _, _, .cons s _ t => s.thenDo t.net

theorem Net.stages (u : Net G J A B) (ht : u.Timed) : ∃ t : Rows G J A B, Reorders u t.net := by
  suffices ∀ n, u.ticks ≤ n → ∃ t : Rows G J A B, Reorders u t.net from this _ le_rfl
  intro n
  induction n generalizing A B with
  | zero => exact fun h => (not_lt_of_ge h u.ticks_pos).elim
  | succ n ih =>
    intro hn
    by_cases he : u.ticks = 1
    · exact ⟨.last u he, .refl _⟩
    have hp := u.ticks_pos
    obtain ⟨_, a, b, ha, h⟩ := u.peel ht (by omega)
    rw [h.ticks, ticks, ha] at hn
    obtain ⟨t, k⟩ := ih b (h.timed ht).2 (by omega)
    exact ⟨.cons a ha t, h.trans ((Reorders.refl a).seq k)⟩

def Net.timeline (u : Net G J A B) (ht : u.Timed) : Rows G J A B := (u.stages ht).choose

theorem Net.timeline_spec (u : Net G J A B) (ht : u.Timed) : Reorders u (u.timeline ht).net :=
  (u.stages ht).choose_spec

end

end FTQCLean.AharonovBenOr.LevelReduction
