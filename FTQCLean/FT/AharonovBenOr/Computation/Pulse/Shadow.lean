/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Input
import FTQCLean.FT.AharonovBenOr.Network.Basis.Shadow
import FTQCLean.FT.AharonovBenOr.Network.Response.Completion

/-!
# Assigning all ideal attachments one unused root address
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

variable {D : Companion G} {p : J → Bool}

theorem simple_rename (u : Net G J A B) (h : u.Simple) (f : J → I) : (u.index f).Simple := by
  induction u with
  | gate => exact h
  | thenDo _ _ hu hv | both _ _ hu hv => exact ⟨hu h.1, hv h.2⟩
  | wires _ _ _ hu => exact hu h

theorem auxiliary (u : Net G J A B) {j : J} (hj : p j = false) :
    ((u.index (fun _ => j)).events.filter p) = [] := by
  simp [Net.events_index, hj]

theorem hide_spares {u : Net G J A B} {y : Net G J C F} {i : A → C} {o : B → F}
    (h : Shadow D i o u y) (hy : y.Simple) (j : J) (hj : p j = false) :
    ∃ z, Shadow D i o u z ∧ z.Simple ∧ z.events.filter p = u.events.filter p := by
  induction h with
  | same a => exact ⟨a, Shadow.same a, hy, rfl⟩
  | sink t ht => exact ⟨_, Shadow.sink t ht, hy, rfl⟩
  | thenDo _ _ hu hv =>
    obtain ⟨a, ha, sa, ea⟩ := hu hy.1
    obtain ⟨b, hb, sb, eb⟩ := hv hy.2
    exact ⟨_, ha.thenDo hb, ⟨sa, sb⟩, by
      rw [Net.events, Net.events, List.filter_append, List.filter_append, ea, eb]⟩
  | both _ _ hu hv =>
    obtain ⟨a, ha, sa, ea⟩ := hu hy.1
    obtain ⟨b, hb, sb, eb⟩ := hv hy.2
    exact ⟨_, ha.both hb, ⟨sa, sb⟩, by
      rw [Net.events, Net.events, List.filter_append, List.filter_append, ea, eb]⟩
  | attach _ b hu =>
    obtain ⟨a, ha, sa, ea⟩ := hu hy.1
    refine ⟨_, ha.attach (b.index (fun _ => j)), ⟨sa, simple_rename _ hy.2 _⟩, ?_⟩
    rw [Net.events, List.filter_append, ea, auxiliary b hj, List.append_nil]
  | wires _ a b l n x y hu =>
    obtain ⟨_, h, hs, he⟩ := hu hy
    exact ⟨_, h.wires a b l n x y, hs, he⟩
  | reroute _ a b x y hu =>
    obtain ⟨_, h, hs, he⟩ := hu hy
    exact ⟨_, h.reroute a b x y, hs, he⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
