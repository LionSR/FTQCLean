/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.ShadowResponse
import FTQCLean.FT.AharonovBenOr.Network.Response.Retained

/-!
# Retaining an internal output with a specified companion gate

Unobserved cells can be carried forward by ideal single-line
auxiliary vertices. The construction is a proof about sparse terms
and makes no change to any physical resource count.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
def Completed (R : Companion G) (u : Net G J A B) : Prop :=
  ∃ D : Ports, ∃ o : B → D, ∃ v : Net G J A D, v.Simple ∧ Shadow R id o u v

variable {R : Companion G} {u : Net G J A B}

theorem Completed.simple (h : u.Simple) : Completed R u :=
  ⟨_, id, u, h, Shadow.same u⟩

def Spare (R : Companion G) (u : Net G J A B) : Prop :=
  ∃ T : Ports, ∃ v : Net G J A (side B T), v.Simple ∧
    Shadow R id (onLeft T id) u v ∧ ∃ w : Net G J T T, w.Simple

theorem Spare.simple (h : u.Simple) (v : Net G J start C) (hv : v.Simple)
    (w : Net G J C C) (hw : w.Simple) : Spare R u := by
  refine ⟨C, .wires (.both u v) (padRight A) (Equiv.refl _), ⟨h, hv⟩,
    ?_, w, hw⟩
  exact ((Shadow.same u).attach v).reroute _ _ (fun _ => rfl) (fun _ => rfl)

theorem Spare.of_symbols (h : ∀ j : J, ∀ g : G.Symbol, Spare R (Net.gate (G := G) j g))
    (u : Net G J A B) : Spare R u := by
  induction u with
  | gate j g => exact h j g
  | @thenDo A B C _ _ l n =>
    obtain ⟨T, v, hv, e, b, hb⟩ := l
    obtain ⟨U, z, hz, d, w, hw⟩ := n
    refine ⟨side U T, .wires (.thenDo v (.both z b)) (Equiv.refl _) (Equiv.sumAssoc C U T).symm,
      ⟨hv, hz, hb⟩, ?_, .both w b, hw, hb⟩
    exact (e.thenDo (d.attach b)).reroute _ _ (fun _ => rfl) (fun _ => rfl)
  | @both A B C D _ _ l n =>
    obtain ⟨T, v, hv, e, b, hb⟩ := l
    obtain ⟨U, z, hz, d, w, hw⟩ := n
    refine ⟨side T U, .wires (.both v z) (Equiv.refl _) (Equiv.sumSumSumComm B D T U),
      ⟨hv, hz⟩, ?_, .both b w, hb, hw⟩
    refine (e.both d).reroute _ _ ?_ ?_ <;> rintro (x | y) <;> rfl
  | wires _ i o l =>
    obtain ⟨T, v, hv, e, b, hb⟩ := l
    exact ⟨T, .wires v i (o.sumCongr (Equiv.refl _)), hv,
      e.wires i o _ _ (fun _ => rfl) (fun _ => rfl), b, hb⟩

theorem Completed.of_symbols (h : ∀ j : J, ∀ g : G.Symbol, Spare R (Net.gate (G := G) j g))
    (u : Net G J A B) : Completed R u := by
  obtain ⟨_, v, hv, e, _⟩ := Spare.of_symbols h u
  exact ⟨_, _, v, hv, e⟩

end

end FTQCLean.AharonovBenOr.LevelReduction
