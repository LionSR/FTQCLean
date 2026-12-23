/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Struck

/-!
# Making time slices explicit

The rules are syntactic. They allow reassociation, distribution
of a port change, and synchronization at an equal-time cut. In
particular they cannot insert an idle gate or elide a marked site.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
inductive Reorders {Q : Ports} {G : Alphabet Q} {J : Type} :
    {A B : Ports} → Net G J A B → Net G J A B → Prop
  | refl {A B : Ports} (u : Net G J A B) : Reorders u u
  | trans {A B : Ports} {u v w : Net G J A B} (h : Reorders u v) (k : Reorders v w) :
      Reorders u w
  | seq {A B C : Ports} {u v : Net G J A B} {w z : Net G J B C}
      (h : Reorders u v) (k : Reorders w z) : Reorders (u.thenDo w) (v.thenDo z)
  | par {A B C D : Ports} {u v : Net G J A B} {w z : Net G J C D}
      (h : Reorders u v) (k : Reorders w z) : Reorders (u.both w) (v.both z)
  | ports {A B C D : Ports} {u v : Net G J A B} (h : Reorders u v)
      (i : C ≃ A) (o : D ≃ B) : Reorders (u.wires i o) (v.wires i o)
  | assoc {A B C D : Ports} (u : Net G J A B) (v : Net G J B C) (w : Net G J C D) :
      Reorders ((u.thenDo v).thenDo w) (u.thenDo (v.thenDo w))
  | swap {A B C D E F : Ports} (u : Net G J A B) (v : Net G J B C)
      (w : Net G J D E) (z : Net G J E F) (h : u.ticks = w.ticks) (k : v.ticks = z.ticks) :
      Reorders ((u.thenDo v).both (w.thenDo z)) ((u.both w).thenDo (v.both z))
  | spread {A B C D E : Ports} (u : Net G J A B) (v : Net G J B C)
      (i : D ≃ A) (o : E ≃ C) :
      Reorders ((u.thenDo v).wires i o)
        ((u.wires i (Equiv.refl B)).thenDo (v.wires (Equiv.refl B) o))

namespace Reorders

variable {u v : Net G J A B}

theorem ticks (h : Reorders u v) : u.ticks = v.ticks := by
  induction h <;> simp_all only [Net.ticks] <;> omega

theorem space (h : Reorders u v) : v.space ≤ u.space := by
  induction h with
  | refl => exact le_rfl
  | trans _ _ a b => exact b.trans a
  | seq _ _ a b => exact max_le_max a b
  | par _ _ a b => exact Nat.add_le_add a b
  | ports _ _ _ a => exact a
  | assoc => simp only [Net.space, max_assoc, le_refl]
  | swap => simp only [Net.space]; omega
  | spread => exact le_rfl

theorem events (h : Reorders u v) : u.events.Perm v.events := by
  induction h with
  | refl => exact List.Perm.refl _
  | trans _ _ a b => exact a.trans b
  | seq _ _ a b => exact a.append b
  | par _ _ a b => exact a.append b
  | ports _ _ _ e => exact e
  | assoc => simp only [Net.events, List.append_assoc, List.Perm.refl]
  | swap u v w z _ _ =>
    simp only [Net.events, List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | spread => exact List.Perm.refl _

theorem timed (h : Reorders u v) (ht : u.Timed) : v.Timed := by
  induction h with
  | refl => exact ht
  | trans _ _ a b => exact b (a ht)
  | seq _ _ a b => exact ⟨a ht.1, b ht.2⟩
  | par h k a b => exact ⟨a ht.1, b ht.2.1, h.ticks.symm.trans (ht.2.2.trans k.ticks)⟩
  | ports _ _ _ e => exact e ht
  | assoc => exact ⟨ht.1.1, ht.1.2, ht.2⟩
  | swap _ _ _ _ h k => exact ⟨⟨ht.1.1, ht.2.1.1, h⟩, ht.1.2, ht.2.1.2, k⟩
  | spread => exact ht

end Reorders

end

end FTQCLean.AharonovBenOr.LevelReduction
