/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Watch
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Volume

/-!
# The physical occurrences stay injective after hiding auxiliary labels
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {c : Code Q S} {P : Book G S m} {p : J → Bool}

theorem parent_active (P : Book G S m) (u : Net G J A B) (x : J × Fin m)
    (h : x ∈ (P.grow u).events.filter (child p)) : x.1 ∈ u.events.filter p := by
  obtain ⟨hx, he⟩ := List.mem_filter.mp h
  exact List.mem_filter.mpr ⟨P.parent_mem u x hx, he⟩

private theorem combine (P : Book G S m) (u : Net G J A B) (v : Net G J C F)
    (h : ((u.events ++ v.events).filter p).Nodup)
    (hu : (u.events.filter p).Nodup → ((P.grow u).events.filter (child p)).Nodup)
    (hv : (v.events.filter p).Nodup → ((P.grow v).events.filter (child p)).Nodup) :
    (((P.grow u).events ++ (P.grow v).events).filter (child p)).Nodup := by
  rw [List.filter_append, List.nodup_append] at h ⊢
  refine ⟨hu h.1, hv h.2.1, ?_⟩
  intro x hx y hy he
  exact h.2.2 _ (parent_active P _ _ hx) _ (parent_active P _ _ hy) (congrArg Prod.fst he)

theorem grow_active (hs : P.Schedule d b) (u : Net G J A B)
    (hu : (u.events.filter p).Nodup) :
    ((P.grow u).events.filter (child p)).Nodup := by
  induction u with
  | gate j g =>
    exact (hs.once_grow (Net.gate (G := G) j g) (List.nodup_singleton _)).filter _
  | thenDo u v a b => exact combine P u v hu a b
  | both u v a b => exact combine P u v hu a b
  | wires u i o a => exact a hu

def scope (m : ℕ) : (r : ℕ) → {J : Type} → (J → Bool) → sites m r J → Bool
  | 0, _, p => p
  | r + 1, _, p => scope m r (child p)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
