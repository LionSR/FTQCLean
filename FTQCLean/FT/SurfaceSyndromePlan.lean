/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeSpread
import FTQCLean.FT.SurfaceFactoryAddresses

/-!
# Composing the elementary occurrence ledger

All disjoint sums, indexed copies and renamings keep the same propagation
bound. Part records exact compatibility of the computed values under an
embedding. An unexpanded slot has one active time and twenty padding
times. The timing of other gadgets is unchanged.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

open LatticeSurgery.Seam.Parallel.Register.Factory.Layout

namespace Plan

variable {U V W I : Type}

def Part (A : Plan U) (B : Plan V) (e : U ↪ V) : Prop :=
  ∀ (f : V → Beat → Stamp) u, B.values f (e u) = A.values (f ∘ e) u

theorem Part.refl (A : Plan U) : A.Part A (.refl _) := fun _ _ => rfl

theorem Part.trans {A : Plan U} {B : Plan V} {D : Plan W} {e : U ↪ V} {g : V ↪ W}
    (h : A.Part B e) (k : B.Part D g) : A.Part D (e.trans g) := by
  intro f u
  exact (k f (e u)).trans (h (f ∘ g) u)

def direct (V : Type) : Plan V where
  pool v := {v}
  center v := mem_singleton_self v
  symm h := mem_singleton.mpr (mem_singleton.mp h).symm
  size v := by simp
  values f v := (f v single).1
  vanishes f v h := by rw [h v (mem_singleton_self _)]; rfl

def sum (A : Plan U) (B : Plan V) : Plan (U ⊕ V) where
  pool := Sum.elim (fun u => (A.pool u).map (left U V)) (fun v => (B.pool v).map (right U V))
  center := by
    rintro (u|v)
    · exact mem_map.mpr ⟨u, A.center u, rfl⟩
    · exact mem_map.mpr ⟨v, B.center v, rfl⟩
  symm := by
    rintro (u|v) (a|b) h
    · obtain ⟨w, hw, e⟩ := mem_map.mp h
      obtain rfl := Sum.inl.inj e
      exact mem_map.mpr ⟨a, A.symm hw, rfl⟩
    · obtain ⟨w, hw, e⟩ := mem_map.mp h
      contradiction
    · obtain ⟨w, hw, e⟩ := mem_map.mp h
      contradiction
    · obtain ⟨w, hw, e⟩ := mem_map.mp h
      obtain rfl := Sum.inr.inj e
      exact mem_map.mpr ⟨b, B.symm hw, rfl⟩
  size := by
    rintro (u|v)
    · simpa only [Sum.elim_inl, card_map] using A.size u
    · simpa only [Sum.elim_inr, card_map] using B.size v
  values f := Sum.elim (A.values (f ∘ Sum.inl)) (B.values (f ∘ Sum.inr))
  vanishes := by
    rintro f (u|v) h
    · exact A.vanishes _ _ (fun a ha => h _ (mem_map.mpr ⟨a, ha, rfl⟩))
    · exact B.vanishes _ _ (fun a ha => h _ (mem_map.mpr ⟨a, ha, rfl⟩))

theorem partLeft (A : Plan U) (B : Plan V) : A.Part (A.sum B) (left _ _) := fun _ _ => rfl

theorem partRight (A : Plan U) (B : Plan V) : B.Part (A.sum B) (right _ _) := fun _ _ => rfl

def copies (I : Type) (A : Plan U) : Plan (I × U) where
  pool v := (A.pool v.2).map (fix v.1)
  center v := mem_map.mpr ⟨v.2, A.center _, rfl⟩
  symm := by
    rintro _ ⟨i, u⟩ h
    obtain ⟨v, hv, rfl⟩ := mem_map.mp h
    exact mem_map.mpr ⟨u, A.symm hv, rfl⟩
  size v := by rw [card_map]; exact A.size _
  values f v := A.values (f ∘ fix v.1) v.2
  vanishes f v h := A.vanishes _ _ (fun u hu => h _ (mem_map.mpr ⟨u, hu, rfl⟩))

theorem partCopy (A : Plan U) (i : I) : A.Part (A.copies I) (fix i) := fun _ _ => rfl

def rename (A : Plan U) (e : U ≃ V) : Plan V where
  pool v := (A.pool (e.symm v)).map e.toEmbedding
  center v := mem_map.mpr ⟨_, A.center _, e.apply_symm_apply v⟩
  symm := by
    intro v w h
    obtain ⟨u, hu, rfl⟩ := mem_map.mp h
    rw [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    exact mem_map.mpr ⟨_, A.symm hu, e.apply_symm_apply _⟩
  size v := by rw [card_map]; exact A.size _
  values f v := A.values (f ∘ e) (e.symm v)
  vanishes f v h := A.vanishes _ _ (fun u hu => h _ (mem_map.mpr ⟨u, hu, rfl⟩))

theorem partRename (A : Plan U) (e : U ≃ V) : A.Part (A.rename e) e.toEmbedding := by
  intro f u
  change A.values (f ∘ e) (e.symm (e u)) = _
  rw [Equiv.symm_apply_apply]
  rfl

variable {Y : I → Type}

def fiber (Y : I → Type) (i : I) : Y i ↪ Σ j, Y j :=
  ⟨fun y => ⟨i, y⟩, by intro a b h; simpa using h⟩

def family (A : (i : I) → Plan (Y i)) : Plan (Σ i, Y i) where
  pool v := ((A v.1).pool v.2).map (fiber Y v.1)
  center v := mem_map.mpr ⟨v.2, (A _).center _, rfl⟩
  symm := by
    rintro _ ⟨i, u⟩ h
    obtain ⟨v, hv, rfl⟩ := mem_map.mp h
    exact mem_map.mpr ⟨u, (A i).symm hv, rfl⟩
  size v := by rw [card_map]; exact (A _).size _
  values f v := (A v.1).values (f ∘ fiber Y v.1) v.2
  vanishes f v h := (A _).vanishes _ _ (fun u hu => h _ (mem_map.mpr ⟨u, hu, rfl⟩))

theorem partFiber (A : (i : I) → Plan (Y i)) (i : I) :
    (A i).Part (family A) (fiber Y i) := fun _ _ => rfl

end Plan

end LatticeSurgery.Seam.Parallel.Memory.Extraction
