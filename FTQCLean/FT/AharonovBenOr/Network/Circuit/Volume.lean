/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Schedule

/-!
# Unique physical occurrences and the volume bound

Every actual vertex has its own address when both the source
labelling and the local schedules are injective. Padding is permitted
in recipes but is never counted as executed physical work.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {G : Alphabet Q} {S : Ports} {m w p : ℕ} {J : Type}

structure Net.Numbered [Fintype J] (u : Net G J A B) : Prop where
  once : u.events.Nodup
  covered : ∀ j, j ∈ u.events

theorem Net.Numbered.count [Fintype J] {u : Net G J A B} (h : u.Numbered) :
    u.events.length = Fintype.card J := by
  classical
  have he : u.events.toFinset = univ := Finset.eq_univ_of_forall fun j =>
    List.mem_toFinset.mpr (h.covered j)
  rw [← List.toFinset_card_of_nodup h.once, he, card_univ]

namespace Book

variable {P : Book G S m}

theorem parent_mem (P : Book G S m) (u : Net G J A B) (x : J × Fin m)
    (h : x ∈ (P.grow u).events) : x.1 ∈ u.events := by
  induction u with
  | gate j g =>
    rw [grow, Net.events_index] at h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact List.mem_singleton_self _
  | thenDo u v hu hv =>
    exact List.mem_append.mpr ((List.mem_append.mp h).imp hu hv)
  | both u v hu hv =>
    exact List.mem_append.mpr ((List.mem_append.mp h).imp hu hv)
  | wires u i o hu => exact hu h

private theorem append_once (P : Book G S m) (u : Net G J A B) (v : Net G J C D)
    (h : (u.events ++ v.events).Nodup)
    (hu : u.events.Nodup → (P.grow u).events.Nodup)
    (hv : v.events.Nodup → (P.grow v).events.Nodup) :
    ((P.grow u).events ++ (P.grow v).events).Nodup := by
  obtain ⟨au, av, sep⟩ := List.nodup_append.mp h
  refine List.nodup_append.mpr ⟨hu au, hv av, ?_⟩
  intro x hx y hy he
  exact sep _ (P.parent_mem _ _ hx) _ (P.parent_mem _ _ hy) (congrArg Prod.fst he)

theorem Schedule.once_grow (h : P.Schedule w p) (u : Net G J A B) (hu : u.events.Nodup) :
    (P.grow u).events.Nodup := by
  induction u with
  | gate j g =>
    rw [grow, Net.events_index]
    exact (h.once g).map (fun _ _ he => (Prod.mk.inj he).2)
  | thenDo u v a b => exact append_once P u v hu a b
  | both u v a b => exact append_once P u v hu a b
  | wires u i o a => exact a hu

theorem Schedule.once_compile (h : P.Schedule w p) (r : ℕ) (u : Net G J A B)
    (hu : u.events.Nodup) : (P.compile r u).events.Nodup := by
  induction r generalizing J A B with
  | zero => exact hu
  | succ r ih => exact ih _ (h.once_grow u hu)

theorem Schedule.volume_compile (h : P.Schedule w p) (r : ℕ) [Fintype J] (u : Net G J A B)
    (hu : u.events.Nodup) : (P.compile r u).events.length ≤ Fintype.card J * m ^ r := by
  induction r generalizing J A B with
  | zero =>
    rw [compile, pow_zero, mul_one]
    exact hu.length_le_card
  | succ r ih =>
    rw [compile, pow_succ', ← mul_assoc]
    have h' := ih _ (h.once_grow u hu)
    rw [Fintype.card_prod, Fintype.card_fin] at h'
    exact h'

end Book

end

end FTQCLean.AharonovBenOr.LevelReduction
