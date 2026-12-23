/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Primitive

/-!
# Build a one-tick transverse layer by disjoint sums of columns

The occurrence set is the exact image of the slot embedding.
The operator statement retains every internal replacement index.
The physical replacements can be functions of an arbitrary record.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {G : Alphabet Q} {S T : Ports} {m : ℕ}

/-- A simultaneous physical tick, including mixed operations. -/
structure Tick (j : S ↪ Fin m) (u : Stage G m S A B) : Prop where
  once : u.events.Nodup
  used : ∀ x, x ∈ u.events ↔ ∃ i, j i = x
  timed : u.Timed
  ticks : u.ticks = 1
  space : u.space = Fintype.card S * max (Fintype.card A) (Fintype.card B)

/-- The operational and clock properties of a transverse layer. -/
structure Transverse (j : S ↪ Fin m) (L : S → Act Q B A) (u : Stage G m S A B) :
    Prop extends Tick j u where
  matrices : ∀ h d, ∀ i, ∃ M : S → Act Q B A,
    (∀ s, h (j s) = false → M s = L s) ∧ (u.run h d).op i = weave M

def singleColumn {L : Act Q B A} (j : one ↪ Fin m) (w : Primitive G L) :
    Stage G m one A B :=
  .wires (w.place (j ())) (loneColumn A) (loneColumn B)

theorem Transverse.single (j : one ↪ Fin m) (L : one → Act Q B A)
    (w : Primitive G (L ())) : Transverse j L (singleColumn j w) where
  once := by rw [singleColumn, Net.events, w.events]; exact List.nodup_singleton _
  used x := by
    rw [singleColumn, Net.events, w.events, List.mem_singleton]
    exact ⟨fun hx => ⟨(), hx.symm⟩, fun ⟨_, hi⟩ => hi.symm⟩
  timed := w.timed _
  ticks := w.ticks _
  space := by
    rw [singleColumn, Net.space, w.space]
    change _ = Fintype.card Unit * _
    rw [Fintype.card_unit, one_mul]
  matrices h d i := by
    let M := ((w.place (j ())).run h d).op i
    refine ⟨fun _ => M, fun _ hs => w.clean _ _ d hs i, (weave_lone M).symm⟩

def rewireColumns (e : T ≃ S) (u : Stage G m S A B) : Stage G m T A B :=
  .wires u (orderColumns A e) (orderColumns B e)

theorem Tick.rewire {u : Stage G m S A B} {j : S ↪ Fin m}
    (hu : Tick j u) (e : T ≃ S) (k : T ↪ Fin m)
    (hj : ∀ t, j (e t) = k t) :
    Tick k (rewireColumns e u) where
  once := hu.once
  used x := by
    rw [rewireColumns, Net.events, hu.used]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨e.symm s, by rw [← hj, Equiv.apply_symm_apply]⟩
    rintro ⟨t, rfl⟩
    exact ⟨e t, hj t⟩
  timed := hu.timed
  ticks := hu.ticks
  space := by rw [rewireColumns, Net.space, hu.space, Fintype.card_congr e]

theorem Transverse.rewire {u : Stage G m S A B} {j : S ↪ Fin m} {L : S → Act Q B A}
    (hu : Transverse j L u) (e : T ≃ S) (k : T ↪ Fin m) (N : T → Act Q B A)
    (hj : ∀ t, j (e t) = k t) (hl : ∀ t, L (e t) = N t) :
    Transverse k N (rewireColumns e u) where
  toTick := hu.toTick.rewire e k hj
  matrices h d i := by
    obtain ⟨M, ha, hb⟩ := hu.matrices h d i
    refine ⟨fun t => M (e t), ?_, ?_⟩
    · intro t ht
      exact (ha (e t) (by rw [hj]; exact ht)).trans (hl t)
    rw [weave_order]
    exact congrArg (rename (orderColumns B e) (orderColumns A e)) hb

def joinColumns (u : Stage G m S A B) (v : Stage G m T A B) :
    Stage G m (side S T) A B :=
  .wires (.both u v) (across A S T) (across B S T)

def leftSlots (j : side S T ↪ Fin m) : S ↪ Fin m :=
  ⟨fun i => j (.inl i), fun _ _ h => Sum.inl.inj (j.injective h)⟩

def rightSlots (j : side S T ↪ Fin m) : T ↪ Fin m :=
  ⟨fun i => j (.inr i), fun _ _ h => Sum.inr.inj (j.injective h)⟩

theorem Tick.join {u : Stage G m S A B} {v : Stage G m T A B}
    (j : side S T ↪ Fin m)
    (hu : Tick (leftSlots j) u)
    (hv : Tick (rightSlots j) v) :
    Tick j (joinColumns u v) where
  once := by
    refine List.nodup_append.mpr ⟨hu.once, hv.once, ?_⟩
    intro a ha b hb he
    obtain ⟨i, rfl⟩ := (hu.used _).mp ha
    obtain ⟨k, rfl⟩ := (hv.used _).mp hb
    exact Sum.inl_ne_inr (j.injective he)
  used x := by
    rw [joinColumns, Net.events, Net.events, List.mem_append, hu.used, hv.used]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨.inl i, rfl⟩
      exact ⟨.inr i, rfl⟩
    rintro ⟨i | i, hi⟩
    · exact Or.inl ⟨i, hi⟩
    exact Or.inr ⟨i, hi⟩
  timed := ⟨hu.timed, hv.timed, hu.ticks.trans hv.ticks.symm⟩
  ticks := by rw [joinColumns, Net.ticks, Net.ticks, hu.ticks, hv.ticks, max_self]
  space := by
    rw [joinColumns, Net.space, Net.space, hu.space, hv.space]
    change _ = Fintype.card (S ⊕ T) * _
    rw [Fintype.card_sum, add_mul]

theorem Transverse.join {u : Stage G m S A B} {v : Stage G m T A B}
    (j : side S T ↪ Fin m) (L : side S T → Act Q B A)
    (hu : Transverse (leftSlots j) (fun i => L (.inl i)) u)
    (hv : Transverse (rightSlots j) (fun i => L (.inr i)) v) :
    Transverse j L (joinColumns u v) where
  toTick := Tick.join j hu.toTick hv.toTick
  matrices h d i := by
    obtain ⟨M, hm, hm'⟩ := hu.matrices h d i.1
    obtain ⟨N, hn, hn'⟩ := hv.matrices h d i.2
    refine ⟨Sum.elim M N, ?_, ?_⟩
    · rintro (k | k)
      · exact hm k
      exact hn k
    rw [weave_side]
    exact congrArg (rename (across B S T) (across A S T)) (congrArg₂ beside hm' hn')

end

end FTQCLean.AharonovBenOr.LevelReduction
