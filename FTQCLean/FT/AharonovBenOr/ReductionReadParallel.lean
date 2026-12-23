/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ReductionReadPanel

/-!
# Joining and reordering panels

Parallel composition takes equal time on every stripe. Only wire
bijections are used to restore the original order of the labels.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SupportedChannel

variable {α : A → Bool} {β : B → Bool} {δ : C → Bool}
    {U : Space Q B A} {V : Space (words S Q) B A}

namespace Panel

variable {R : Net G (Fin m) S S}

def pair (tag : side B C → Fin m → J)
    (u : Panel R (B := B) (fun i => tag (.inl i)))
    (v : Panel R (B := C) (fun i => tag (.inr i))) : Panel R tag where
  net := (u.net.both v.net).wires (splitGrid B C S) (splitGrid B C S)
  time := by rw [Net.ticks, Net.ticks, u.time, v.time, max_self]
  space := by
    change u.net.space + v.net.space = Fintype.card (B ⊕ C) * R.space
    rw [u.space, v.space, Fintype.card_sum, add_mul]
  timed h := ⟨u.timed h, v.timed h, u.time.trans v.time.symm⟩
  loc := by
    intro j hj
    rcases List.mem_append.mp (show j ∈ u.net.events ++ v.net.events from hj) with hj | hj
    · obtain ⟨i, hi⟩ := u.loc _ hj
      exact ⟨.inl i, hi⟩
    obtain ⟨i, hi⟩ := v.loc _ hj
    exact ⟨.inr i, hi⟩
  once hn ht := by
    rw [Net.events, Net.events, List.nodup_append]
    refine ⟨u.once hn ?_, v.once hn ?_, ?_⟩
    · intro i a j b h
      obtain ⟨he, ha⟩ := ht (.inl i) a (.inl j) b h
      exact ⟨Sum.inl.inj he, ha⟩
    · intro i a j b h
      obtain ⟨he, ha⟩ := ht (.inr i) a (.inr j) b h
      exact ⟨Sum.inr.inj he, ha⟩
    intro x hx y hy he
    obtain ⟨i, a, _, rfl⟩ := u.loc _ hx
    obtain ⟨j, b, _, rfl⟩ := v.loc _ hy
    cases (ht (.inl i) a (.inr j) b he).1
  factors h d := by
    rw [Net.run, Net.run]
    intro l
    obtain ⟨L, hl, he⟩ := u.factors h d l.1
    obtain ⟨M, hm, hg⟩ := v.factors h d l.2
    refine ⟨Sum.elim L M, ?_, ?_⟩
    · rintro (i | i)
      · exact hl i
      exact hm i
    change beside (blocks ((u.net.run h d).op l.1)) (blocks ((v.net.run h d).op l.2)) = _
    rw [he, hg, beside_bank]

def changeOrder (tag : B → Fin m → J) (e : B ≃ C)
    (u : Panel R (tag ∘ e.symm)) : Panel R tag where
  net := u.net.wires (gridMove S e) (gridMove S e)
  time := u.time
  space := u.space.trans (by rw [Fintype.card_congr e])
  timed := u.timed
  loc j hj := by
    obtain ⟨i, hi⟩ := u.loc j hj
    exact ⟨e.symm i, hi⟩
  once hn ht := by
    refine u.once hn ?_
    intro i a j b h
    obtain ⟨he, ha⟩ := ht (e.symm i) a (e.symm j) b h
    exact ⟨e.symm.injective he, ha⟩
  factors h d := by
    rw [Net.run]
    intro l
    obtain ⟨L, hl, he⟩ := u.factors h d l
    refine ⟨fun i => L (e i), ?_, ?_⟩
    · intro i
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hl (e i)
    change rename e e (blocks ((u.net.run h d).op l)) = _
    rw [he, rename_bank]

def stripes (R : Net G (Fin m) S S) : (n : ℕ) → (tag : stripe n → Fin m → J) → Panel R tag
  | 0, t => single R t
  | n + 1, t =>
    pair (B := stripe n) (C := one) t (stripes R n (fun i => t (.inl i)))
      (single R (fun i => t (.inr i)))

def assemble (R : Net G (Fin m) S S) [Nonempty B] (tag : B → Fin m → J) : Panel R tag :=
  changeOrder tag (stripeOrder B) (stripes R _ _)

end Panel

end

end FTQCLean.AharonovBenOr.LevelReduction
