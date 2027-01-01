/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Reports.Ranking
import Mathlib.Data.Finset.Sort

/-!
# Verified sparse report encoder, decoder and streaming update

Given a numbering of positions, the executable code achieves the
exact cap cost. For already ordered positions the encoder can keep
just the word and a count. There is also a variant that reconstructs
the count on demand. These are bounds on persistent state between
updates, not on arithmetic workspace, latency or gate count.
-/

open Finset

namespace SparseReports.Enumerative

variable {X : Type*} {n t b : ℕ}

/-- The numerical indices, in decreasing order. -/
def indices (e : X ≃ Fin n) (S : Finset X) :=
  (S.image fun x => (e x).val).sort (· ≥ ·)

theorem indices_pairwise (e : X ≃ Fin n) (S : Finset X) :
    (indices e S).Pairwise (· > ·) := (sortedGT_sort _).pairwise

theorem indices_bound (e : X ≃ Fin n) (S : Finset X) : ∀ i ∈ indices e S, i < n := by
  intro i hi
  rw [indices,mem_sort] at hi
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  exact Fin.isLt _

theorem indices_length (e : X ≃ Fin n) (S : Finset X) : (indices e S).length = S.card := by
  rw [indices, length_sort,card_image_of_injective]
  exact Fin.val_injective.comp e.injective

variable [DecidableEq X]

/-- Invert the numbering only on valid indices. -/
def reports (e : X ≃ Fin n) (xs : List ℕ) : Finset X :=
  (xs.filterMap fun i => if h : i < n then some (e.symm ⟨i,h⟩) else none).toFinset

theorem reports_indices (e : X ≃ Fin n) (S : Finset X) :
    reports e (indices e S) = S := by
  ext x
  simp only [reports,List.mem_toFinset,List.mem_filterMap,indices,mem_sort,mem_image]
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,he⟩
    simp only [dite_eq_left (e y).isLt,Fin.eta,Equiv.symm_apply_apply,Option.some.injEq] at he
    exact he ▸ hy
  · intro hx
    exact ⟨_,⟨x,hx,rfl⟩,by simp⟩

/-- Reduce to a `b`-bit word. On covered inputs the reduction is the identity. -/
def word (b r : ℕ) : Fin (2 ^ b) := ⟨r % (2 ^ b), Nat.mod_lt _ (by positivity)⟩

theorem word_pack {xs : List ℕ} (hs : xs.Pairwise (· > ·)) (hn : ∀ i ∈ xs, i < n)
    (ht : xs.length ≤ t) (hb : bits n t ≤ b) :
    (word b (pack n xs)).val = pack n xs :=
  Nat.mod_eq_of_lt ((pack_bound hs hn ht).trans_le ((Nat.clog_le_iff_le_pow (by decide)).mp hb))

/-- Executable code. The budget is supplied, so the implementation never
needs to compute the full Hamming ball or enumerate the alphabet. -/
def codec (e : X ≃ Fin n) (t b : ℕ) : Code X b where
  send S := word b (pack n (indices e S))
  read r := reports e (unpack n t r.val)

theorem covers (e : X ≃ Fin n) (hb : bits n t ≤ b) : (codec e t b).Covers t := by
  intro S hs
  have ht : (indices e S).length ≤ t := by rwa [indices_length]
  have ha := indices_pairwise e S
  have hh := indices_bound e S
  simp only [codec,word_pack ha hh ht hb,unpack_pack ha hh ht,reports_indices]

/-- A count up to the cap and the current word. -/
abbrev State (t b : ℕ) := Fin (t + 1) × Fin (2 ^ b)

/-- Initial state for an empty stream. -/
def initial (t b : ℕ) : State t b := (0,word b 0)

/-- Process a new index, in increasing order, saturating at the cap. -/
def update (n : ℕ) (s : State t b) (i : ℕ) : State t b :=
  if h : s.1.val < t then
    (⟨s.1.val + 1, Nat.succ_lt_succ h⟩,word b (s.2.val + Nat.chooseFast n s.1.val +
      Nat.chooseFast i (s.1.val + 1))) else s

/-- The count and the entire message after any prefix within budget.
The list `xs` is in decreasing order, so `xs.reverse` arrives in increasing order. -/
theorem streaming {xs : List ℕ} (hs : xs.Pairwise (· > ·)) (hn : ∀ i ∈ xs, i < n)
    (ht : xs.length ≤ t) (hb : bits n t ≤ b) :
    let s := xs.reverse.foldl (update n) (initial t b)
    s.1.val = xs.length ∧ s.2.val = pack n xs := by
  induction xs with
  | nil => simp [initial,pack,offset,row,rank,word]
  | cons i xs ih =>
    have hl : xs.length < t := ht
    have hh := ih (List.pairwise_cons.mp hs).2 (fun j hj => hn j (by simp [hj])) hl.le
    simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    dsimp only at *
    rw [update,dite_eq_left (by rw [hh.1]; exact hl)]
    simp only [hh.1,hh.2,List.length_cons,true_and]
    rw [show pack n xs + Nat.chooseFast n xs.length + Nat.chooseFast i (xs.length + 1) =
        pack n (i::xs) by
      rw [pack,pack,rank,List.length_cons,offset_succ]; omega]
    exact word_pack hs hn ht hb

/-- The ordered stream produces precisely the message used by the batch code. -/
theorem stream_send (e : X ≃ Fin n) (S : Finset X) (ht : S.card ≤ t) (hb : bits n t ≤ b) :
    ((indices e S).reverse.foldl (update n) (initial t b)).2 = (codec e t b).send S := by
  have ha := indices_pairwise e S
  have hn := indices_bound e S
  have hl := (indices_length e S).trans_le ht
  exact Fin.ext ((streaming ha hn hl hb).2.trans (word_pack ha hn hl hb).symm)

/-- Save the counter between events by recovering it on demand. -/
def updateWord (n t : ℕ) (s : Fin (2 ^ b)) (i : ℕ) : Fin (2 ^ b) :=
  let k := locate (offset n) s.val (t + 1)
  if k < t then word b (s.val + Nat.chooseFast n k + Nat.chooseFast i (k + 1)) else s

/-- A `b`-bit rolling word alone suffices for an ordered stream. -/
theorem streaming_word {xs : List ℕ} (hs : xs.Pairwise (· > ·)) (hn : ∀ i ∈ xs, i < n)
    (ht : xs.length ≤ t) (hb : bits n t ≤ b) :
    (xs.reverse.foldl (updateWord n t) (word b 0)).val = pack n xs := by
  induction xs with
  | nil => simp [pack,offset,row,rank,word]
  | cons i xs ih =>
    have hl : xs.length < t := ht
    have ha := (List.pairwise_cons.mp hs).2
    have h₀ : ∀ j ∈ xs, j < n := fun j hj => hn j (by simp [hj])
    have hh := ih ha h₀ hl.le
    have he : locate (offset n) (pack n xs) (t + 1) = xs.length :=
      locate_eq (offset_mono n) (Nat.le_add_right _ _)
        (by rw [offset_volume]; exact pack_bound ha h₀ le_rfl) (Nat.lt_succ_of_le hl.le)
    simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,updateWord,
      hh,he,ite_eq_left hl]
    rw [show pack n xs + Nat.chooseFast n xs.length + Nat.chooseFast i (xs.length + 1) =
        pack n (i::xs) by
      rw [pack,pack,rank,List.length_cons,offset_succ]; omega]
    exact word_pack hs hn ht hb

/-- The in-place encoder and the batch encoder agree throughout the covered region. -/
theorem stream_word_send (e : X ≃ Fin n) (S : Finset X) (ht : S.card ≤ t)
    (hb : bits n t ≤ b) :
    (indices e S).reverse.foldl (updateWord n t) (word b 0) = (codec e t b).send S := by
  have ha := indices_pairwise e S
  have hn := indices_bound e S
  have hl := (indices_length e S).trans_le ht
  exact Fin.ext ((streaming_word ha hn hl hb).trans (word_pack ha hn hl hb).symm)

/-- A fixed message obtained by the counter-free recurrence, including
the case in which the input overflows the cap. -/
def streamCodec (e : X ≃ Fin n) (t b : ℕ) : Code X b where
  send S := (indices e S).reverse.foldl (updateWord n t) (word b 0)
  read := (codec e t b).read

theorem stream_covers (e : X ≃ Fin n) (hb : bits n t ≤ b) :
    (streamCodec e t b).Covers t := by
  intro S hs
  simp only [streamCodec,stream_word_send e S hs hb,covers e hb S hs]

/-- The faster streaming implementation with a separate counter. -/
def counterCodec (e : X ≃ Fin n) (t b : ℕ) : Code X b where
  send S := ((indices e S).reverse.foldl (update n) (initial t b)).2
  read := (codec e t b).read

theorem counter_covers (e : X ≃ Fin n) (hb : bits n t ≤ b) :
    (counterCodec e t b).Covers t := by
  intro S hs
  simp only [counterCodec,stream_send e S hs hb,covers e hb S hs]

end SparseReports.Enumerative
