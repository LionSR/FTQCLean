/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Pi

/-!
# One fault in the printed preparation of the encoded zero

Aharonov and Ben-Or prepare the encoded zero, the uniform superposition of the words of a linear
code `C`, by error correction of a uniformly random word. This is the fault-tolerant encoding
procedure for CSS codes in Section 4 of arXiv:quant-ph/9906129. Every letter of the word is
corrected separately: for each letter the syndrome of the whole word is computed again. Let one
letter of the word change while this is done. The letters that were treated before use one syndrome
and the others use another one.

`preparation_fault` says that this is not fault tolerant. Whatever error vector is chosen for each
syndrome, and in whatever order the letters are treated, there are a word and one change of one of
its letters after which the result has distance at least `D / 2 - 1` from `C`. Here `D` is a lower
bound for the distance of `C`. See `docs/paper-gaps/abo08_state_preparation.tex`.
-/

open Finset

namespace FTQCLean.AharonovBenOr.StatePreparation

variable {F I : Type*} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]

/-- A choice of an error vector for every syndrome of the code `C`. The syndrome of a word is its
coset. The word without its error vector is in `C`. -/
structure Decoder (C : Submodule F (I → F)) where
  error : (I → F) → I → F
  coset : ∀ x, ∀ c ∈ C, error (x + c) = error x
  corrects : ∀ x, x - error x ∈ C

/-- The word `x`, corrected letter by letter, if the letter `j` changes by `a` after the letters in
`T` have computed their syndromes. -/
def interrupted {C : Submodule F (I → F)} (r : Decoder C) (T : Finset I) (x : I → F) (j : I)
    (a : F) : I → F :=
  fun i => (x + Pi.single j a : I → F) i -
    if i ∈ T then r.error x i else r.error (x + Pi.single j a) i

variable {C : Submodule F (I → F)}

omit [Fintype I] [DecidableEq F] in
/-- The corrected word cannot be the same for all words: at some change of one letter it jumps to
another word of the code. -/
theorem Decoder.jumps [Finite I] (r : Decoder C) (hc : C ≠ ⊥) :
    ∃ x j a, x + Pi.single j a - r.error (x + Pi.single j a) ≠ x - r.error x := by
  let : Fintype I := Fintype.ofFinite I
  by_contra! h
  obtain ⟨c, hm, hn⟩ := C.ne_bot_iff.mp hc
  have hs (s : Finset I) (y : I → F) : (∑ j ∈ s, Pi.single j (y j)) -
      r.error (∑ j ∈ s, Pi.single j (y j)) = 0 - r.error 0 := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]
    | insert j s hj ih => rw [sum_insert hj, add_comm, h, ih]
  have h₁ := hs univ c
  have h₂ := r.coset 0 c hm
  rw [univ_sum_single c, ← zero_add c, h₂] at h₁
  exact hn (by simpa using h₁)

omit [Fintype I] [DecidableEq I] in
/-- If the elements of a set come one at a time, any number of them is present at some time. -/
theorem prefix_card (V : Finset I) {time : I → ℕ} (ht : Function.Injective time) {h : ℕ}
    (hh : h ≤ V.card) : ∃ t, (V.filter fun i => time i < t).card = h := by
  classical
  let g (t : ℕ) : ℕ := (V.filter fun i => time i < t).card
  have hstep (t : ℕ) : g (t + 1) ≤ g t + 1 := by
    have hu : (V.filter fun i => time i < t + 1) ⊆
        (V.filter fun i => time i < t) ∪ V.filter fun i => time i = t := by
      intro i hi
      have h₁ := (mem_filter.mp hi).2
      rcases Nat.lt_succ_iff_lt_or_eq.mp h₁ with h₂ | h₂
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hi).1, h₂⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hi).1, h₂⟩)
    have h₁ : (V.filter fun i => time i = t).card ≤ 1 :=
      card_le_one.mpr fun a ha b hb =>
        ht ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    exact (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add_left h₁ _))
  have hlast : g (V.sup time + 1) = V.card :=
    congrArg card (filter_true_of_mem fun i hi => Nat.lt_succ_of_le (le_sup hi))
  have hex : ∃ t, h ≤ g t := ⟨_, hh.trans hlast.ge⟩
  refine ⟨Nat.find hex, le_antisymm ?_ (Nat.find_spec hex)⟩
  rcases hf : Nat.find hex with _ | t
  · exact (card_eq_zero.mpr (filter_false_of_mem fun i _ => Nat.not_lt_zero _)).le.trans
      (Nat.zero_le _)
  have hlt : g t < h := not_le.mp (Nat.find_min hex (hf ▸ Nat.lt_succ_self t))
  exact (hstep t).trans hlt

/-- The change of one letter during the preparation leaves many errors, for every choice of the
error vectors. `time j i` is the time at which the letter `j` is read for the correction of the
letter `i`. The word that results has distance at least `D / 2 - 1` from every word of the code. -/
theorem preparation_fault (r : Decoder C) (hc : C ≠ ⊥) {D : ℕ}
    (hD : ∀ c ∈ C, c ≠ 0 → D ≤ hammingNorm c) (time : I → I → ℕ)
    (ht : ∀ j, Function.Injective (time j)) :
    ∃ x j a t, ∀ z ∈ C,
      D / 2 ≤ hammingDist z (interrupted r (univ.filter fun i => time j i < t) x j a) + 1 := by
  obtain ⟨x, j, a, hj⟩ := r.jumps hc
  let u : I → F := x + Pi.single j a - r.error (x + Pi.single j a)
  let s : I → F := x - r.error x
  have hu : u ∈ C := r.corrects _
  have hs : s ∈ C := r.corrects _
  have far {y z : I → F} (hy : y ∈ C) (hz : z ∈ C) (hn : y ≠ z) : D ≤ hammingDist y z := by
    rw [hammingDist_eq_hammingNorm]
    exact hD _ (by simpa [sub_eq_neg_add] using C.sub_mem hz hy)
      (by simpa [neg_add_eq_zero, sub_eq_zero] using hn)
  let V : Finset I := univ.filter fun i => u i ≠ s i
  have hV : D ≤ V.card := far hu hs hj
  obtain ⟨t, hT⟩ := prefix_card V (ht j) ((Nat.div_le_self D 2).trans hV)
  let T : Finset I := univ.filter fun i => time j i < t
  let w : I → F := fun i => if i ∈ T then s i else u i
  have huw : hammingDist u w = D / 2 := by
    rw [← hT]
    refine congrArg card (ext fun i => ?_)
    by_cases hi : i ∈ T <;> simp_all [w, V, T, and_comm]
  have hone : hammingDist w (interrupted r T x j a) ≤ 1 := by
    refine (card_le_card (t := {j}) fun i hi => ?_).trans (card_singleton j).le
    have h₁ := (mem_filter.mp hi).2
    by_contra hn
    refine h₁ ?_
    have h₀ : (Pi.single j a : I → F) i = 0 := by
      rw [Pi.single_eq_of_ne (mt mem_singleton.mpr hn)]
    by_cases hi : i ∈ T <;> simp [w, interrupted, hi, s, u, h₀]
  refine ⟨x, j, a, t, fun z hz => ?_⟩
  have hw : D / 2 ≤ hammingDist z w := by
    by_cases he : z = u
    · rw [he, huw]
    have h₁ := far hz hu he
    have h₂ := hammingDist_triangle z w u
    rw [hammingDist_comm w u, huw] at h₂
    omega
  exact hw.trans ((hammingDist_triangle z (interrupted r T x j a) w).trans
    (Nat.add_le_add_left (hammingDist_comm w _ ▸ hone) _))

end FTQCLean.AharonovBenOr.StatePreparation
