/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Linear
import Mathlib.Order.WellFounded

/-!
# Syndrome decoding of linear codes

A decoder of a linear code with parity-check matrix `H` is a function from syndromes to error
estimates: the received word `y` is corrected to `y - δ (H *ᵥ y)`. The decoder is correct on a
set `E` of errors if it returns `e` on the syndrome of every `e ∈ E`. This is the form in
which classical decoding enters the processing of measured syndromes in fault-tolerant
protocols: the decoder is a plain function of the syndrome and its correctness is one
hypothesis.

The file also defines coset leaders and the minimum-weight decoder, which returns a word of
least weight with the given syndrome, and states that it corrects `t` errors whenever
`2 * t + 1` is at most the distance.

Source: Gottesman, Section 4.2.1 and 4.2.2 (Definition 4.6, the proof of Theorem 4.6, and the
text on syndromes and cosets), used again in Section 12.1.

## Main definitions

* `LinearCode.IsSyndromeDecoder H E δ`: `δ` returns each error of `E` from its syndrome.
* `LinearCode.IsCosetLeader C e`: `e` has least weight in its coset of `C`.
* `LinearCode.minWeightDecoder H`: a syndrome decoder returning a coset leader.

## Main statements

* `LinearCode.exists_isSyndromeDecoder_iff`: a syndrome decoder for `E` exists if and only if
  distinct errors of `E` have distinct syndromes (Theorem 4.6).
* `LinearCode.IsSyndromeDecoder.sub_apply_mulVec_add`: correctness of decoding.
* `LinearCode.isSyndromeDecoder_minWeightDecoder`: bounded-distance decoding.
-/

open Finset Function Module Matrix

namespace LinearCode

variable {K ι κ : Type*} [Field K] [Fintype ι]

/-! ### Syndrome decoders -/

/-- The function `δ` from syndromes to words is a syndrome decoder for the set `E` of errors:
it returns each error of `E` from its syndrome (Gottesman, proof of Theorem 4.6, p. 65). -/
def IsSyndromeDecoder (H : Matrix κ ι K) (E : Set (ι → K)) (δ : (κ → K) → ι → K) : Prop :=
  ∀ e ∈ E, δ (H *ᵥ e) = e

/-- Decoding with a syndrome decoder: a codeword corrupted by an error of `E` is recovered by
subtracting the error estimated from the syndrome. -/
theorem IsSyndromeDecoder.sub_apply_mulVec_add {H : Matrix κ ι K} {E : Set (ι → K)}
    {δ : (κ → K) → ι → K} (hδ : IsSyndromeDecoder H E δ) {x e : ι → K} (hx : x ∈ ofCheck H)
    (he : e ∈ E) : x + e - δ (H *ᵥ (x + e)) = x := by
  rw [mulVec_add_of_mem_ofCheck hx, hδ e he, add_sub_cancel_right]

theorem IsSyndromeDecoder.mono {H : Matrix κ ι K} {E E' : Set (ι → K)} {δ : (κ → K) → ι → K}
    (hδ : IsSyndromeDecoder H E δ) (h : E' ⊆ E) : IsSyndromeDecoder H E' δ :=
  fun e he => hδ e (h he)

/-- A syndrome decoder for `E` exists if and only if distinct errors of `E` have distinct
syndromes (Gottesman, Theorem 4.6, p. 65, and Theorem 4.13, p. 70: condition (iii) and the
decoder built from it). -/
theorem exists_isSyndromeDecoder_iff (H : Matrix κ ι K) (E : Set (ι → K)) :
    (∃ δ, IsSyndromeDecoder H E δ) ↔ ∀ e ∈ E, ∀ f ∈ E, H *ᵥ e = H *ᵥ f → e = f := by
  classical
  constructor
  · rintro ⟨δ, hδ⟩ e he f hf h
    rw [← hδ e he, ← hδ f hf, h]
  · intro h
    refine ⟨fun s => if hs : ∃ e ∈ E, H *ᵥ e = s then hs.choose else 0, fun e he => ?_⟩
    have hs : ∃ e' ∈ E, H *ᵥ e' = H *ᵥ e := ⟨e, he, rfl⟩
    change (if hs : ∃ e' ∈ E, H *ᵥ e' = H *ᵥ e then hs.choose else 0) = e
    rw [dite_eq_left hs]
    exact h _ hs.choose_spec.1 e he hs.choose_spec.2

/-! ### Coset leaders and minimum-weight decoding -/

section MinWeight

variable [DecidableEq K]

/-- The word `e` is a coset leader of the code `C`: it has the least weight among the words of
its coset `e + C`. -/
def IsCosetLeader (C : LinearCode K ι) (e : ι → K) : Prop :=
  ∀ f : ι → K, f - e ∈ C → hammingNorm e ≤ hammingNorm f

/-- A word of weight `t` with `2 * t + 1` at most the distance is the unique coset leader of
its coset: every other word of the coset has larger weight
(Gottesman, Proposition 4.1, p. 63, for linear codes and syndrome decoding). -/
theorem hammingNorm_lt_of_sub_mem (C : LinearCode K ι) {e f : ι → K} (hf : f - e ∈ C)
    (hne : f ≠ e)
    (he : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set (ι → K))) :
    hammingNorm e < hammingNorm f := by
  have h1 := ClassicalCode.minDist_le_hammingDist hf C.zero_mem (sub_ne_zero.2 hne)
  rw [hammingDist_zero_right, sub_eq_neg_add, ← hammingDist_eq_hammingNorm,
    hammingDist_comm] at h1
  have h2 : hammingDist f e ≤ hammingNorm f + hammingNorm e := by
    simpa [hammingDist_zero_right, hammingDist_zero_left] using hammingDist_triangle f 0 e
  have h3 : 2 * hammingNorm e + 1 ≤ hammingDist f e := by exact_mod_cast he.trans h1
  omega

/-- The minimum-weight decoder: a word of least weight among the words with syndrome `s`, and
zero if `s` is not a syndrome. -/
noncomputable def minWeightDecoder (H : Matrix κ ι K) (s : κ → K) : ι → K :=
  open Classical in
  if hs : ∃ e, H *ᵥ e = s then argminOn hammingNorm {e | H *ᵥ e = s} hs else 0

theorem mulVec_minWeightDecoder {H : Matrix κ ι K} {s : κ → K} (hs : ∃ e, H *ᵥ e = s) :
    H *ᵥ minWeightDecoder H s = s := by
  rw [minWeightDecoder, dite_eq_left hs]
  exact argminOn_mem hammingNorm {e | H *ᵥ e = s} hs

theorem hammingNorm_minWeightDecoder_le {H : Matrix κ ι K} {s : κ → K} {e : ι → K}
    (he : H *ᵥ e = s) : hammingNorm (minWeightDecoder H s) ≤ hammingNorm e := by
  rw [minWeightDecoder, dite_eq_left ⟨e, he⟩]
  exact argminOn_le hammingNorm {e | H *ᵥ e = s} he

/-- The minimum-weight decoder returns a coset leader. -/
theorem isCosetLeader_minWeightDecoder (H : Matrix κ ι K) (e : ι → K) :
    IsCosetLeader (ofCheck H) (minWeightDecoder H (H *ᵥ e)) := by
  intro f hf
  refine hammingNorm_minWeightDecoder_le ?_
  rw [sub_mem_ofCheck_iff, mulVec_minWeightDecoder ⟨e, rfl⟩] at hf
  exact hf

/-- Bounded-distance decoding: the minimum-weight decoder corrects every error of weight at
most `t` as soon as `2 * t + 1` is at most the distance of the code
(Gottesman, Proposition 4.1, p. 63, and Theorem 4.6, p. 65). -/
theorem isSyndromeDecoder_minWeightDecoder (H : Matrix κ ι K) {t : ℕ}
    (ht : ((2 * t + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (ofCheck H : Set (ι → K))) :
    IsSyndromeDecoder H {e | hammingNorm e ≤ t} (minWeightDecoder H) := by
  intro e he
  by_contra hne
  have h1 : minWeightDecoder H (H *ᵥ e) - e ∈ ofCheck H := by
    rw [sub_mem_ofCheck_iff, mulVec_minWeightDecoder ⟨e, rfl⟩]
  have he' : hammingNorm e ≤ t := he
  have h2 : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (ofCheck H : Set (ι → K)) :=
    le_trans (by exact_mod_cast (by omega : 2 * hammingNorm e + 1 ≤ 2 * t + 1)) ht
  have h3 := hammingNorm_lt_of_sub_mem (ofCheck H) h1 hne h2
  have h4 := hammingNorm_minWeightDecoder_le (H := H) (e := e) rfl
  omega

end MinWeight

end LinearCode
