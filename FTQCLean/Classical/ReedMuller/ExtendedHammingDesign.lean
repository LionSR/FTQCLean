/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.GolayDesign
import FTQCLean.Classical.ReedMuller.McEliece

/-!
# Steiner systems from binary codes, and `S(3, 4, 8)` from the extended Hamming code

**Codewords of fixed weight forming a Steiner system** (`BinaryDesign.steiner_blocks`). Let `C`
be a binary linear code of minimum weight `≥ d`, and `B` the supports of its words of weight
`w`. If `2 (w - t) < d`, two such supports cannot share `t` points: the sum of the two words
would be a nonzero codeword of weight `≤ 2 (w - t)`. If moreover `|B| C(w, t) ≥ C(n, t)`, then
by counting every `t`-set lies in exactly one block, so `B` is a Steiner system `S(t, w, n)`.

**The extended Hamming code** `R(1, 3)` is a doubly-even self-dual `[8, 4, 4]` code
(`ReedMuller.dual_reedMuller`, `ReedMuller.four_dvd_hammingNorm`). Its weights lie in
`{0, 4, 8}`, so it has `14` words of weight `4` (`ExtendedHammingDesign.A_four`), and since
`14 · C(4, 3) = C(8, 3)` their supports form a Steiner system `S(3, 4, 8)`
(`ExtendedHammingDesign.steiner`, `ExtendedHammingDesign.exists_steiner_system_3_4_8`).

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 2, §5 and
  Ch. 6, §4.
-/

open Finset Module LinearCode GolayDesign

namespace BinaryDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The supports of the codewords of weight `w`. -/
noncomputable def blocks (C : LinearCode (ZMod 2) ι) (w : ℕ) : Finset (Finset ι) :=
  ((words C).filter fun c => hammingNorm c = w).image supp

theorem card_blocks (C : LinearCode (ZMod 2) ι) (w : ℕ) : #(blocks C w) = A C w := by
  rw [blocks, A]
  exact card_image_of_injective _ supp_injective

theorem card_of_mem_blocks {C : LinearCode (ZMod 2) ι} {w : ℕ} {b : Finset ι}
    (hb : b ∈ blocks C w) : #b = w := by
  simp only [blocks, mem_image, mem_filter, mem_words] at hb
  obtain ⟨c, ⟨_, hw⟩, rfl⟩ := hb
  rw [card_supp, hw]

/-- **The supports of the weight-`w` codewords form a Steiner system `S(t, w, n)`** when
`2 (w - t) < d` and `A_w C(w, t) ≥ C(n, t)`. -/
theorem steiner_blocks {C : LinearCode (ZMod 2) ι} {d w t : ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) (hlt : 2 * (w - t) < d)
    (hcount : (Fintype.card ι).choose t ≤ A C w * w.choose t) (T : Finset ι) (hT : #T = t) :
    ∃! b ∈ blocks C w, T ⊆ b := by
  refine steiner_of_count _ (fun b hb => card_of_mem_blocks hb)
    (fun b hb b' hb' S hS hSb hSb' => ?_) (by rwa [card_blocks]) T hT
  simp only [blocks, mem_image, mem_filter, mem_words] at hb hb'
  obtain ⟨c, ⟨hc, hw⟩, rfl⟩ := hb
  obtain ⟨c', ⟨hc', hw'⟩, rfl⟩ := hb'
  rw [eq_of_subset hd hlt hc hc' hw hw' hS hSb hSb']

/-- The all-ones word is the only word of full weight. -/
theorem A_card {C : LinearCode (ZMod 2) ι} (hsd : C.IsSelfDual)
    (h4 : ∀ x ∈ C, 4 ∣ hammingNorm x) : A C (Fintype.card ι) = 1 := by
  rw [A, card_eq_one]
  refine ⟨1, ?_⟩
  ext c
  simp only [mem_filter, mem_words, mem_singleton]
  constructor
  · rintro ⟨_, hc⟩
    have hw := hammingNorm_add_one c
    rw [hc, Nat.sub_self, hammingNorm_eq_zero] at hw
    rw [← add_one_add_one c, hw, zero_add]
  · rintro rfl
    refine ⟨one_mem hsd h4, ?_⟩
    have hw := hammingNorm_add_one (0 : ι → ZMod 2)
    rw [zero_add, hammingNorm_zero, Nat.sub_zero] at hw
    exact hw

end BinaryDesign

namespace ExtendedHammingDesign

open ReedMuller BinaryDesign

theorem isSelfDual : (reedMuller 1 3).IsSelfDual := dual_reedMuller 1 1

theorem four_dvd {x : (Fin 3 → ZMod 2) → ZMod 2} (hx : x ∈ reedMuller 1 3) :
    4 ∣ hammingNorm x :=
  four_dvd_hammingNorm (by norm_num) (by norm_num) hx

theorem card_index : Fintype.card (Fin 3 → ZMod 2) = 8 := by simp

theorem four_le {x : (Fin 3 → ZMod 2) → ZMod 2} (hx : x ∈ reedMuller 1 3) (hne : x ≠ 0) :
    4 ≤ hammingNorm x := by
  obtain ⟨k, hk⟩ := four_dvd hx
  have : hammingNorm x ≠ 0 := by rwa [Ne, hammingNorm_eq_zero]
  omega

theorem weight_mem {x : (Fin 3 → ZMod 2) → ZMod 2} (hx : x ∈ reedMuller 1 3) :
    hammingNorm x ∈ ({0, 4, 8} : Finset ℕ) := by
  have hle : hammingNorm x ≤ 8 := card_index ▸ hammingNorm_le_card_fintype
  obtain ⟨k, hk⟩ := four_dvd hx
  simp only [mem_insert, mem_singleton]
  omega

/-- **The extended Hamming code has `14` words of weight `4`.** -/
theorem A_four : A (reedMuller 1 3) 4 = 14 := by
  have hW := card_words (reedMuller 1 3)
  rw [finrank_reedMuller_one] at hW
  have hsplit := card_eq_sum_card_fiberwise (f := hammingNorm) (t := ({0, 4, 8} : Finset ℕ))
    fun c hc => weight_mem (mem_words.1 hc)
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton] at hsplit
  have h0 : A (reedMuller 1 3) 0 = 1 := A_zero
  have h8 := A_card isSelfDual fun x hx => four_dvd hx
  rw [card_index] at h8
  simp only [A] at h0 h8
  rw [hW] at hsplit
  unfold A
  omega

/-- **The weight-`4` words of the extended Hamming code form a Steiner system `S(3, 4, 8)`.** -/
theorem steiner (T : Finset (Fin 3 → ZMod 2)) (hT : #T = 3) :
    ∃! b ∈ blocks (reedMuller 1 3) 4, T ⊆ b :=
  steiner_blocks (d := 4) (fun x hx hne => four_le hx hne) (by norm_num)
    (by rw [card_index, A_four]; decide) T hT

/-- **A Steiner system `S(3, 4, 8)` exists.** -/
theorem exists_steiner_system_3_4_8 :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (B : Finset (Finset X)),
      Fintype.card X = 8 ∧ #B = 14 ∧ (∀ b ∈ B, #b = 4) ∧
        ∀ T : Finset X, #T = 3 → ∃! b ∈ B, T ⊆ b :=
  ⟨Fin 3 → ZMod 2, inferInstance, inferInstance, blocks (reedMuller 1 3) 4, card_index,
    by rw [card_blocks, A_four], fun _ hb => card_of_mem_blocks hb, steiner⟩

end ExtendedHammingDesign
