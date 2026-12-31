/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.QuantumGolay

/-!
# The weight distribution of the binary Golay code

The binary Golay code `G = gen 23 g`, a `[23, 12, 7]` code, has weight distribution
(`CyclicCode.GolayWeights.weights`)

| weight | 0 | 7 | 8 | 11 | 12 | 15 | 16 | 23 |
|---|---|---|---|---|---|---|---|---|
| count | 1 | 253 | 506 | 1288 | 1288 | 506 | 253 | 1 |

* Words of even parity have weight `≡ 0 (mod 4)`, words of odd parity weight `≡ 3 (mod 4)`
  (`CyclicCode.QR.four_dvd_hammingNorm`, `CyclicCode.QR.hammingNorm_mod_four_of_odd`), and the
  all-ones word lies in `G`, so `A_w = A_{23 - w}` and the weights lie in
  `{0, 7, 8, 11, 12, 15, 16, 23}`.
* Extension by parity maps the words of weight `7` and `8` onto the `759` octads of the extended
  code (`GolayDesign.card_octads`), so `A₇ + A₈ = 759`.
* The total count `2^{12}` and the second Pless moment (`LinearCode.four_mul_sum_hammingNorm_sq`)
  then determine everything.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 2, §6 and
  Ch. 20, §2.
-/

open Polynomial Finset Module

namespace CyclicCode.GolayWeights

open QR LinearCode GolayDesign

variable {L : Type*} [Field L] [Algebra F2 L] {α : L} {g : F2[X]}

theorem hneg : ¬IsSquare (-1 : ZMod 23) := by
  rw [ZMod.exists_sq_eq_neg_one_iff]
  norm_num

/-- **The weights of the Golay code.** -/
theorem weight_mem (hα : IsPrimitiveRoot α 23) (hg : g.map (algebraMap F2 L) = qrPoly 23 α)
    {c : ZMod 23 → F2} (hc : c ∈ gen 23 g) :
    hammingNorm c ∈ ({0, 7, 8, 11, 12, 15, 16, 23} : Finset ℕ) := by
  have hle : hammingNorm c ≤ 23 := by
    have := hammingNorm_le_card_fintype (x := c)
    simpa using this
  have h1 : (1 : ZMod 23 → F2) ∈ gen 23 g := QuditQR.one_mem hα hg
  have hcomp := hammingNorm_add_one c
  rw [ZMod.card] at hcomp
  have hlow : hammingNorm c = 0 ∨ 7 ≤ hammingNorm c := by
    by_cases h : c = 0
    · simp [h]
    · exact Or.inr (golay_le_hammingNorm hα hg hc h)
  have hhigh : hammingNorm c = 23 ∨ hammingNorm c ≤ 16 := by
    by_cases h : c + 1 = 0
    · rw [h, hammingNorm_zero] at hcomp
      omega
    · have := golay_le_hammingNorm hα hg (add_mem hc h1) h
      omega
  simp only [mem_insert, mem_singleton]
  by_cases hs : ∑ i, c i = 0
  · obtain ⟨k, hk⟩ := four_dvd_hammingNorm hα hneg hg hc hs
    omega
  · have := hammingNorm_mod_four_of_odd hα (by norm_num) hg hc hs
    omega

/-- Complementation: `A_{23 - w} = A_w`. -/
theorem A_compl (hα : IsPrimitiveRoot α 23) (hg : g.map (algebraMap F2 L) = qrPoly 23 α)
    {w : ℕ} (hw : w ≤ 23) :
    weightDistribution (gen 23 g) (23 - w) = weightDistribution (gen 23 g) w := by
  have h1 : (1 : ZMod 23 → F2) ∈ gen 23 g := QuditQR.one_mem hα hg
  unfold weightDistribution
  refine card_nbij' (· + 1) (· + 1) (fun c hc => ?_) (fun c hc => ?_)
    (fun c _ => F2.vec_add_add_cancel c 1) (fun c _ => F2.vec_add_add_cancel c 1)
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_words] at hc ⊢
    refine ⟨add_mem hc.1 h1, ?_⟩
    rw [hammingNorm_add_one, ZMod.card, hc.2]
    omega
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_words] at hc ⊢
    refine ⟨add_mem hc.1 h1, ?_⟩
    rw [hammingNorm_add_one, ZMod.card, hc.2]

/-- **The words of weight `7` and `8` extend to the octads**: `A₇ + A₈ = 759`. -/
theorem A_seven_add_A_eight (hα : IsPrimitiveRoot α 23)
    (hg : g.map (algebraMap F2 L) = qrPoly 23 α) :
    weightDistribution (gen 23 g) 7 + weightDistribution (gen 23 g) 8 = 759 := by
  obtain ⟨hk, hsd, h4, h8⟩ := extendedGolay_spec hα hg
  have h759 := card_octads (by simp) hk hsd h4 h8
  have himage : ((words (gen 23 g)).filter fun c => hammingNorm c = 7 ∨ hammingNorm c = 8).image
      (extend 23) = (words (extCode 23 g)).filter fun x => hammingNorm x = 8 := by
    ext x
    simp only [mem_image, mem_filter, mem_words]
    constructor
    · rintro ⟨c, ⟨hc, hw⟩, rfl⟩
      refine ⟨Submodule.mem_map_of_mem hc, ?_⟩
      rw [hammingNorm_extend]
      by_cases hs : ∑ i, c i = 0
      · obtain ⟨k, hk⟩ := four_dvd_hammingNorm hα hneg hg hc hs
        rw [ite_eq_left hs]
        omega
      · have := hammingNorm_mod_four_of_odd hα (by norm_num) hg hc hs
        rw [ite_eq_right hs]
        omega
    · rintro ⟨hx, hw⟩
      obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hx
      refine ⟨c, ⟨hc, ?_⟩, rfl⟩
      rw [hammingNorm_extend] at hw
      split_ifs at hw <;> omega
  rw [weightDistribution, ← himage, card_image_of_injective _ extend_injective, filter_or,
    card_union_of_disjoint (disjoint_filter.2 fun c _ h h' => by omega)] at h759
  exact h759

/-- **The weight distribution of the binary Golay code**: `A₇ = 253`, `A₈ = 506`,
`A₁₁ = 1288`. -/
theorem weights (hα : IsPrimitiveRoot α 23) (hg : g.map (algebraMap F2 L) = qrPoly 23 α) :
    weightDistribution (gen 23 g) 7 = 253 ∧ weightDistribution (gen 23 g) 8 = 506 ∧
        weightDistribution (gen 23 g) 11 = 1288 ∧
      weightDistribution (gen 23 g) 12 = 1288 := by
  have hW := card_words (gen 23 g)
  rw [QuditQR.finrank_gen hα hg, show 23 - #(Q 23) = 12 by
    have := two_mul_card_Q (p := 23) (by norm_num); omega] at hW
  have hsum : ∀ f : ℕ → ℕ, ∑ c ∈ words (gen 23 g), f (hammingNorm c) =
      f 0 * weightDistribution (gen 23 g) 0 + f 7 * weightDistribution (gen 23 g) 7 +
      f 8 * weightDistribution (gen 23 g) 8 +
        f 11 * weightDistribution (gen 23 g) 11 + f 12 * weightDistribution (gen 23 g) 12 +
            f 15 * weightDistribution (gen 23 g) 15 +
        f 16 * weightDistribution (gen 23 g) 16 + f 23 * weightDistribution (gen 23 g) 23 := by
    intro f
    rw [← sum_fiberwise_of_maps_to (g := hammingNorm) (t := {0, 7, 8, 11, 12, 15, 16, 23})
      fun c hc => weight_mem hα hg (mem_words.1 hc)]
    have : ∀ w, ∑ c ∈ (words (gen 23 g)).filter (fun c => hammingNorm c = w),
        f (hammingNorm c) = f w * weightDistribution (gen 23 g) w := by
      intro w
      rw [sum_congr rfl fun c hc => by rw [(mem_filter.1 hc).2], sum_const, smul_eq_mul,
          weightDistribution,
        mul_comm]
    simp only [this]
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton]
    ring
  have hdual : NoSmallDual (gen 23 g) := noSmallDual_of_le_hammingNorm fun x hx hne => by
    have := golay_le_hammingNorm hα hg (QuditQR.dual_le hα hg (by norm_num) hx) hne
    omega
  have hm2 := four_mul_sum_hammingNorm_sq hdual
  have h0 := hsum fun _ => 1
  have h2 := hsum fun w => w ^ 2
  simp only [sum_const, smul_eq_mul, mul_one, one_mul] at h0
  rw [h2, hW, ZMod.card] at hm2
  rw [hW] at h0
  have hA0 : weightDistribution (gen 23 g) 0 = 1 := A_zero
  have hA23 : weightDistribution (gen 23 g) 23 = 1 := by
    have := A_compl hα hg (w := 0) (by norm_num)
    rw [hA0] at this
    exact this
  have hA16 := A_compl hα hg (w := 7) (by norm_num)
  have hA15 := A_compl hα hg (w := 8) (by norm_num)
  have hA12 := A_compl hα hg (w := 11) (by norm_num)
  have h78 := A_seven_add_A_eight hα hg
  norm_num at hA16 hA15 hA12
  rw [hA0, hA23, hA16, hA15, hA12] at h0 hm2
  norm_num at h0 hm2
  omega

end CyclicCode.GolayWeights
