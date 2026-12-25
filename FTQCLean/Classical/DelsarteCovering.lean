/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.AssmusMattson
import FTQCLean.Classical.BinaryMacWilliams
import FTQCLean.Classical.PerfectCodeDesign

/-!
# Delsarte's bound on the covering radius

**Theorem** (`DelsarteCovering.covers`). The covering radius of a binary linear code `C` is at
most the number `s` of distinct nonzero weights of its dual.

**Proof.** Suppose a word `z` lies at distance `> s` from every codeword. For `j ≤ s`, the twisted
binomial moment `∑_{u ∈ C^⊥} C(wt u, j) (-1)^{u · z}` vanishes
(`DelsarteCovering.sum_choose_mul_sgn`): writing `2^j [S ⊆ supp u] = ∏_{i ∈ S} (1 - (-1)^{u_i})`
and expanding the product, it becomes a signed sum of the character sums
`∑_{u ∈ C^⊥} (-1)^{u · (z + 1_R)}` with `|R| ≤ j`, each of which is `0` because
`z + 1_R ∉ C`. Grouping by weight, the function `M(w) = ∑_{wt u = w} (-1)^{u · z}` on the `s + 1`
weights of `C^⊥` has vanishing binomial moments of orders `0, …, s`, so it is zero
(`AssmusMattson.eq_zero_of_sum_choose`). But `M(0) = 1`.

For a doubly-even self-dual `[24, 12, 8]` code the nonzero weights are among `8, 12, 16, 24`, so
its covering radius is at most `4` (`DelsarteCovering.golay_covers`); with the sphere-covering
bound it is exactly `4` (`DelsarteCovering.golay_coveringRadius`).

## References

* P. Delsarte, *Four fundamental parameters of a code and their combinatorial significance*,
  Inform. and Control 23 (1973).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 6, §6,
  Theorem 21.
-/

open Finset Module GolayDesign ClassicalCode

namespace LinearCode.DelsarteCovering

open AssmusMattson

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `2^{|S|} [S ⊆ supp u] = ∏_{i ∈ S} (1 - (-1)^{u_i})`. -/
theorem prod_one_sub_sgn (S : Finset ι) (u : ι → ZMod 2) :
    ∏ i ∈ S, (1 - sgn (u i)) = (2 : ℂ) ^ #S * if S ⊆ supp u then 1 else 0 := by
  by_cases h : S ⊆ supp u
  · simp only [h, ite_true, mul_one]
    rw [← prod_const]
    refine prod_congr rfl fun i hi => ?_
    have := h hi
    simp only [supp, mem_filter, mem_univ, true_and] at this
    rw [F2.eq_one_of_ne_zero this, sgn_one]
    ring
  · simp only [h, ite_false, mul_zero]
    obtain ⟨i, hiS, hi⟩ := not_subset.1 h
    refine prod_eq_zero hiS ?_
    simp only [supp, mem_filter, mem_univ, true_and, not_not] at hi
    rw [hi, sgn_zero, sub_self]

/-- Expanding `∏_{i ∈ S} (1 - (-1)^{u_i})`. -/
theorem prod_one_sub_sgn_eq_sum (S : Finset ι) (u : ι → ZMod 2) :
    ∏ i ∈ S, (1 - sgn (u i)) =
      ∑ R ∈ S.powerset, (-1) ^ #R * sgn (u ⬝ᵥ PerfectCode.ind R) := by
  have h : ∀ i ∈ S, (1 - sgn (u i)) = -sgn (u i) + 1 := fun _ _ => by ring
  rw [prod_congr rfl h, prod_add]
  refine sum_congr rfl fun R _ => ?_
  rw [prod_const_one, mul_one, prod_neg, ← sgn_sum]
  congr 2
  simp only [dotProduct, PerfectCode.ind, mul_ite, mul_one, mul_zero]
  rw [sum_ite_mem, univ_inter]

/-- **Twisted binomial moments vanish far from the code.** If `z` is at distance `> j` from every
codeword of `C`, then `∑_{u ∈ C^⊥} C(wt u, j) (-1)^{u · z} = 0`. -/
theorem sum_choose_mul_sgn {C : LinearCode (ZMod 2) ι} {z : ι → ZMod 2} {j : ℕ}
    (hz : ∀ c ∈ C, j < hammingDist z c) :
    ∑ u ∈ words C.dual, ((hammingNorm u).choose j : ℂ) * sgn (u ⬝ᵥ z) = 0 := by
  have hcount : ∀ u : ι → ZMod 2, ((hammingNorm u).choose j : ℂ) =
      ∑ S ∈ (univ : Finset ι).powersetCard j, if S ⊆ supp u then 1 else 0 := by
    intro u
    rw [sum_boole, ← card_supp, ← card_powersetCard]
    congr 2
    ext S
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    tauto
  have h2 : (2 : ℂ) ^ j *
      ∑ u ∈ words C.dual, ((hammingNorm u).choose j : ℂ) * sgn (u ⬝ᵥ z) = 0 := by
    simp_rw [hcount, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun S hS => ?_
    have hSj := (mem_powersetCard.1 hS).2
    have : ∀ u ∈ words C.dual, (2 : ℂ) ^ j * ((if S ⊆ supp u then 1 else 0) * sgn (u ⬝ᵥ z)) =
        ∑ R ∈ S.powerset, (-1) ^ #R * sgn (u ⬝ᵥ (PerfectCode.ind R + z)) := by
      intro u _
      rw [← mul_assoc, ← hSj, ← prod_one_sub_sgn, prod_one_sub_sgn_eq_sum, sum_mul]
      refine sum_congr rfl fun R _ => ?_
      rw [dotProduct_add, sgn_add, mul_assoc]
    rw [sum_congr rfl this, sum_comm]
    refine sum_eq_zero fun R hR => ?_
    have hnot : PerfectCode.ind R + z ∉ C := by
      intro hmem
      have h1 := hz _ hmem
      rw [hammingDist_eq_hammingNorm, show -z + (PerfectCode.ind R + z) = PerfectCode.ind R by
        abel, PerfectCode.hammingNorm_ind] at h1
      have := card_le_card (mem_powerset.1 hR)
      omega
    rw [← mul_sum, sum_sgn_dotProduct, dual_dual]
    simp [hnot]
  exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ two_ne_zero)

/-- The distinct nonzero weights of the dual code. -/
noncomputable def dualWeights (C : LinearCode (ZMod 2) ι) : Finset ℕ :=
  ((words C.dual).filter fun u => u ≠ 0).image hammingNorm

/-- **Delsarte's bound.** Every word lies within distance `s` of `C`, where `s` is the number of
distinct nonzero weights of `C^⊥`. -/
theorem covers (C : LinearCode (ZMod 2) ι) :
    Covers (C : Set (ι → ZMod 2)) #(dualWeights C) := by
  intro z
  by_contra hcon
  push Not at hcon
  set W := dualWeights C
  have h0W : 0 ∉ W := by
    simp only [W, dualWeights, mem_image, mem_filter]
    rintro ⟨u, ⟨_, hne⟩, hu⟩
    exact hne (hammingNorm_eq_zero.1 hu)
  set M : ℕ → ℂ := fun w => ∑ u ∈ (words C.dual).filter (hammingNorm · = w), sgn (u ⬝ᵥ z)
    with hM
  have hMout : ∀ w ∉ insert 0 W, M w = 0 := by
    intro w hw
    refine sum_eq_zero fun u hu => ?_
    exfalso
    obtain ⟨hu, huw⟩ := mem_filter.1 hu
    apply hw
    rcases eq_or_ne u 0 with rfl | hne
    · rw [hammingNorm_zero] at huw
      exact huw ▸ mem_insert_self _ _
    · exact mem_insert_of_mem (mem_image.2 ⟨u, mem_filter.2 ⟨hu, hne⟩, huw⟩)
  have hmom : ∀ i < #(insert 0 W), ∑ w ∈ insert 0 W, M w * (w.choose i : ℂ) = 0 := by
    intro i hi
    rw [card_insert_of_notMem h0W] at hi
    have hz : ∀ c ∈ C, i < hammingDist z c := fun c hc => by
      have := hcon c hc
      omega
    have key := sum_choose_mul_sgn hz
    have hsub : insert 0 W ⊆ range (Fintype.card ι + 1) := by
      intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · simp
      · simp only [W, dualWeights, mem_image, mem_filter] at hw
        obtain ⟨u, _, rfl⟩ := hw
        exact mem_range.2 (Nat.lt_succ_of_le hammingNorm_le_card_fintype)
    rw [sum_subset hsub fun w _ hw => by rw [hMout w hw, zero_mul]]
    rw [← sum_fiberwise_of_maps_to (g := hammingNorm) (t := range (Fintype.card ι + 1))
      fun u _ => mem_range.2 (Nat.lt_succ_of_le hammingNorm_le_card_fintype)] at key
    rw [← key]
    refine sum_congr rfl fun w _ => ?_
    rw [hM, sum_mul]
    exact sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2, mul_comm]
  have := eq_zero_of_sum_choose (insert 0 W) M hmom 0 (mem_insert_self _ _)
  have h1 : M 0 = 1 := by
    rw [hM]
    have : (words C.dual).filter (hammingNorm · = 0) = {0} := by
      ext u
      simp only [mem_filter, mem_words, hammingNorm_eq_zero, mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl
        exact ⟨C.dual.zero_mem, rfl⟩
    simp only
    rw [this, sum_singleton, zero_dotProduct, sgn_zero]
  rw [h1] at this
  exact one_ne_zero this

/-- Delsarte's bound in terms of the covering radius. -/
theorem coveringRadius_le (C : LinearCode (ZMod 2) ι) :
    coveringRadius (C : Set (ι → ZMod 2)) ≤ #(dualWeights C) :=
  ClassicalCode.coveringRadius_le (covers C)

omit [DecidableEq ι] in
/-- A doubly-even self-dual `[24, 12, 8]` code has covering radius at most `4`. -/
theorem golay_covers {C : LinearCode (ZMod 2) ι} (h24 : Fintype.card ι = 24)
    (hsd : C.IsSelfDual) (h4 : ∀ x ∈ C, 4 ∣ hammingNorm x)
    (h8 : ∀ x ∈ C, x ≠ 0 → 8 ≤ hammingNorm x) : Covers (C : Set (ι → ZMod 2)) 4 := by
  classical
  refine (covers C).mono ?_
  have hW : dualWeights C ⊆ {8, 12, 16, 24} := by
    intro v hv
    simp only [dualWeights, mem_image, mem_filter, mem_words] at hv
    obtain ⟨u, ⟨hu, hne⟩, rfl⟩ := hv
    rw [show C.dual = C from hsd] at hu
    have := weight_mem h24 hsd h4 h8 hu
    have h0 : hammingNorm u ≠ 0 := by rwa [Ne, hammingNorm_eq_zero]
    simp only [mem_insert, mem_singleton] at this ⊢
    omega
  exact (card_le_card hW).trans (by decide)

omit [DecidableEq ι] in
/-- **The extended Golay code has covering radius exactly `4`.** Delsarte's bound gives `≤ 4`; the
sphere-covering bound rules out `3`, since `2^{12} (1 + 24 + 276 + 2024) < 2^{24}`. -/
theorem golay_coveringRadius {C : LinearCode (ZMod 2) ι} (h24 : Fintype.card ι = 24)
    (hk : finrank (ZMod 2) C = 12) (hsd : C.IsSelfDual) (h4 : ∀ x ∈ C, 4 ∣ hammingNorm x)
    (h8 : ∀ x ∈ C, x ≠ 0 → 8 ≤ hammingNorm x) :
    coveringRadius (C : Set (ι → ZMod 2)) = 4 := by
  classical
  have hcoe : ((words C : Finset (ι → ZMod 2)) : Set (ι → ZMod 2)) = C := by
    ext x
    simp [mem_words]
  have hne : (C : Set (ι → ZMod 2)).Nonempty := ⟨0, C.zero_mem⟩
  have hnot : ¬ Covers (C : Set (ι → ZMod 2)) 3 := by
    intro h
    rw [← hcoe] at h
    have := ClassicalCode.sphere_covering_bound h
    rw [card_words, hk, ZMod.card, h24] at this
    have hball : hammingBallCard 2 24 3 = 2325 := by decide
    rw [hball] at this
    omega
  refine le_antisymm (ClassicalCode.coveringRadius_le (golay_covers h24 hsd h4 h8)) ?_
  by_contra hlt
  exact hnot ((covers_coveringRadius hne).mono (by omega))

end LinearCode.DelsarteCovering
