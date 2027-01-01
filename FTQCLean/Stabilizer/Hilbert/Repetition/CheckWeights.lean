/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Repetition.Basis

/-!
# Counting weight-two checks in a repetition basis

All rows are nonzero and even and no two have the same support.
Thus the number of links is exactly the number of rows of weight
two. A bound on the maximum column weight then forces a minimum
number of links.
-/

open Finset Matrix CSSCode

namespace HGP.RepBasis

variable {m d t : ℕ} {H K : Matrix (Fin m) (Fin (m + 1)) F2}

theorem independent (h : RepBasis H) : LinearIndependent F2 H.row := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  exact h.rank.symm.trans H.finrank_span_range_row.symm

theorem row_even (h : RepBasis H) (i : Fin m) : 2 ∣ hammingNorm (H.row i) := by
  have hu : H *ᵥ 1 = 0 :=
    (repetition_kernel (Eq.trans h (ofCheck_openRepCheck_eq_span m)) _).mpr (.inr rfl)
  have hp := congrFun hu i
  change H.row i ⬝ᵥ 1 = 0 at hp
  rw [dotProduct_one, sum_zmod_two_eq_hammingNorm, ZMod.natCast_eq_zero_iff] at hp
  exact hp

theorem two_or_four_le (h : RepBasis H) (i : Fin m) :
    hammingNorm (H.row i) = 2 ∨ 4 ≤ hammingNorm (H.row i) := by
  have hp := h.row_even i
  have hh : hammingNorm (H.row i) ≠ 0 := mt hammingNorm_eq_zero.mp (h.independent.ne_zero i)
  omega

theorem card_links (h : RepBasis H) :
    (links H).card = #{i | hammingNorm (H.row i) = 2} := by
  let S := univ.filter fun i => hammingNorm (H.row i) = 2
  have pick (i : Fin m) (hi : i ∈ S) :
      ∃ p ∈ links H, ∀ j, H i j ≠ 0 ↔ j ∈ p := by
    obtain ⟨a, b, hn, he⟩ := card_eq_two.mp (mem_filter.mp hi).2
    have hh (j) : H i j ≠ 0 ↔ j = a ∨ j = b := by
      have hj := Finset.ext_iff.mp he j
      rw [mem_filter, and_iff_right (mem_univ _), mem_insert, mem_singleton] at hj
      exact hj
    exact ⟨s(a, b), mem_links.mpr ⟨(a, b), rfl, hn, by rw [h.active]; simp, i, hh⟩,
      fun j => (hh j).trans Sym2.mem_iff.symm⟩
  choose p hp hs using pick
  symm
  refine card_bij p hp ?_ ?_
  · intro i hi i' hi' he
    apply h.independent.injective
    funext j
    have hj : H i j ≠ 0 ↔ H i' j ≠ 0 := by rw [hs i hi j, he, hs i' hi' j]
    change H i j = H i' j
    by_cases hx : H i j = 0
    · exact hx.trans (not_ne_iff.mp (mt hj.mpr (not_not.mpr hx))).symm
    · exact (F2.eq_one_of_ne_zero hx).trans (F2.eq_one_of_ne_zero (hj.mp hx)).symm
  · intro q hq
    obtain ⟨⟨a, b⟩, rfl, hn, _, i, hi⟩ := mem_links.mp hq
    have hm : i ∈ S := by
      refine mem_filter.mpr ⟨mem_univ _, card_eq_two.mpr ⟨a, b, hn, ?_⟩⟩
      ext j
      rw [mem_filter, and_iff_right (mem_univ _), mem_insert, mem_singleton]
      exact hi j
    exact ⟨i, hm, Sym2.ext fun j => ((hs i hm j).symm.trans (hi j)).trans Sym2.mem_iff.symm⟩

theorem links_le (h : RepBasis H) : (links H).card ≤ m := by
  rw [h.card_links]
  simpa using card_filter_le univ (fun i => hammingNorm (H.row i) = 2)

theorem check_mass (h : RepBasis H) :
    4 * m ≤ ∑ j, hammingNorm (H.col j) + 2 * (links H).card := by
  have hc : ∑ i, hammingNorm (H.row i) = ∑ j, hammingNorm (H.col j) := by
    simp only [hammingNorm, card_filter]
    exact sum_comm
  rw [← hc, h.card_links, card_filter, mul_sum, ← sum_add_distrib]
  have he : 4 * m = ∑ _i : Fin m, 4 := by simp [mul_comm]
  rw [he]
  refine sum_le_sum fun i _ => ?_
  split
  · omega
  · have hh := h.two_or_four_le i
    omega

theorem weight_deficit (h : RepBasis H) {w : ℕ} (hw : ColWeightLe H w) :
    4 * m ≤ (m + 1) * w + 2 * (links H).card := by
  refine h.check_mass.trans (Nat.add_le_add_right ?_ _)
  simpa using (sum_le_sum (s := univ) (fun j _ => hw j))

end HGP.RepBasis
