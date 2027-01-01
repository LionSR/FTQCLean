/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Timing.Cones
import FTQCLean.Machine.Transport.Spatial.Radial

/-!
# A sparse certificate of all locally dense squares

Hierarchical tilings must refine only squares that contain at least
`d` outputs. One set of at most `n/d` actual outputs witnesses every
such square, simultaneously for all side lengths and all shifts.
The construction repeatedly removes the sites in a smallest dense
square. A larger square either meets a removed site or survives intact.
-/

open Finset

namespace AtomArray.Transport

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- A point in each selected square controls twice its side length
around that point. Injectivity of the placement is unnecessary. -/
theorem dense_squares (pos : ι → Point) (hd : 0 < d) (G : Finset ι) :
    ∃ W ⊆ G.image pos, W.card * d ≤ G.card ∧
      ∀ l p, d ≤ (G ∩ sites pos (square p l)).card →
        ∃ w ∈ W, ∀ y ∈ square p l, span (w, y) < 2 * l := by
  classical
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    let dense (l : ℕ) := ∃ p, d ≤ (G ∩ sites pos (square p l)).card
    by_cases h : ∃ l, dense l
    · let r := Nat.find h
      obtain ⟨p, hp⟩ : dense r := Nat.find_spec h
      let B := G ∩ sites pos (square p r)
      have hs : B ⊆ G := inter_subset_left
      have hb : B.Nonempty := card_pos.mp (hd.trans_le hp)
      obtain ⟨x, hx⟩ := hb
      obtain ⟨W, hw, hc, ha⟩ := ih (G \ B) (sdiff_ssubset hs ⟨x, hx⟩)
      refine ⟨insert (pos x) W, insert_subset (mem_image_of_mem pos (hs hx))
        (hw.trans (image_subset_image sdiff_subset)), ?_, ?_⟩
      · refine (Nat.mul_le_mul_right d (card_insert_le _ _)).trans ?_
        rw [Nat.add_mul, one_mul, ← card_sdiff_add_card_eq_card hs]
        exact Nat.add_le_add hc hp
      intro l q hq
      by_cases hi : Disjoint B (sites pos (square q l))
      · have he : (G \ B) ∩ sites pos (square q l) = G ∩ sites pos (square q l) := by
          ext i
          simp only [mem_inter, mem_sdiff]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hi' =>
            disjoint_left.mp hi hi' h.2⟩, h.2⟩⟩
        obtain ⟨w, hm, hv⟩ := ha l q (he.symm ▸ hq)
        exact ⟨w, mem_insert_of_mem hm, hv⟩
      obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.mp hi
      refine ⟨pos x, mem_insert_self .., fun y hy => ?_⟩
      have hr : r ≤ l := Nat.find_min' h ⟨q, hq⟩
      have h₁ := span_of_mem_square (mem_sites.mp (mem_inter.mp hx).2)
        (mem_sites.mp (mem_inter.mp hi).2)
      have h₂ := span_of_mem_square (mem_sites.mp hi') hy
      exact (span_triangle (pos x) (pos i) y).trans_lt (by omega)
    exact ⟨∅, empty_subset _, by simp, fun l q hq => (h ⟨l, q, hq⟩).elim⟩

/-- Uniform density plus the inverse-distance prices for a sparse
subset of the outputs. The kernel extends to twice the grid scale. -/
noncomputable def centerDensity (t : ℕ) (W : Finset Point) (p : Point) : ℝ :=
  ((2 : ℝ) ^ t)⁻¹ + 2 * ∑ w ∈ W, radial (t + 1) w p

theorem centerDensity_nonneg (t : ℕ) (W : Finset Point) (p : Point) :
    0 ≤ centerDensity t W p :=
  add_nonneg (by positivity) (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => radial_nonneg ..))

omit [DecidableEq ι] in
/-- **Spatial resolution with sparse centers.** One certificate works
for every scale. Its size is independent of the number of ancillary
atoms and of the diameter of the system. -/
theorem sparse_scales (pos : ι → Point) (hd : 0 < d) :
    ∃ W ⊆ univ.image pos, W.card ≤ Fintype.card ι / d ∧
      ∀ t, LocalScale pos d t (clipped (centerDensity t W)) := by
  classical
  obtain ⟨W, hw, hc, h⟩ := dense_squares pos hd univ
  simp only [card_univ, univ_inter] at hc h
  refine ⟨W, hw, (Nat.le_div_iff_mul_le hd).mpr hc, fun t => ⟨?_, ?_⟩⟩
  · intro e
    refine min_le_min_left _ (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (sum_nonneg fun _ _ => radial_nonneg ..))
  intro j hj p hp e he
  obtain ⟨w, hm, hv⟩ := h _ p hp
  have hx := hv e.1 he
  rw [mul_comm, ← pow_succ] at hx
  have hy := radial_near (j + 1) (Nat.succ_lt_succ hj) w e.1 hx
  have hz := single_le_sum (f := fun z => radial (t + 1) z e.1)
    (fun _ _ => radial_nonneg ..) hm
  refine min_le_min_left _ (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  unfold centerDensity
  rw [pow_succ (2 : ℝ) j, pow_succ (2 : ℝ) t, mul_inv, mul_inv] at hy
  linarith only [hy, hz]

/-- Price of the local part per pulse. -/
theorem sum_centerDensity (t : ℕ) (W U : Finset Point) :
    ∑ p ∈ U, 2 * ∑ w ∈ W, radial (t + 1) w p ≤ 32 * W.card * (2 : ℝ) ^ t := by
  rw [← mul_sum, sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => sum_radial U w (t + 1))
    (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [sum_const, nsmul_eq_mul, pow_succ]
  linarith only [Nat.cast_nonneg (α := ℝ) W.card]

end AtomArray.Transport
