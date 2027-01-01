/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.LayerCost

/-!
# The entropy bounds with a deadline and a control budget

Measure the excess over the time to copy a group of `n/r`
controls. Divide the total number of interactions by the useful
width `min(A,n)`. The two corrections are bounded with explicit
constants, allowing the check and control budgets to vary together.
-/

open StabCode Finset

noncomputable section

namespace PauliReadout

variable {n r A G T : ℕ} {x y : ℝ}

/-- Height of a group at one control per data site in aggregate. -/
def copyHeight (n r : ℕ) := Nat.clog 2 (n / r)

/-- Number of copies per group using whole groups. -/
def copiesPerRow (n r A : ℕ) := min A n / r

/-- Depth expressed in work units after subtracting the copying time. -/
def depthWork (n r A : ℕ) : ℝ :=
  ((leastDepth n (n - r) A : ℝ) - copyHeight n r) * min A n

/-- A lower bound for every interleaving, even omitting all signs. -/
theorem Relaxed.layer_cut (hx : Relaxed n (n - r) A G T) (h : LayerWindow n r x y)
    (hl : 4 ≤ x) :
    3 * ((n - r : ℕ) : ℝ) * x ≤
      2 * (((T : ℝ) - copyHeight n r) * min A n + 2 * n) := by
  obtain ⟨S, M, a, o, d, τ, hM, hk, hd, hτ, hA, _, hT⟩ := hx.basis
  have hr : S.rank ≤ r := by
    have := S.rank_add_numLogical
    rw [Fintype.card_fin] at this
    omega
  have hn := LayerWindow.enough h.room
  have hv := h.rows
  have hn' : (n : ℝ) ≤ 2 * ((n - r : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * (n - r) by omega)
  let W := ∑ j, (M j).weight
  have hw : 3 * ((n - r : ℕ) : ℝ) * x ≤ 2 * W := h.lower hM.isGeneratedBy hd hk
  have hbig : 2 * n ≤ W := by
    have ht : 2 * (n : ℝ) ≤ W := by
      linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (n - r)),
        Nat.cast_nonneg (α := ℝ) (n - r)]
    exact_mod_cast ht
  let q := copyHeight n r
  have hq : S.rank * 2 ^ q < 2 * n := by
    have hc := clog_small (Nat.div_pos (show r ≤ n by omega) hv)
    refine (Nat.mul_le_mul_right _ hr).trans_lt ?_
    refine (Nat.mul_lt_mul_of_pos_left hc hv).trans_le ?_
    linarith [Nat.mul_div_le n r]
  have hi := hτ.cut q
  rw [Fintype.card_fin, Fintype.card_fin, min_comm] at hi
  have hh : W < 2 * n + (T - (q + 1)) * min A n :=
    hi.trans_lt (Nat.add_lt_add_of_lt_of_le hq (Nat.mul_le_mul
      (Nat.sub_le_sub_right hT _) (min_le_min_right _ hA)))
  have ht : q ≤ T := by
    by_contra! ht
    rw [Nat.sub_eq_zero_of_le (by omega : T ≤ q + 1), zero_mul] at hh
    omega
  have hu : W ≤ 2 * n + (T - q) * min A n :=
    hh.le.trans (by gcongr; omega)
  have hu' : (W : ℝ) ≤ 2 * n + ((T : ℝ) - q) * min A n := by
    rw [← Nat.cast_sub ht]
    exact_mod_cast hu
  unfold q at hu'
  linarith

private theorem width_rounding {c t : ℕ} (hc : 0 < c)
    (hw' : min A n < r * (c + 1))
    (ht : t * (r * c) ≤ copyHeight n r * (r * c) + G) :
    ((t : ℝ) - copyHeight n r) * min A n ≤ (G : ℝ) * (1 + 1 / (c : ℝ)) := by
  have hc' : 0 < (c : ℝ) := by positivity
  by_cases hx : t ≤ copyHeight n r
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr hx))
      (Nat.cast_nonneg _)) (by positivity)
  have hl : (t - copyHeight n r) * (r * c) ≤ G := by rw [Nat.sub_mul]; omega
  have hh : (t - copyHeight n r) * min A n * c ≤ G * (c + 1) := by
    linarith [Nat.mul_le_mul_right (c + 1) hl,
      Nat.mul_le_mul_left ((t - copyHeight n r) * c) hw'.le]
  have hv : ((t : ℝ) - copyHeight n r) * min A n * c ≤ G * ((c : ℝ) + 1) := by
    rw [← Nat.cast_sub (by omega : copyHeight n r ≤ t)]
    exact_mod_cast hh
  field_simp
  linarith

/-- The time upper bound comes with a concrete implementation
using only complete groups. The extra gate count is at most `2n`
above the bound for incidence work. -/
theorem layer_plan (h : LayerWindow n r x y) (ha : r ≤ A) :
    ∃ G T, Direct n (n - r) A G T ∧ (G : ℝ) ≤ (3 * y / 2 + 6) * n ∧
      ((T : ℝ) - copyHeight n r) * min A n ≤
        (3 * y / 2 + 7) * n * (1 + 1 / (copiesPerRow n r A : ℝ)) := by
  let c := copiesPerRow n r A
  have hr := h.rows
  have hn := LayerWindow.enough h.room
  have hr' : r ^ 2 ≤ n := by
    have hh := Nat.pow_le_pow_right hr (show 2 ≤ 3 by decide)
    have := h.room
    omega
  have hc : 0 < c := Nat.div_pos (le_min ha (by omega)) hr
  have hw : r * c ≤ min A n := Nat.mul_div_le _ _
  have hw' : min A n < r * (c + 1) := Nat.lt_mul_div_succ _ hr
  have hh : Nat.clog 2 c ≤ copyHeight n r :=
    Nat.clog_mono_right _ (Nat.div_le_div_right (min_le_right A n))
  obtain ⟨d, hd, hd', S, M, hM, hD, _, hi, hj, hk⟩ := h.upper
  obtain ⟨P, hS, hC, hG, _, hT⟩ :=
    balanced_plan hM hD hr hd hi hj hc (hw.trans (min_le_right _ _))
  have hf : r * c ≤ n := hw.trans (min_le_right _ _)
  refine ⟨P.gates, P.depth,
    ⟨P, by rw [hS]; omega, hC.trans_le (hw.trans (min_le_left _ _)), le_rfl, le_rfl⟩, ?_, ?_⟩
  · have hg : (P.gates : ℝ) ≤ ((d : ℝ) + 2) * n := by
      exact_mod_cast (show P.gates ≤ (d + 2) * n by linarith)
    exact hg.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have ht : P.depth * (r * c) ≤ copyHeight n r * (r * c) + (d + 3) * n := by
    linarith [Nat.mul_le_mul_right (r * c) hh]
  refine (width_rounding hc hw' ht).trans ?_
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) (by positivity)

theorem depth_band (h : LayerWindow n r x y) (ha : r ≤ A) (hl : 4 ≤ x) :
    3 * ((n - r : ℕ) : ℝ) * x ≤ 2 * (depthWork n r A + 2 * n) ∧
    depthWork n r A ≤ (3 * y / 2 + 7) * n * (1 + 1 / (copiesPerRow n r A : ℝ)) := by
  obtain ⟨G, T, hx, _, hT⟩ := layer_plan h ha
  obtain ⟨⟨G', hG⟩, ht⟩ := leastDepth_spec hx
  refine ⟨hG.relaxed.layer_cut h hl, ?_⟩
  unfold depthWork
  exact le_trans (by gcongr) hT

end PauliReadout
