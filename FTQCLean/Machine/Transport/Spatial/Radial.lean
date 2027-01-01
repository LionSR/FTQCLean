/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Cubic.ClippedWork
import FTQCLean.Machine.Transport.Spatial.Tiling

/-!
# Resolving local transport by the final data sites

The kernel around a data site is a truncated inverse distance. Its total
over any set of occupied lattice sites is linear in the outer scale.
Averaging such kernels over the outputs, with weight `1/d` per output,
pays for all subdivisions that can be required by the code distance.
-/

open Finset

namespace AtomArray.Transport

variable {ι : Type*} [Fintype ι] {pos : ι → Point} {d k t : ℕ}
  {E : List Link}

/-- Dyadic inverse distance, truncated outside radius `2^t`. -/
noncomputable def radial : ℕ → Point → Point → ℝ
  | 0, _, _ => 0
  | j + 1, x, p => radial j x p +
      if span (x, p) < 2 ^ (j + 1) then ((2 : ℝ) ^ (j + 1))⁻¹ else 0

theorem radial_nonneg (t : ℕ) (x p : Point) : 0 ≤ radial t x p := by
  induction t with
  | zero => exact le_rfl
  | succ j ih =>
    rw [radial]
    split <;> positivity

theorem radial_comm (t : ℕ) (x p : Point) : radial t x p = radial t p x := by
  induction t with
  | zero => rfl
  | succ j ih =>
    rw [radial, radial, ih, span_comm x p]

/-- Outside the truncation radius a center has no effect. -/
theorem radial_far {x p : Point} (hx : 2 ^ t ≤ span (x, p)) : radial t x p = 0 := by
  induction t with
  | zero => rfl
  | succ j ih =>
    rw [radial, ite_eq_right hx.not_gt, add_zero]
    exact ih ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ j)).trans hx)

/-- Below a dyadic scale the kernel restores the missing inverse
distance, including the uniform price at the outer scale. -/
theorem radial_near (j : ℕ) (hj : j < t) (x p : Point)
    (hx : span (x, p) < 2 ^ (j + 1)) :
    ((2 : ℝ) ^ j)⁻¹ ≤ ((2 : ℝ) ^ t)⁻¹ + radial t x p := by
  induction t with
  | zero => omega
  | succ t ih =>
    have ht := hx.trans_le (Nat.pow_le_pow_right (by decide) hj)
    rw [radial, ite_eq_left ht,
      show ((2 : ℝ) ^ (t + 1))⁻¹ + (radial t x p + ((2 : ℝ) ^ (t + 1))⁻¹) =
        ((2 : ℝ) ^ t)⁻¹ + radial t x p by rw [pow_succ, mul_inv]; ring]
    rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl | h
    · exact le_add_of_nonneg_right (radial_nonneg ..)
    exact ih h

/-- Number of occupied sites at Chebyshev distance less than `L`. -/
theorem radial_volume (U : Finset Point) (x : Point) (L : ℕ) :
    (U.filter fun p => span (x, p) < L).card ≤ (2 * L) ^ 2 := by
  rw [← card_square (x.1 - L, x.2 - L) (2 * L)]
  apply card_le_card
  intro p hp
  have hl := (mem_filter.mp hp).2
  simp only [span] at hl
  simp only [square, mem_product, mem_Ico]
  omega

/-- The total price density in one matching is bounded regardless of the
extent of the array, the sparsity of occupied sites or the center chosen. -/
theorem sum_radial (U : Finset Point) (x : Point) (t : ℕ) :
    ∑ p ∈ U, radial t x p ≤ 8 * ((2 : ℝ) ^ t - 1) := by
  induction t with
  | zero => simp [radial]
  | succ t ih =>
    simp only [radial, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
    have h : ((U.filter fun p => span (x, p) < 2 ^ (t + 1)).card : ℝ) ≤
        (2 * (2 : ℝ) ^ (t + 1)) ^ 2 := by exact_mod_cast radial_volume U x (2 ^ (t + 1))
    have he := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ((2 : ℝ) ^ (t + 1))⁻¹)
    rw [show (2 * (2 : ℝ) ^ (t + 1)) ^ 2 * ((2 : ℝ) ^ (t + 1))⁻¹ =
      4 * (2 : ℝ) ^ (t + 1) by field_simp; ring] at he
    rw [pow_succ (2 : ℝ)] at he ⊢
    linarith

/-- A fractional link cost, capped separately on each trajectory. -/
noncomputable def clipped (a : Point → ℝ) (e : Link) : ℝ := min 1 (a e.1 * length e)

theorem clipped_nonneg {a : Point → ℝ} (ha : ∀ p, 0 ≤ a p) (e : Link) :
    0 ≤ clipped a e := le_min zero_le_one (mul_nonneg (ha _) (Nat.cast_nonneg _))

/-- A link can be paid for by the global grid and by nearby data sites. -/
noncomputable def radialPrice (pos : ι → Point) (d t : ℕ) (e : Link) : ℝ :=
  min 1 (clipped (fun _ => ((2 : ℝ) ^ t)⁻¹) e +
    (∑ i, clipped (radial t (pos i)) e) / d)

theorem span_of_mem_square {p x y : Point} {l : ℕ} (hx : x ∈ square p l)
    (hy : y ∈ square p l) : span (x, y) < l := by
  simp only [square, mem_product, mem_Ico, span] at hx hy ⊢
  omega

private theorem price_near (j : ℕ) (hj : j < t) (p : Point) (e : Link)
    (he : e.1 ∈ square p (2 ^ (j + 1))) (x : Point) (hx : x ∈ square p (2 ^ (j + 1))) :
    min 1 (((2 : ℝ) ^ j)⁻¹ * length e) ≤
      clipped (fun _ => ((2 : ℝ) ^ t)⁻¹) e + clipped (radial t x) e := by
  have hn := span_of_mem_square hx he
  have hr := mul_le_mul_of_nonneg_right (radial_near j hj x e.1 hn) (Nat.cast_nonneg (α := ℝ)
    (length e))
  rw [add_mul] at hr
  have ha : 0 ≤ ((2 : ℝ) ^ t)⁻¹ * length e := by positivity
  have hb := mul_nonneg (radial_nonneg t x e.1) (Nat.cast_nonneg (α := ℝ) (length e))
  unfold clipped
  simp only [min_def]
  split_ifs <;> linarith

theorem radial_local (pos : ι → Point) (hd : 0 < d) (t : ℕ) :
    LocalScale pos d t (radialPrice pos d t) := by
  have h₀ (e : Link) (i : ι) : 0 ≤ clipped (radial t (pos i)) e :=
    clipped_nonneg (radial_nonneg t (pos i)) _
  constructor
  · intro e
    exact le_min (min_le_left ..)
      (le_add_of_nonneg_right (div_nonneg (sum_nonneg fun i _ => h₀ e i) (Nat.cast_nonneg _)))
  intro j hj p hc e he
  refine le_min (min_le_left ..) ?_
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  obtain ⟨J, hJ, hcard⟩ := exists_subset_card_eq hc
  rw [mul_comm, ← hcard, ← nsmul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum fun i hi => sub_le_iff_le_add'.mpr
    (price_near j hj p e he (pos i) (mem_sites.mp (hJ hi)))) ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => h₀ ..

/-- Additional contact density needed to resolve crowded tiles.
The uniform charge of `2^(-t)` is separate. -/
noncomputable def radialDensity (pos : ι → Point) (d t : ℕ) (p : Point) : ℝ :=
  (∑ i, radial t (pos i) p) / d

theorem density_nonneg (pos : ι → Point) (d t : ℕ) (p : Point) :
    0 ≤ radialDensity pos d t p :=
  div_nonneg (sum_nonneg fun _ _ => radial_nonneg ..) (Nat.cast_nonneg _)

theorem total_density (pos : ι → Point) (d t : ℕ) (U : Finset Point) :
    ∑ p ∈ U, radialDensity pos d t p ≤ 8 * ((2 : ℝ) ^ t - 1) * Fintype.card ι / d := by
  unfold radialDensity
  rw [← sum_div, sum_comm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (sum_le_sum fun i _ => sum_radial U (pos i) t).trans_eq ?_
  simp [nsmul_eq_mul, mul_comm]

theorem radial_price_le (pos : ι → Point) (d t : ℕ) (e : Link) :
    radialPrice pos d t e ≤ clipped (fun p => ((2 : ℝ) ^ t)⁻¹ + radialDensity pos d t p) e := by
  refine min_le_min le_rfl ?_
  rw [add_mul, radialDensity, div_mul_eq_mul_div, sum_mul]
  exact add_le_add (min_le_right ..) (div_le_div_of_nonneg_right
    (sum_le_sum fun _ _ => min_le_right ..) (Nat.cast_nonneg _))

theorem CutDemand.radial_bound [DecidableEq ι] (h : CutDemand pos E d k)
    (hp : Function.Injective pos) (hd : 2 ≤ d) (t : ℕ) :
    (k : ℝ) ≤ 4 * (E.map (clipped
      (fun p => ((2 : ℝ) ^ t)⁻¹ + radialDensity pos d t p))).sum :=
  (h.local_scale hp hd (radial_local pos (by omega) t)).trans (mul_le_mul_of_nonneg_left
    (List.sum_le_sum fun _ _ => radial_price_le ..) (by norm_num))

private theorem radial_total (pos : ι → Point) (d t : ℕ) (E : List Link) :
    (E.map (radialPrice pos d t)).sum ≤
      (E.map (clipped fun _ => ((2 : ℝ) ^ t)⁻¹)).sum +
        (∑ i, (E.map (clipped (radial t (pos i)))).sum) / d := by
  induction E with
  | nil => simp
  | cons e E ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib, add_div]
    exact (add_le_add (min_le_right _ _) ih).trans_eq (add_add_add_comm ..)

/-- A single output site witnesses high local traffic if the coarse
grid does not account for the whole demand. The witness is chosen
after the links and the output locations are known. -/
theorem CutDemand.one_center [DecidableEq ι] [Nonempty ι] (h : CutDemand pos E d k)
    (hp : Function.Injective pos) (hd : 2 ≤ d) (t : ℕ) :
    ∃ i, (k : ℝ) ≤ 4 * ((E.map (clipped fun _ => ((2 : ℝ) ^ t)⁻¹)).sum +
      (Fintype.card ι / (d : ℝ)) * (E.map (clipped (radial t (pos i)))).sum) := by
  let F (i : ι) := (E.map (clipped (radial t (pos i)))).sum
  obtain ⟨i, _, hi⟩ := exists_max_image univ F univ_nonempty
  refine ⟨i, (h.local_scale hp hd (radial_local pos (by omega) t)).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ((radial_total ..).trans (add_le_add le_rfl ?_)) (by norm_num)
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact (sum_le_sum hi).trans_eq (by simp [F, nsmul_eq_mul])

end AtomArray.Transport
