/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Profiles.WeightedSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The scalar entropy deficit

For a law on two points, the parameter `r` is the square root of the
odds, and `x` is the relative increment at the smaller atom.
-/

open Real Set

namespace Reliability.Weighted

noncomputable section

/-- Two-point entropy divided by the squared increment. -/
def cost (r x : ℝ) : ℝ :=
  (2 * (1 + x) ^ 2 * log (1 + x) -
    (r ^ 2 + (1 + x) ^ 2) * log (1 + ratio r x)) / x ^ 2

/-- Difference between the two-point upper bound and the entropy quotient,
for odds strictly greater than one. -/
def deficit (r x : ℝ) : ℝ := r ^ 2 * (2 * log r) / (r ^ 2 - 1) - cost r x

/-- Compare endpoints using the sign of a specified derivative. -/
theorem le_of_slope {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hp : ∀ t ∈ Icc a b, 0 ≤ g t) : f a ≤ f b := by
  have hc : ContinuousOn f (Icc a b) := fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc a b) hc
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hp t (interior_subset ht))
  exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

theorem ratio_nonneg {r x : ℝ} (hx : 0 ≤ x) : 0 ≤ ratio r x := by
  unfold ratio
  positivity

theorem ratio_le_self {r x : ℝ} (hx : 0 < x) (hxr : x ≤ r ^ 2 - 1) :
    ratio r x ≤ x := by
  unfold ratio
  apply (div_le_iff₀ (by positivity)).2
  exact mul_le_mul_of_nonneg_left (by linarith) hx.le

private def piece (r x : ℝ) : ℝ := (ratio r x - log (1 + ratio r x)) / x ^ 2

private def pieceDeriv (r x : ℝ) : ℝ :=
  2 / x ^ 3 * (log (1 + ratio r x) -
     (ratio r x + (ratio r x) ^ 2 / (x + 2)) / (1 + ratio r x))

private theorem ratio_deriv (r x : ℝ) :
    HasDerivAt (ratio r) ((2 * x + 2) / (r ^ 2 + 1)) x := by
  have hd := ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).add_const 2)).div_const (r ^ 2 + 1)
  convert hd using 1
  <;> first | rfl | ring

private theorem piece_deriv {r x : ℝ} (hx : 0 < x) :
    HasDerivAt (piece r) (pieceDeriv r x) x := by
  have hz : 0 < 1 + ratio r x := by linarith [ratio_nonneg (r := r) hx.le]
  have zd := ratio_deriv r x
  have hd := (zd.sub ((zd.const_add 1).log hz.ne')).div ((hasDerivAt_id' x).pow 2)
    (pow_ne_zero 2 hx.ne')
  convert hd using 1
  · rfl
  simp only [pieceDeriv, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  unfold ratio
  field_simp
  ring

private theorem piece_deriv_nonneg {r x : ℝ} (hx : 0 < x) (hxr : x ≤ r ^ 2 - 1) :
    0 ≤ pieceDeriv r x := by
  have hz := ratio_nonneg (r := r) hx.le
  unfold pieceDeriv
  apply mul_nonneg (by positivity)
  apply sub_nonneg.mpr
  refine le_trans ?_ (log_lower hz)
  have he : 2 * ratio r x / (2 + ratio r x) -
      (ratio r x + ratio r x ^ 2 / (x + 2)) / (1 + ratio r x) =
      ratio r x ^ 2 * (x - ratio r x) /
       ((2 + ratio r x) * (1 + ratio r x) * (x + 2)) := by
    field_simp
    ring
  apply sub_nonneg.mp
  rw [he]
  have h := sub_nonneg.mpr (ratio_le_self hx hxr)
  positivity

/-- The derivative in log odds decreases as the increment increases up to the
nontrivial equality point of the two-point inequality. -/
theorem slope_anti {r x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ r ^ 2 - 1) :
    slope r y ≤ slope r x := by
  have hp := le_of_slope (f := piece r) (g := pieceDeriv r) hxy
    (fun _ ht ↦ piece_deriv (hx.trans_le ht.1))
    (fun _ ht ↦ piece_deriv_nonneg (hx.trans_le ht.1) (ht.2.trans hy))
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hp _) (sq_nonneg r)

private theorem odds_increment {r : ℝ} (hr : 1 < r) :
    0 < r ^ 2 - 1 := by nlinarith

private theorem ratio_eq (r : ℝ) : ratio r (r ^ 2 - 1) = r ^ 2 - 1 := by
  unfold ratio
  field_simp
  ring

theorem slope_zero (r : ℝ) : slope r (r ^ 2 - 1) = 0 := by
  unfold slope
  rw [ratio_eq, add_sub_cancel, log_pow]
  norm_num

theorem slope_nonneg {r x : ℝ} (hx : 0 < x) (hxr : x ≤ r ^ 2 - 1) :
    0 ≤ slope r x := by
  rw [← slope_zero r]
  exact slope_anti hx hxr le_rfl

private def remainder (r x : ℝ) : ℝ := 2 * x / (r ^ 2 + 1) - log (1 + ratio r x)

private theorem remainder_deriv {r x : ℝ} (hx : 0 < x) :
    HasDerivAt (remainder r)
      (2 * x * (x - (r ^ 2 - 1)) / ((r ^ 2 + 1) ^ 2 * (1 + ratio r x))) x := by
  have hz : 0 < 1 + ratio r x := by linarith [ratio_nonneg (r := r) hx.le]
  have hd := (((hasDerivAt_id' x).const_mul 2).div_const (r ^ 2 + 1)).sub
    (((ratio_deriv r x).const_add 1).log hz.ne')
  convert hd using 1
  · rfl
  field_simp
  unfold ratio
  field_simp
  ring

private theorem remainder_nonpos {r : ℝ} (hr : 1 < r) :
    remainder r (r ^ 2 - 1) ≤ 0 := by
  unfold remainder
  rw [ratio_eq]
  have hl := log_lower (odds_increment hr).le
  rw [show 2 + (r ^ 2 - 1) = r ^ 2 + 1 by ring] at hl
  exact sub_nonpos.mpr hl

private theorem piece_expand {r x : ℝ} (hx : 0 < x) :
    piece r x = 1 / (r ^ 2 + 1) + remainder r x / x ^ 2 := by
  unfold piece remainder ratio
  field_simp
  ring

theorem slope_nonpos {r x : ℝ} (hr : 1 < r) (hxr : r ^ 2 - 1 ≤ x) :
    slope r x ≤ 0 := by
  have hp := odds_increment hr
  have hx := hp.trans_le hxr
  have hrem : remainder r (r ^ 2 - 1) ≤ remainder r x := by
    refine le_of_slope (f := remainder r)
      (g := fun y ↦ 2 * y * (y - (r ^ 2 - 1)) / ((r ^ 2 + 1) ^ 2 * (1 + ratio r y)))
      hxr (fun _ ht ↦ remainder_deriv (hp.trans_le ht.1)) ?_
    intro y hy
    have h := hp.trans_le hy.1
    have h₀ := sub_nonneg.mpr hy.1
    have hh := ratio_nonneg (r := r) h.le
    positivity
  have hk : piece r (r ^ 2 - 1) ≤ piece r x := by
    rw [piece_expand hp, piece_expand hx]
    apply add_le_add_right
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hs : (r ^ 2 - 1) ^ 2 ≤ x ^ 2 := by gcongr
    exact (mul_le_mul_of_nonpos_left hs (remainder_nonpos hr)).trans
      (mul_le_mul_of_nonneg_right hrem (sq_nonneg _))
  rw [← slope_zero r]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hk _) (sq_nonneg r)

private theorem ratio_eq' (r x : ℝ) :
    1 + ratio r x = (r ^ 2 + (1 + x) ^ 2) / (r ^ 2 + 1) := by
  unfold ratio
  field_simp
  ring

private theorem cost_deriv {r x : ℝ} (hp : 0 < r) (hx : 0 < x) :
    HasDerivAt (fun s ↦ cost s x) (2 * r * (ratio r x - log (1 + ratio r x)) / x ^ 2) r := by
  have rs : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r := by
    exact ((hasDerivAt_id' r).pow 2).congr_deriv (by norm_num)
  have hu := rs.add_const ((1 + x) ^ 2)
  have hv := rs.add_const 1
  have hd := ((hu.mul ((hu.log (by positivity)).sub (hv.log (by positivity)))).const_sub
    (2 * (1 + x) ^ 2 * log (1 + x))).div_const (x ^ 2)
  refine hd.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · filter_upwards with s
    simp only [cost, ratio_eq', Pi.mul_apply, Pi.sub_apply]
    rw [log_div (by positivity) (by positivity)]
  · simp only [Pi.sub_apply, ratio_eq']
    rw [log_div (by positivity) (by positivity)]
    unfold ratio
    field_simp
    ring

/-- The derivative in the square root of the odds. -/
theorem deficit_deriv {r x : ℝ} (hr : 1 < r) (hx : 0 < x) :
    HasDerivAt (fun s ↦ deficit s x) (2 / r * slope r x) r := by
  have hp : 0 < r := by linarith
  have ht := odds_increment hr
  have rs : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r := by
    exact ((hasDerivAt_id' r).pow 2).congr_deriv (by norm_num)
  have hd := ((rs.mul (((hasDerivAt_id' r).log hp.ne').const_mul 2)).div
    (rs.sub_const 1) ht.ne').sub (cost_deriv hp hx)
  convert hd using 1
  · rfl
  simp only [Pi.mul_apply, slope]
  field_simp
  ring

theorem deficit_zero {r : ℝ} (hr : 1 < r) : deficit r (r ^ 2 - 1) = 0 := by
  have ht := odds_increment hr
  unfold deficit cost
  rw [ratio_eq, add_sub_cancel, log_pow]
  push_cast
  field_simp
  ring

theorem deficit_mono {r s x : ℝ} (hr : 1 < r) (hrs : r ≤ s)
    (hx : 0 < x) (hxr : x ≤ r ^ 2 - 1) : deficit r x ≤ deficit s x := by
  refine le_of_slope (f := fun t ↦ deficit t x) (g := fun t ↦ 2 / t * slope t x) hrs
    (fun _ ht ↦ deficit_deriv (hr.trans_le ht.1) hx) ?_
  intro t ht
  have hp : 0 < r := by linarith
  have h := hp.trans_le ht.1
  exact mul_nonneg (by positivity) (slope_nonneg hx (hxr.trans (by gcongr; exact ht.1)))

/-- The two-point logarithmic Sobolev inequality at unequal odds. -/
theorem deficit_nonneg {r x : ℝ} (hr : 1 < r) (hx : 0 < x) : 0 ≤ deficit r x := by
  let t := √(1 + x)
  have ht : 1 < t := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by linarith)
  have he : x = t ^ 2 - 1 := by rw [Real.sq_sqrt (by positivity : 0 ≤ 1 + x)]; ring
  have hzero : deficit t x = 0 := by rw [he, deficit_zero ht]
  rcases le_total t r with h|h
  · exact hzero.ge.trans (deficit_mono ht h hx he.le)
  have hu : -deficit r x ≤ -deficit t x := by
    refine le_of_slope (f := fun s ↦ -deficit s x) (g := fun s ↦ -(2 / s * slope s x))
      h (fun _ hs ↦ (deficit_deriv (hr.trans_le hs.1) hx).neg) ?_
    intro s hs
    have hu := hr.trans_le hs.1
    have hp : 0 < s := by linarith
    have hxs : s ^ 2 - 1 ≤ x := by rw [he]; gcongr; exact hs.2
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (slope_nonpos hu hxs))
  exact hzero.ge.trans (neg_le_neg_iff.mp hu)

/-- The two-point bound, including the tracial limit. -/
def bound (r : ℝ) : ℝ := if r = 1 then 1 else r ^ 2 * (2 * log r) / (r ^ 2 - 1)

open scoped Topology

theorem cost_le_bound {r x : ℝ} (hr : 1 ≤ r) (hx : 0 < x) : cost r x ≤ bound r := by
  rcases hr.eq_or_lt with he|hu
  · subst r
    simp only [bound, ↓reduceIte]
    have hc : ContinuousAt (fun s : ℝ ↦ cost s x) 1 :=
      (cost_deriv (by norm_num : (0 : ℝ) < 1) hx).continuousAt
    have hh : ContinuousAt (fun s : ℝ ↦ s ^ 2) 1 := by fun_prop
    have he : cost 1 x ≤ (1 : ℝ) ^ 2 := by
      refine le_of_tendsto_of_tendsto (hc.continuousWithinAt (s := Ioi 1))
        (hh.continuousWithinAt (s := Ioi 1)) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hp := odds_increment (show 1 < s from hs)
      have hd := sub_nonneg.mp (deficit_nonneg (show 1 < s from hs) hx)
      refine le_trans hd ((div_le_iff₀ hp).mpr ?_)
      have ht := log_le_sub_one_of_pos (show 0 < s ^ 2 by linarith)
      rw [log_pow] at ht
      push_cast at ht
      exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)
    simpa using he
  rw [bound, ite_eq_right hu.ne']
  exact sub_nonneg.mp (deficit_nonneg hu hx)

/-- Integral of the comparison slope, written in the square root of the odds. -/
def potential (r : ℝ) : ℝ := (r + 1) * log r / (r - 1) - 2

theorem potential_deriv {r : ℝ} (hr : 1 < r) :
    HasDerivAt potential (2 / r * charge r) r := by
  have hp : 0 < r := by linarith
  have ht := sub_pos.mpr hr
  have hd := ((((hasDerivAt_id' r).add_const 1).mul ((hasDerivAt_id' r).log hp.ne')).div
    ((hasDerivAt_id' r).sub_const 1) ht.ne').sub_const 2
  convert hd using 1
  · rfl
  simp only [Pi.mul_apply, charge]
  field_simp
  ring

theorem cutoff_bounds {r : ℝ} (hr : 1 < r) :
    r - 1 ≤ cutoff r ∧ cutoff r ≤ r ^ 2 - 1 := by
  have hp : 0 < r + 1 := by linarith
  unfold cutoff
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · nlinarith [sq_nonneg (r - 1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) (sq_nonneg r)]

theorem cutoff_mono {r s : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) : cutoff r ≤ cutoff s := by
  have hp : 0 < r + 1 := by linarith
  have ht : 0 < s + 1 := by linarith
  unfold cutoff
  apply (div_le_div_iff₀ hp ht).2
  have hu : 0 ≤ (s - r) * (r * s + r + s - 1) :=
    mul_nonneg (sub_nonneg.mpr hrs) (by nlinarith)
  nlinarith

theorem potential_difference {a b x u : ℝ} (ha : 1 < a) (hab : a ≤ b) (hx : 0 < x)
    (hs : ∀ r ∈ Icc a b, u * charge r ≤ slope r x) :
    u * (potential b - potential a) ≤ deficit b x - deficit a x := by
  have hh : deficit a x - u * potential a ≤ deficit b x - u * potential b := by
    refine le_of_slope (f := fun t ↦ deficit t x - u * potential t)
      (g := fun t ↦ 2 / t * slope t x - u * (2 / t * charge t)) hab ?_ ?_
    · intro t ht
      have hp := ha.trans_le ht.1
      exact (deficit_deriv hp hx).sub ((potential_deriv hp).const_mul u)
    intro t ht
    have hp : 0 < t := by linarith [ht.1]
    have hh := mul_le_mul_of_nonneg_left (hs t ht) (show 0 ≤ 2 / t by positivity)
    linarith
  linarith

theorem potential_difference_first {a b x : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hx : 0 < x) (hxa : x ≤ a - 1) :
    potential b - potential a ≤ deficit b x - deficit a x := by
  rw [← one_mul (potential b - potential a)]
  refine potential_difference ha hab hx ?_
  intro r hr
  have hp := ha.trans_le hr.1
  rw [one_mul]
  exact ((first_slope hp).le).trans (slope_anti hx (by linarith [hr.1])
    (by nlinarith : r - 1 ≤ r ^ 2 - 1))

theorem potential_difference_second {a b x : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hx : 0 < x) (hxa : x ≤ cutoff a) :
    3 / 4 * (potential b - potential a) ≤ deficit b x - deficit a x := by
  refine potential_difference ha hab hx ?_
  intro r hr
  have hp := ha.trans_le hr.1
  exact ((second_slope hp).le).trans (slope_anti hx (hxa.trans (cutoff_mono ha.le hr.1))
    (cutoff_bounds hp).2)

end

end Reliability.Weighted
