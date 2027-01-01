/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.Rate

/-!
# The flow of the rates of the three kinds of locations

One level of the simulation with the placed gadgets of the `[[7, 1, 3]]` code maps the rates of the
rests, of the other one-qubit locations and of the `CNOT`s to those of the level below by the
polynomials `AGP.Grid.flow`. This file bounds the iterates of this map from the rates of the cited
thresholds by rational numbers with the denominator `10 ^ 14`. The kernel checks every step
(`AGP.Grid.stepOK`) by the arithmetic of natural numbers. After at most `11` levels all rates are
below `10 ^ (-6)` on the grid and `10 ^ (-7)` on the two lines, where one level maps the rate `x` to
at most `c x ^ 2` (`AGP.Grid.flow_le_sq`).

## Main definitions

* `AGP.Grid.prof`: the rates of the three kinds of locations with the denominator `10 ^ 14`.
* `AGP.Grid.stepOK`: the rates after one level are at most given ones, in natural numbers.
* `AGP.Grid.chain`: a list of rates that bound the iterates of the flow.

## Main statements

* `AGP.Grid.flow_le_of_stepOK`: **one step of the flow, from the kernel computation.**
* `AGP.Grid.flow_le_sq`: small rates decrease quadratically.

Source: K. M. Svore, D. P. DiVincenzo and B. M. Terhal, arXiv:quant-ph/0604090, Section 4 (the
iterated flow map); K. M. Svore, B. M. Terhal and D. P. DiVincenzo, arXiv:quant-ph/0410047;
A. M. Stephens, A. G. Fowler and L. C. L. Hollenberg, arXiv:quant-ph/0702201.
-/

open Finset

namespace AGP

namespace Grid

/-! ### Monotonicity -/

theorem placeRate_mono {R R' : ℕ → ℝ} (h : ∀ i, R i ≤ R' i) {b : ℕ × ℕ × ℕ} (hb : b.2.1 ≤ b.1) :
    placeRate R b ≤ placeRate R' b := by
  have hb' : (0 : ℝ) ≤ (b.1 : ℝ) - b.2.1 := sub_nonneg.mpr (by exact_mod_cast hb)
  unfold placeRate
  gcongr <;> exact h _

theorem quad_mono (T : List ℕ) {X Y : ℕ → ℝ} (h0 : ∀ k < 6, 0 ≤ X k) (h : ∀ k < 6, X k ≤ Y k) :
    quad T X ≤ quad T Y :=
  sum_le_sum fun k hk => sum_le_sum fun k' hk' => by
    have hk := mem_range.mp hk
    have hk' := mem_range.mp hk'
    exact mul_le_mul_of_nonneg_left (mul_le_mul (h k hk) (h k' hk') (h0 k' hk')
      ((h0 k hk).trans (h k hk))) (Nat.cast_nonneg _)

theorem flow_mono (tw : Bool) {j : ℕ} (hj : j < 3) {R R' : ℕ → ℝ} (h0 : 0 ≤ R 0)
    (h01 : R 0 ≤ R 1) (h2 : 0 ≤ R 2) (h : ∀ i, R i ≤ R' i) : flow tw j R ≤ flow tw j R' := by
  have hX : ∀ k < 6, 0 ≤ rates tw j R k := fun k hk => placeRate_nonneg h0 h01 h2 tw hj hk
  have hXY : ∀ k < 6, rates tw j R k ≤ rates tw j R' k := fun k hk =>
    placeRate_mono h (bnd_le tw j hj k hk)
  unfold flow
  have h1 := quad_mono (table (j == 2)) hX hXY
  have h3 : (∑ k ∈ range 6, ((number (j == 2)).getD k 0 : ℝ) * rates tw j R k) ^ 3 ≤
      (∑ k ∈ range 6, ((number (j == 2)).getD k 0 : ℝ) * rates tw j R' k) ^ 3 := by
    refine pow_le_pow_left₀ (sum_nonneg fun k hk => mul_nonneg (Nat.cast_nonneg _)
      (hX k (mem_range.mp hk))) (sum_le_sum fun k hk => ?_) 3
    exact mul_le_mul_of_nonneg_left (hXY k (mem_range.mp hk)) (Nat.cast_nonneg _)
  linarith

/-! ### The step in natural numbers -/

/-- The common denominator of the rates. -/
def den : ℕ := 10 ^ 14

/-- **The rates of the kinds of locations** with the denominator `10 ^ 14`. -/
noncomputable def prof (a : ℕ × ℕ × ℕ) : ℕ → ℝ
  | 0 => a.1 / den
  | 1 => a.2.1 / den
  | _ => a.2.2 / den

/-- The rate of a place, in units of `1 / 10 ^ 14`. -/
def placeN (a b : ℕ × ℕ × ℕ) : ℕ :=
  (b.1 - b.2.1) * a.1 + b.2.1 * a.2.1 + b.2.2 * a.2.2

/-- The polynomial of the malignant pairs, in natural numbers. -/
def quadN (T : List ℕ) (X : ℕ → ℕ) : ℕ :=
  ∑ k ∈ range 6, ∑ k' ∈ range 6, T.getD (6 * k + k') 0 * (X k * X k')

/-- The total rate of the places, in natural numbers. -/
def totN (N : List ℕ) (X : ℕ → ℕ) : ℕ := ∑ k ∈ range 6, N.getD k 0 * X k

/-- **The rates after one level are at most `b`** when they are `a` before, in natural numbers. -/
def stepOK (tw : Bool) (a b : ℕ × ℕ × ℕ) : Bool :=
  Nat.ble a.1 a.2.1 && (List.range 3).all fun j =>
    let X := fun k => placeN a (bnd tw j k)
    Nat.ble (3 * quadN (table (j == 2)) X * den + totN (number (j == 2)) X ^ 3)
      (6 * den ^ 2 * (if j = 0 then b.1 else if j = 1 then b.2.1 else b.2.2))

theorem den_pos : (0 : ℝ) < den := by norm_num [den]

theorem prof_nonneg (a : ℕ × ℕ × ℕ) (i : ℕ) : 0 ≤ prof a i := by
  unfold prof
  split <;> positivity

theorem placeRate_prof (a : ℕ × ℕ × ℕ) {b : ℕ × ℕ × ℕ} (hb : b.2.1 ≤ b.1) :
    placeRate (prof a) b = placeN a b / den := by
  unfold placeRate placeN prof
  push_cast [Nat.cast_sub hb]
  ring

theorem flow_prof (tw : Bool) {j : ℕ} (hj : j < 3) (a : ℕ × ℕ × ℕ) :
    flow tw j (prof a) =
      ((3 * quadN (table (j == 2)) (fun k => placeN a (bnd tw j k)) * den +
        totN (number (j == 2)) (fun k => placeN a (bnd tw j k)) ^ 3 : ℕ) : ℝ) / (6 * den ^ 3) := by
  have hX : ∀ k ∈ range 6, rates tw j (prof a) k = placeN a (bnd tw j k) / den := fun k hk =>
    placeRate_prof a (bnd_le tw j hj k (mem_range.mp hk))
  have h1 : quad (table (j == 2)) (rates tw j (prof a)) =
      (quadN (table (j == 2)) (fun k => placeN a (bnd tw j k)) : ℝ) / den ^ 2 := by
    unfold quad quadN
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun k hk => ?_
    rw [sum_div]
    refine sum_congr rfl fun k' hk' => ?_
    rw [hX k hk, hX k' hk']
    ring
  have h2 : ∑ k ∈ range 6, ((number (j == 2)).getD k 0 : ℝ) * rates tw j (prof a) k =
      (totN (number (j == 2)) (fun k => placeN a (bnd tw j k)) : ℝ) / den := by
    unfold totN
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun k hk => ?_
    rw [hX k hk]
    ring
  have hd := den_pos.ne'
  rw [flow, h1, h2]
  push_cast
  field_simp
  ring

/-- **One step of the flow, from the kernel computation.** -/
theorem flow_le_of_stepOK {tw : Bool} {a b : ℕ × ℕ × ℕ} (h : stepOK tw a b = true) {j : ℕ}
    (hj : j < 3) {R : ℕ → ℝ} (h0 : 0 ≤ R 0) (h01 : R 0 ≤ R 1) (h2 : 0 ≤ R 2)
    (hR : ∀ i, R i ≤ prof a i) : flow tw j R ≤ prof b j := by
  refine (flow_mono tw hj h0 h01 h2 hR).trans ?_
  rw [flow_prof tw hj]
  rw [stepOK, Bool.and_eq_true, List.all_eq_true] at h
  have h1 := Nat.le_of_ble_eq_true (h.2 j (List.mem_range.mpr hj))
  have hd := den_pos
  rw [div_le_iff₀ (by positivity)]
  refine (Nat.cast_le (α := ℝ).mpr h1).trans_eq ?_
  interval_cases j <;>
  · simp only [prof, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero]
    push_cast
    field_simp

theorem prof_le_of_stepOK {tw : Bool} {a b : ℕ × ℕ × ℕ} (h : stepOK tw a b = true) :
    prof a 0 ≤ prof a 1 := by
  rw [stepOK, Bool.and_eq_true] at h
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_of_ble_eq_true h.1) den_pos.le

/-! ### Small rates -/

/-- The factor of the quadratic bound for small rates: on the grid, on the two lines. -/
def sqC (tw : Bool) : ℕ := if tw then 2759832 else 159737

/-- The rates below which this bound is used. -/
noncomputable def small (tw : Bool) : ℝ := if tw then 1 / 10 ^ 7 else 1 / 10 ^ 6

theorem sq_check : ∀ tw : Bool, ∀ j < 3,
    let X := fun k => (bnd tw j k).1 + (bnd tw j k).2.2
    3 * quadN (table (j == 2)) X * (if tw then 10 ^ 7 else 10 ^ 6) +
      totN (number (j == 2)) X ^ 3 ≤ 6 * sqC tw * (if tw then 10 ^ 7 else 10 ^ 6) := by
  decide +kernel

/-- **Small rates decrease quadratically.** -/
theorem flow_le_sq (tw : Bool) {j : ℕ} (hj : j < 3) {R : ℕ → ℝ} (h0 : 0 ≤ R 0) (h01 : R 0 ≤ R 1)
    (h2 : 0 ≤ R 2) {x : ℝ} (hx : x ≤ small tw) (hR : ∀ i, R i ≤ x) :
    flow tw j R ≤ sqC tw * x ^ 2 := by
  have hx0 : 0 ≤ x := h0.trans (hR 0)
  refine (flow_mono tw hj h0 h01 h2 hR).trans ?_
  set X := fun k => (bnd tw j k).1 + (bnd tw j k).2.2 with hXdef
  have hX : ∀ k ∈ range 6, rates tw j (fun _ => x) k = X k * x := fun k _ => by
    simp only [rates, placeRate, hXdef]
    push_cast
    ring
  have h1 : quad (table (j == 2)) (rates tw j fun _ => x) =
      (quadN (table (j == 2)) X : ℝ) * x ^ 2 := by
    unfold quad quadN
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [sum_mul]
    refine sum_congr rfl fun k' hk' => ?_
    rw [hX k hk, hX k' hk']
    ring
  have h3 : ∑ k ∈ range 6, ((number (j == 2)).getD k 0 : ℝ) * rates tw j (fun _ => x) k =
      (totN (number (j == 2)) X : ℝ) * x := by
    unfold totN
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [hX k hk]
    ring
  have h4 := Nat.cast_le (α := ℝ).mpr (sq_check tw j hj)
  change ((3 * quadN (table (j == 2)) X * _ + totN (number (j == 2)) X ^ 3 : ℕ) : ℝ) ≤ _ at h4
  rw [flow, h1, h3]
  have hs : ((if tw then 10 ^ 7 else 10 ^ 6 : ℕ) : ℝ) * small tw = 1 := by
    cases tw <;> norm_num [small]
  have hm : (0 : ℝ) < ((if tw then 10 ^ 7 else 10 ^ 6 : ℕ) : ℝ) := by
    cases tw <;> norm_num
  generalize ((if tw then 10 ^ 7 else 10 ^ 6 : ℕ) : ℕ) = m at h4 hs hm
  push_cast at h4
  set q : ℝ := ((quadN (table (j == 2)) X : ℕ) : ℝ)
  set s : ℝ := ((totN (number (j == 2)) X : ℕ) : ℝ)
  have hmx : (m : ℝ) * x ≤ 1 := (mul_le_mul_of_nonneg_left hx hm.le).trans_eq hs
  have hs3 : s ^ 3 * x ≤ (6 * sqC tw - 3 * q) := by
    have h5 : s ^ 3 ≤ (6 * sqC tw - 3 * q) * m := by linarith
    have h6 : 0 ≤ 6 * (sqC tw : ℝ) - 3 * q := by
      by_contra h
      have := mul_neg_of_neg_of_pos (not_le.mp h) hm
      have : (0 : ℝ) ≤ s ^ 3 := by positivity
      linarith
    calc s ^ 3 * x ≤ (6 * sqC tw - 3 * q) * m * x := mul_le_mul_of_nonneg_right h5 hx0
      _ = (6 * sqC tw - 3 * q) * (m * x) := by ring
      _ ≤ (6 * sqC tw - 3 * q) * 1 := mul_le_mul_of_nonneg_left hmx h6
      _ = _ := mul_one _
  have h7 := mul_le_mul_of_nonneg_right hs3 (sq_nonneg x)
  nlinarith [h7]

theorem sqC_mul_small (tw : Bool) : small tw < 1 / sqC tw := by
  cases tw <;> norm_num [small, sqC]

/-! ### The iterates -/

/-- **A list of rates that bound the iterates of the flow**, down to rates at most `small tw`. -/
def chain (tw : Bool) : ℕ × ℕ × ℕ → List (ℕ × ℕ × ℕ) → Bool
  | a, [] => Nat.ble a.1 (den / if tw then 10 ^ 7 else 10 ^ 6) &&
      Nat.ble a.2.1 (den / if tw then 10 ^ 7 else 10 ^ 6) &&
      Nat.ble a.2.2 (den / if tw then 10 ^ 7 else 10 ^ 6)
  | a, b :: l => stepOK tw a b && chain tw b l

/-- **On the grid, equal rates** `1.22 × 10⁻⁵`. -/
theorem chain_grid : chain false (1220000000, 1220000000, 1220000000)
    [(707810000, 707810000, 2390000000), (684640000, 684640000, 2397200000),
      (667840000, 667840000, 2341700000), (636480000, 636480000, 2231700000),
      (578030000, 578030000, 2026500000), (476570000, 476570000, 1670300000),
      (323730000, 323730000, 1134000000), (149210000, 149210000, 522240000),
      (31647000, 31647000, 110670000), (1421700, 1421700, 4968400)] = true := by
  decide +kernel

/-- **On the grid, rests with a tenth of the rate** `1.87 × 10⁻⁵`. -/
theorem chain_grid_storage : chain false (187000000, 1870000000, 1870000000)
    [(353930000, 641530000, 2961800000), (610910000, 668840000, 2537700000),
      (660060000, 671490000, 2393300000), (648040000, 650250000, 2287500000),
      (604200000, 604620000, 2121200000), (521640000, 521720000, 1829000000),
      (388110000, 388120000, 1359900000), (214570000, 214570000, 751280000),
      (65488000, 65488000, 229090000), (6090700, 6090700, 21290000)] = true := by
  decide +kernel

/-- **On the two lines, equal rates** `1.5 × 10⁻⁶`. -/
theorem chain_lines : chain true (150000000, 150000000, 150000000)
    [(97838000, 97838000, 622240000), (99823000, 99823000, 531150000),
      (90526000, 90526000, 492770000), (75709000, 75709000, 410880000),
      (52830000, 52830000, 286770000), (25724000, 25724000, 139590000),
      (6096400, 6096400, 33070000), (342270, 342270, 1856300)] = true := by
  decide +kernel

/-- **On the two lines, rests with a tenth of the rate** `5.7 × 10⁻⁶`. -/
theorem chain_lines_storage : chain true (57000000, 570000000, 570000000)
    [(62078000, 144800000, 964910000), (101550000, 116290000, 585020000),
      (99894000, 102280000, 556210000), (93841000, 94212000, 510690000),
      (81352000, 81406000, 441950000), (61048000, 61055000, 331410000),
      (34354000, 34355000, 186440000), (10875000, 10875000, 58995000),
      (1089300, 1089300, 5907400)] = true := by
  decide +kernel

end Grid

end AGP
