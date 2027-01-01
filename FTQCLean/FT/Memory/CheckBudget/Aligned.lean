/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.Steps
import FTQCLean.FT.Memory.CheckBudget.Grid
import Mathlib.Algebra.Order.Floor.Div

/-!
# Power-check storage at arbitrary inverse check fractions

The earlier binary grid storage construction used a dyadic denominator
and made alignment free. Rounding only the total block length here has
cost at most one check's worth of sites for every integer denominator.
The address length is explicit even for increasing correction radius.
-/

open Real QCode.PowerChecks IsLocalStochastic.Count

namespace StabCode.Memory.RateGrid

variable {a m t w n : ℕ} {p ε : ℝ}
  {J B : Type*} [Fintype J] [DecidableEq J] [DecidableEq B] {block : J → B}

/-- Sufficient checks at radius `t` and even field degree `m`. -/
def checks (t m : ℕ) := 2 + count 2 2 t * m

/-- Round the total length up to the nearest complete grid. -/
def width (a t m : ℕ) :=
  let d := 2 ^ dimension 2 t
  d * ((a * checks t m) ⌈/⌉ d)

/-- The only address surcharge beyond the two logarithms in `unitChecks`. -/
def extra (t : ℕ) := Nat.clog 2 (16 * t)

/-- Round the address length up to even. -/
def address (a t : ℕ) := 2 * ((unitChecks a + extra t + 1) / 2)

/-- A sufficient length without an implicit address-size condition. -/
def plan (a t : ℕ) := width a t (address a t)

theorem width_bounds (a t m : ℕ) :
    a * checks t m ≤ width a t m ∧ width a t m < a * checks t m + 2 ^ dimension 2 t := by
  refine ⟨(ceilDiv_le_iff_le_mul (by positivity : 0 < 2 ^ dimension 2 t)).mp le_rfl,?_⟩
  unfold width
  simp only [Nat.ceilDiv_eq_add_pred_div]
  exact lt_of_le_of_lt (Nat.mul_div_le _ _) (by
    have : 0 < 2 ^ dimension 2 t := by positivity
    omega)

theorem count_range (ht : 1 ≤ t) : t ≤ count 2 2 t ∧ 2 * count 2 2 t ≤ 3 * t := by
  unfold count
  omega

theorem address_range (a t : ℕ) : unitChecks a + extra t ≤ address a t ∧
    address a t ≤ unitChecks a + extra t + 1 := by
  unfold address
  omega

theorem width_works (ha : 1 < a) (ht : 1 ≤ t) (hm : 2 ∣ m)
    (hd : dimension 2 t ≤ m) (hn : width a t m ≤ 2 ^ m)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (he : Fintype.card J * sharp (width a t m) (t + 1) p ≤ ε) :
    AtDensity (width a t m) a block p ε := by
  obtain ⟨S,hc,hD⟩ := power_grid (by decide : 2 ≤ 2) hm le_rfl hd hn (dvd_mul_right _ _)
  have hm' : 1 ≤ m := le_trans (by unfold dimension; omega) hd
  have h₁ : t ≤ checks t m := by
    have := (count_range ht).1.trans (le_mul_of_one_le_right (Nat.zero_le _) hm')
    unfold checks
    omega
  have h₂ : checks t m < width a t m := lt_of_lt_of_le
    (lt_mul_of_one_lt_left (ht.trans h₁) ha) (width_bounds a t m).1
  have hs : t < width a t m := h₁.trans_lt h₂
  have h := stores_of_checks (block := block) (n := width a t m) (k := width a t m - checks t m)
    (r := checks t m) ⟨S,hc,hD⟩ (by omega) hs hp hp' he
  apply h.atDensity (by omega)
  rw [Nat.sub_sub_self h₂.le,mul_comm]
  exact (width_bounds a t m).1

/-- Sufficient dimension and enough addresses with asymptotically
one bit of address per bit of inverse check fraction. -/
theorem plan_bounds (ha : 16 ≤ a) (ht : 1 ≤ t) (hd : dimension 2 t ≤ Nat.log 2 a)
    (hx : extra t ≤ Nat.log 2 a) :
    a * (2 + count 2 2 t * unitChecks a) ≤ plan a t ∧
    plan a t ≤ a * (3 + count 2 2 t * (unitChecks a + extra t + 1)) ∧
    plan a t ≤ 4 * unitSites a * t ∧ plan a t ≤ 2 ^ address a t := by
  let w := Nat.log 2 a
  have hw : 4 ≤ w := Nat.le_log_of_pow_le (by decide) ha
  have hu : w ≤ unitChecks a := Nat.le_add_right _ _
  have hu' : unitChecks a ≤ 2 * w :=
    Nat.add_le_add_left (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le) w |>.trans
      (two_mul w).ge
  have h₀ := Nat.pow_log_le_self 2 (by omega : a ≠ 0)
  have h₁ := (Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans h₀
  obtain ⟨h₂,h₃⟩ := address_range a t
  have hl : a * (2 + count 2 2 t * unitChecks a) ≤ plan a t :=
    le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (by omega : unitChecks a ≤ address a t)) _)) (width_bounds _ _ _).1
  have hb : plan a t ≤ a * (3 + count 2 2 t * (unitChecks a + extra t + 1)) := by
    refine (width_bounds a t (address a t)).2.le.trans ?_
    rw [show 3 = 2 + 1 from rfl,add_right_comm 2 1, mul_add a _ 1,mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ h₃) _)) h₁
  have hc : plan a t ≤ 4 * unitSites a * t := by
    refine hb.trans ?_
    rw [unitSites,mul_left_comm, mul_assoc]
    apply Nat.mul_le_mul_left
    have h₄ := (count_range ht).2
    have h₅ := Nat.mul_le_mul_right (unitChecks a) h₄
    have h₆ := Nat.mul_le_mul_left (count 2 2 t)
      (by omega : unitChecks a + extra t + 1 ≤ 2 * unitChecks a + 1)
    have h₇ : 6 * t ≤ t * unitChecks a := by
      have hw' : 2 ≤ Nat.clog 2 w := by
        by_contra! hf
        have h := (Nat.le_pow_clog (by decide : 1 < 2) w).trans
          (Nat.pow_le_pow_right (by decide) (by omega : Nat.clog 2 w ≤ 1))
        omega
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (by change 6 ≤ w + Nat.clog 2 w; omega)
    rw [mul_add _ (2 * unitChecks a),mul_one,mul_left_comm (count _ _ _)] at h₆
    rw [mul_assoc,mul_assoc 3] at h₅
    rw [mul_assoc,mul_comm (unitChecks a)]
    omega
  refine ⟨hl,hb,hc,hc.trans ?_⟩
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) h₂)
  have hl' : a ≤ 2 ^ w * 2 := by rw [← pow_succ]; exact (Nat.lt_pow_succ_log_self (by decide) a).le
  rw [pow_add,unitSites]
  have hp : 2 ^ unitChecks a = 2 ^ w * 2 ^ Nat.clog 2 w := pow_add _ _ _
  rw [hp]
  calc
    _ ≤ 4 * (2 ^ w * 2 * (2 * w)) * t := by gcongr
    _ = 2 ^ w * w * (16 * t) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _))
      (Nat.le_pow_clog (by decide) _)

/-- A convenient sufficient condition using only a power of the load. -/
theorem tail (hn : n ≤ 4 * unitSites a * t) (hs : t < n) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    sharp n (t + 1) p ≤ (12 * load a p) ^ (t + 1) := by
  let j := t + 1
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos _
  have hc : (n : ℝ) ≤ 4 * unitSites a * (j : ℝ) :=
    by exact_mod_cast (hn.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  have h₁ : (n.choose j : ℝ) ≤ (12 * (unitSites a : ℝ)) ^ j := by
    calc
      _ ≤ (n : ℝ) ^ j / j.factorial := Nat.choose_le_pow_div j n
      _ ≤ (4 * (unitSites a : ℝ) * j) ^ j / j.factorial := by gcongr
      _ = (4 * (unitSites a : ℝ)) ^ j * ((j : ℝ) ^ j / j.factorial) := by
        rw [mul_pow,mul_div_assoc]
      _ ≤ (4 * (unitSites a : ℝ)) ^ j * exp j :=
        mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp _ (Nat.cast_nonneg _) j) (by positivity)
      _ ≤ (4 * (unitSites a : ℝ)) ^ j * 3 ^ j := by
        rw [← mul_one (j : ℝ),exp_natCast_mul]
        gcongr
        linarith [exp_one_lt_d9]
      _ = _ := by rw [← mul_pow]; congr 1; ring
  rw [load,← mul_assoc,mul_pow]
  exact (sharp_le_choose hs hp hp').trans
    (mul_le_mul_of_nonneg_right h₁ (by positivity))

theorem works (ha : 16 ≤ a) (ht : 1 ≤ t) (hd : dimension 2 t ≤ Nat.log 2 a)
    (hx : extra t ≤ Nat.log 2 a) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (he : Fintype.card J * (12 * load a p) ^ (t + 1) ≤ ε) :
    AtDensity (plan a t) a block p ε := by
  obtain ⟨hl,_,hc,hn⟩ := plan_bounds ha ht hd hx
  have hu : Nat.log 2 a ≤ unitChecks a := Nat.le_add_right _ _
  have h₁ : 4 ≤ Nat.log 2 a := Nat.le_log_of_pow_le (by decide) ha
  have h₂ := (count_range ht).1.trans (le_mul_of_one_le_right (Nat.zero_le _)
    (by omega : 1 ≤ unitChecks a))
  have h₃ := hd.trans (hu.trans (le_trans (Nat.le_add_right _ _) (address_range a t).1))
  have hs : t < plan a t := (lt_of_lt_of_le (by omega :
    t < 2 + count 2 2 t * unitChecks a)
    (le_mul_of_one_le_left (Nat.zero_le _) (by omega : 1 ≤ a))).trans_le hl
  exact width_works (by omega) ht (dvd_mul_right _ _) h₃ hn hp hp'
    ((mul_le_mul_of_nonneg_left (tail hc hs hp hp') (Nat.cast_nonneg _)).trans he)

end StabCode.Memory.RateGrid
