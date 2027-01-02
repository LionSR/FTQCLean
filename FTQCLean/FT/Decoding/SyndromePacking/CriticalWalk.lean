/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SyndromePacking.SyndromeQueries
import FTQCLean.ForMathlib.Fintype.Enumeration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Logic.Equiv.Bool

/-!
# Ambiguous paths at criticality

Give a symmetric walk weight zero if it leaves a strip and otherwise
weight it by the terminal cosine eigenfunction. Its signs supply the
error mask on a uniformly chosen path. The normalizer is exact.
A change of measure on every prefix proves all local stochastic
constraints. Reversing every sign of the walk preserves the weight
and flips the root bit while keeping the full syndrome fixed.

The connection between survival in a strip and the cube-root scale
is familiar from branching random walks with absorption, e.g. Jaffuel,
arXiv:0911.2227, Proposition 1.4. The law here is a single correlated
mask chosen before the syndrome is read.
-/

open Finset Matrix Real

namespace SyndromePacking.Critical.Walk

open BranchCode BranchCode.Blocks

variable {n b h m : ℕ} {p u : ℝ} {z : ℤ}

/-- The absorbing endpoints are `±(h+1)`. -/
noncomputable def angle (h : ℕ) := π / (2 * (h + 1 : ℝ))

theorem angle_pos (h : ℕ) : 0 < angle h := by unfold angle; positivity

theorem edge (h : ℕ) : (h + 1 : ℝ) * angle h = π / 2 := by
  unfold angle
  field_simp

theorem angle_cos_pos (hh : 0 < h) : 0 < cos (angle h) := by
  have hθ := angle_pos h
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  exact cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by nlinarith [edge h]⟩

noncomputable def potential (h : ℕ) (z : ℤ) : ℝ :=
  if |z| ≤ (h : ℤ) then cos (z * angle h) else 0

theorem potential_nonneg (h : ℕ) (z : ℤ) : 0 ≤ potential h z := by
  unfold potential
  split
  next hz =>
    have he : |(z : ℝ) * angle h| ≤ π / 2 := by
      rw [abs_mul, abs_of_pos (angle_pos h), ← edge]
      refine mul_le_mul_of_nonneg_right ?_ (angle_pos h).le
      exact_mod_cast (show |z| ≤ (h : ℤ) + 1 by omega)
    exact cos_nonneg_of_mem_Icc (abs_le.mp he)
  next => exact le_rfl

theorem potential_le (h : ℕ) (z : ℤ) : potential h z ≤ 1 :=
  by unfold potential; split <;> first | exact cos_le_one _ | exact zero_le_one

theorem potential_eq (hz : |z| ≤ (h : ℤ) + 1) : potential h z = cos (z * angle h) := by
  rw [potential]
  split
  next => rfl
  next hn =>
    rw [abs_le] at hz hn
    rcases (show z = h + 1 ∨ z = -((h : ℤ) + 1) by omega) with rfl | rfl
    · push_cast
      rw [edge, Real.cos_pi_div_two]
    · push_cast
      rw [neg_mul, Real.cos_neg, edge, Real.cos_pi_div_two]

theorem eigen (hz : |z| ≤ (h : ℤ)) :
    potential h (z + 1) + potential h (z - 1) = 2 * cos (angle h) * potential h z := by
  have hh := abs_le.mp hz
  rw [potential_eq (abs_le.mpr (by omega)), potential_eq (abs_le.mpr (by omega)),
    potential_eq (by omega)]
  push_cast
  rw [add_mul, sub_mul, one_mul, Real.cos_add, Real.cos_sub]
  ring

/-- Unnormalized weight of a particular walk. -/
noncomputable def weight (h : ℕ) : (n : ℕ) → ℤ → (Fin n → Bool) → ℝ
  | 0, z, _ => potential h z
  | n + 1, z, x =>
    if |z| ≤ (h : ℤ) then weight h n (z + F2.boolSpin ℤ (x 0)) (Fin.tail x) else 0

theorem bounds (h : ℕ) (z : ℤ) (x : Fin n → Bool) :
    0 ≤ weight h n z x ∧ weight h n z x ≤ 1 := by
  induction n generalizing z with
  | zero => exact ⟨potential_nonneg _ _, potential_le _ _⟩
  | succ n ih =>
    rw [weight]
    split
    next => exact ih _ _
    next => exact ⟨le_rfl, zero_le_one⟩

theorem start (x : Fin n → Bool) (hw : weight h n z x ≠ 0) : |z| ≤ (h : ℤ) := by
  by_contra hbad
  cases n <;> simp [weight, potential, hbad] at hw

theorem total (h n : ℕ) (z : ℤ) :
    ∑ x, weight h n z x = (2 * cos (angle h)) ^ n * potential h z := by
  induction n generalizing z with
  | zero => simp [weight]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ => Bool)) (weight h _ z),
      Fintype.sum_prod_type, Fintype.sum_bool]
    by_cases hz : |z| ≤ (h : ℤ)
    · simp only [Fin.consEquiv_apply, weight, hz, ite_true, Fin.cons_zero, Fin.tail_cons,
        F2.boolSpin, Bool.false_eq_true, ite_false, ← sub_eq_add_neg, ih, ← mul_add, eigen hz]
      ring
    · simp [weight, hz, potential]

/-- Simultaneous sign reversal, giving the complementary mask. -/
def flip (n : ℕ) : Equiv.Perm (Fin n → Bool) :=
  Equiv.piCongrRight fun _ => Equiv.boolNot

theorem symmetry (h : ℕ) (z : ℤ) (x : Fin n → Bool) :
    weight h n (-z) (flip n x) = weight h n z x := by
  induction n generalizing z with
  | zero => simp [weight, potential]
  | succ n ih =>
    have ht : Fin.tail (flip (n + 1) x) = flip n (Fin.tail x) := rfl
    have hs : F2.boolSpin ℤ (flip (n + 1) x 0) = -F2.boolSpin ℤ (x 0) := by
      change F2.boolSpin ℤ (!(x 0)) = _
      cases x 0 <;> norm_num [F2.boolSpin]
    rw [weight, weight, abs_neg, ht, hs, ← neg_add, ih]

/-- A positive-weight word stays in the strip after every prefix. -/
theorem strip (x : Fin n → Bool) (hw : weight h n z x ≠ 0) (j : Fin n) :
    |z + ∑ i ∈ Iic j, F2.boolSpin ℤ (x i)| ≤ (h : ℤ) := by
  induction n generalizing z with
  | zero => exact j.elim0
  | succ n ih =>
    have hz := start x hw
    rw [weight, ite_eq_left hz] at hw
    have hs : (Iic j : Finset (Fin (n + 1))) = univ.filter fun i => i ≤ j := by ext; simp
    rw [hs, sum_filter, Fin.sum_univ_succ, ite_eq_left (Fin.zero_le _)]
    cases j using Fin.cases with
    | zero =>
      simpa using start (Fin.tail x) hw
    | succ j =>
      have hh := ih (Fin.tail x) hw j
      have ht : (Iic j : Finset (Fin n)) = univ.filter fun i => i ≤ j := by ext; simp
      rw [ht, sum_filter, add_assoc] at hh
      simpa only [Fin.succ_le_succ_iff, Fin.tail] using hh

theorem flip_support (x : Fin n → Bool) :
    Fintype.trueSet (flip n x) = univ \ Fintype.trueSet x := by
  ext i
  rw [Fintype.mem_trueSet, mem_sdiff, Fintype.mem_trueSet]
  change (!x i) = true ↔ _
  simp

/-- A normalized survivor law. Its density with respect to a fair
walk is at most `cos(angle h)^{-n}`. -/
noncomputable def law (h : ℕ) (x : Fin n → Bool) : ℝ :=
  weight h n 0 x / (2 * cos (angle h)) ^ n

theorem law_nonneg (hh : 0 < h) (x : Fin n → Bool) : 0 ≤ law h x :=
  div_nonneg (bounds _ _ _).1 (by have := angle_cos_pos hh; positivity)

theorem law_total (hh : 0 < h) (n : ℕ) : ∑ x : Fin n → Bool, law h x = 1 := by
  have hc := angle_cos_pos hh
  simp only [law, ← sum_div, total]
  rw [show potential h 0 = 1 by simp [potential], mul_one, div_self (by positivity)]

theorem law_flip (h : ℕ) (x : Fin n → Bool) : law h (flip n x) = law h x := by
  have hs := symmetry h 0 x
  rw [neg_zero] at hs
  rw [law, law, hs]

/-- Reference product law, biased to `p` on the prefix ending at `j`
and fair on its suffix. -/
noncomputable def prior (p : ℝ) (j i : Fin n) (a : Bool) : ℝ :=
  if i ≤ j then if a then p else 1 - p else 1 / 2

theorem prior_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (j i : Fin n) (a : Bool) :
    0 ≤ prior p j i a :=
  ite_nonneg (ite_nonneg hp (sub_nonneg.mpr hp')) (by norm_num)

theorem prior_sum (p : ℝ) (j : Fin n) {T : Finset (Fin n)} (ht : T ⊆ Iic j) :
    ∑ x : Fin n → Bool with T ⊆ Fintype.trueSet x, ∏ i, prior p j i (x i) = p ^ #T := by
  let g := fun (i : Fin n) (a : Bool) => if i ∈ T → a = true then prior p j i a else 0
  have he (i : Fin n) : ∑ a, g i a = if i ∈ T then p else 1 := by
    rw [Fintype.sum_bool]
    by_cases h : i ∈ T
    · simp [g, h, prior, mem_Iic.mp (ht h)]
    · by_cases ha : i ≤ j <;> simp [g, h, prior, ha]
      ring
  have hl : ∏ i, ∑ a, g i a = p ^ #T := by
    simp_rw [he]
    rw [← prod_filter, filter_univ_mem, prod_const]
  rw [Fintype.prod_sum] at hl
  rw [← hl, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  have hx : T ⊆ Fintype.trueSet x ↔ ∀ i ∈ univ, i ∈ T → x i = true := by
    simp only [mem_univ, forall_const, subset_iff, Fintype.mem_trueSet]
  by_cases h : T ⊆ Fintype.trueSet x
  · simp only [g, prod_ite_zero, ite_eq_left h, ite_eq_left (hx.mp h)]
  · simp only [g, prod_ite_zero, ite_eq_right h, ite_eq_right (mt hx.mpr h)]

theorem phase_product (hu : 0 < u) (S : Finset (Fin n)) (x : Fin n → Bool) :
    ∏ i ∈ S, u ^ F2.boolSpin ℤ (x i) = u ^ (∑ i ∈ S, F2.boolSpin ℤ (x i)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi, ih, zpow_add₀ hu.ne']

/-- The product likelihood comparison on one surviving word. -/
theorem likelihood [NeZero b] (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : 1 ≤ u)
    (h₁ : 1 / 2 ≤ b * u * p) (h₀ : 1 / 2 ≤ b * u⁻¹ * (1 - p))
    (x : Fin n → Bool) (hw : weight h n 0 x ≠ 0) (j : Fin n) :
    (1 / 2 : ℝ) ^ n ≤ (b : ℝ) ^ (j.val + 1) * u ^ h * ∏ i, prior p j i (x i) := by
  have hp₀ := zero_lt_one.trans_le hu
  let f := fun i => if i ∈ Iic j then (b : ℝ) * u ^ F2.boolSpin ℤ (x i) else 1
  have hf : ∏ i, f i = (b : ℝ) ^ (j.val + 1) * u ^ (∑ i ∈ Iic j, F2.boolSpin ℤ (x i)) := by
    unfold f
    rw [← prod_filter, filter_univ_mem, prod_mul_distrib, prod_const, Fin.card_Iic,
      phase_product hp₀]
  have hstep (i : Fin n) : (1 / 2 : ℝ) ≤ f i * prior p j i (x i) := by
    by_cases hi : i ≤ j
    · cases he : x i
      · simpa [f, prior, hi, he, F2.boolSpin] using h₀
      · simpa [f, prior, hi, he, F2.boolSpin] using h₁
    · simp [f, prior, hi]
  have hs := strip x hw j
  rw [zero_add] at hs
  have hcost : ∏ i, f i ≤ (b : ℝ) ^ (j.val + 1) * u ^ h := by
    rw [hf, ← zpow_natCast]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hu (abs_le.mp hs).2) (by positivity)
  calc
    _ = ∏ _i : Fin n, (1 / 2 : ℝ) := by simp
    _ ≤ ∏ i, f i * prior p j i (x i) :=
      prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => hstep i)
    _ ≤ _ := by
      rw [prod_mul_distrib]
      exact mul_le_mul_of_nonneg_right hcost
        (prod_nonneg fun i _ => prior_nonneg hp hp' j i _)

/-- Mass paid to satisfy the local stochastic constraints at every
possible last prescribed level. -/
noncomputable def mass (b h n : ℕ) (u : ℝ) :=
  cos (angle h) ^ n / ((b : ℝ) * u ^ h)

theorem mass_bound [NeZero b] (hh : 0 < h) (hu : 1 ≤ u) (n : ℕ) :
    0 < mass b h n u ∧ mass b h n u ≤ 1 := by
  have hb := NeZero.pos b
  have hp₀ := zero_lt_one.trans_le hu
  have hc := angle_cos_pos hh
  unfold mass
  refine ⟨by positivity, (div_le_one_of_le₀ ?_ (by positivity))⟩
  exact (pow_le_one₀ hc.le (cos_le_one _)).trans
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hb) (one_le_pow₀ hu))

/-- The comparison to a biased prefix pays for any prescribed set.
The future is summed with unbiased weights. -/
theorem mask_law [NeZero b] (hh : 0 < h) (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : 1 ≤ u)
    (h₁ : 1 / 2 ≤ b * u * p) (h₀ : 1 / 2 ≤ b * u⁻¹ * (1 - p)) (n : ℕ) :
    MaskLaw (n := n) b n Fintype.trueSet (law h) (mass b h n u) p := by
  obtain ⟨hpos, hle⟩ := mass_bound (b := b) hh hu n
  refine ⟨law_nonneg hh, law_total hh n, hpos.le, hle, hp, fun j T ht => ?_⟩
  rw [min_eq_left j.isLt.le, ← prior_sum p j ht, mul_sum, mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : weight h n 0 x = 0
  · rw [law, hx, zero_div, mul_zero]
    exact mul_nonneg (by positivity) (prod_nonneg fun i _ => prior_nonneg hp hp' j i _)
  have hb := NeZero.pos b
  have hc := angle_cos_pos hh
  have hp₀ := zero_lt_one.trans_le hu
  calc
    _ = (weight h n 0 x * (1 / 2) ^ n) / ((b : ℝ) * u ^ h) := by
      rw [law, mass, mul_pow, div_pow, one_pow]
      field_simp
    _ ≤ (1 / 2) ^ n / ((b : ℝ) * u ^ h) :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (bounds _ _ _).2)
        (by positivity)
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      exact (likelihood (b := b) hp hp' hu h₁ h₀ x hx j).trans_eq (by rw [pow_succ]; ring)

/-- A convenient likelihood tilt, exact at the transition. -/
noncomputable def odds (b : ℕ) (p : ℝ) := 2 * b * (1 - p)

theorem odds_bounds [NeZero b] (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) :
    1 ≤ odds b p ∧ odds b p ≤ 2 * b := by
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  unfold odds
  constructor <;> nlinarith

theorem critical [NeZero b] (hh : 0 < h) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hc : 1 ≤ base b p) (n : ℕ) :
    MaskLaw (n := n) b n Fintype.trueSet (law h) (mass b h n (odds b p)) p := by
  have hu := (odds_bounds (b := b) hp hp').1
  refine mask_law hh hp (by linarith) hu ?_ ?_ n
  · have hs := one_le_pow₀ hc (n := 2)
    rw [base, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hp
      (show 0 ≤ 1 - p by linarith))] at hs
    unfold odds
    linarith
  · rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (by linarith)]
    unfold odds
    exact le_of_eq (by ring)

variable [NeZero b] [NeZero n]

/-- The same distribution defeats all predictors of the root,
including those that know the law and use the full syndrome. -/
theorem miss (hh : 0 < h) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hc : 1 ≤ base b p)
    (δ : (Node b n n → F2) → F2) :
    mass b h n (odds b p) / 2 ≤ risk (H b n n) (root b n n)
      (along b n Fintype.trueSet (law h) (mass b h n (odds b p))) δ := by
  unfold risk
  have hw := critical hh hp hp' hc n
  have his := hw.paired (flip n) (law_flip h)
    (fun D => δ (H b n n *ᵥ F2.indicator D) ≠ F2.indicator D (root b n n)) 0
  simp only [Nat.cast_zero, zero_div, sub_zero, mul_one] at his
  refine his (fun x => ⟨∅, le_rfl, fun f _ => ?_⟩)
  rw [flip_support]
  exact ambiguous δ f _

omit [NeZero n] in
theorem survival (hm : 0 < m) (hn : n ≤ m ^ 3) :
    (1 / 2 : ℝ) ^ m ≤ cos (angle (2 * m)) ^ n := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc := angle_cos_pos (show 0 < 2 * m by omega)
  have ha : angle (2 * m) ≤ 1 / m := by
    unfold angle
    push_cast
    rw [div_le_div_iff₀ (by positivity) hm']
    nlinarith [Real.pi_lt_four]
  have hblock : 1 / 2 ≤ cos (angle (2 * m)) ^ (m ^ 2) := by
    have hsq := pow_le_pow_left₀ (angle_pos _).le ha 2
    rw [div_pow, one_pow, le_div_iff₀ (by positivity)] at hsq
    have hl := Real.one_sub_sq_div_two_le_cos (x := angle (2 * m))
    have hb := one_add_mul_le_pow (show -2 ≤ cos (angle (2 * m)) - 1 by linarith) (m ^ 2)
    rw [add_sub_cancel, Nat.cast_pow] at hb
    linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (m : ℝ))]
  refine (pow_le_pow_left₀ (by norm_num) hblock m).trans ?_
  rw [← pow_mul, ← pow_succ]
  exact pow_le_pow_of_le_one hc.le (cos_le_one _) hn

omit [NeZero n] in
theorem cube_mass (hm : 0 < m) (hn : n ≤ m ^ 3) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) :
    (1 / (8 * (b : ℝ) ^ 2)) ^ m / b ≤ mass b (2 * m) n (odds b p) := by
  have hb := NeZero.pos b
  obtain ⟨hu, hu'⟩ := odds_bounds (b := b) hp hp'
  have hu₀ := zero_lt_one.trans_le hu
  calc
    _ = (1 / 2 : ℝ) ^ m / (b * (2 * (b : ℝ)) ^ (2 * m)) := by
      rw [pow_mul, show (8 * (b : ℝ) ^ 2) = 2 * (2 * (b : ℝ)) ^ 2 by ring, div_pow,
        mul_pow, div_pow, one_pow]
      ring
    _ ≤ _ := by
      have hc := angle_cos_pos (show 0 < 2 * m by omega)
      unfold mass
      exact div_le_div₀ (by positivity) (survival hm hn) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu₀.le hu' _) (by positivity))

/-- **Matching cube-root scale.** The detector has row width `b+1`,
column width two, and protected-bit distance `n`. One can take `m` to
be the least integer with `n ≤ m³`. -/
theorem cube_lower (hm : 0 < m) (hn : n ≤ m ^ 3) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hc : 1 ≤ base b p) :
    ∃ ρ, IsLocalStochastic ρ (fun _ => p) ∧
      ∀ δ, (1 / (8 * (b : ℝ) ^ 2)) ^ m / b / 2 ≤ risk (H b n n) (root b n n) ρ δ := by
  have hh : 0 < 2 * m := by omega
  exact ⟨_, (critical hh hp hp' hc n).localStochastic, fun δ =>
    (div_le_div_of_nonneg_right (cube_mass hm hn hp hp') (by norm_num)).trans
      (miss hh hp hp' hc δ)⟩

end SyndromePacking.Critical.Walk
