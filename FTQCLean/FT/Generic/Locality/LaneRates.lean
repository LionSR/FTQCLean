/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.SeqThreshold
import FTQCLean.FT.Generic.CoherentNoise.FragileTower

/-!
# The rates of a concatenation on two lines

At every level of a concatenation on two lines a location of the circuit is performed by a bounded
number `E` of locations on the lines (Gottesman, Section 15.2.2, Figure 15.3), and the circuit on
the lines is then compiled by the gadgets of the next lower level. So the rates of the faults are
mapped by `Kit.laneRate`, which multiplies them by `2 E`, and by `Kit.fragTrunc`. Below the
threshold for gadgets that are `2 E` times as large the rate of the ordinary locations falls doubly
exponentially and that of the preparations of the magic states stays bounded.

## Main definitions

* `Kit.laneRate`: the rates of the locations performed by `E` locations.
* `Kit.laneSeq`: the rates at the levels.

## Main statements

* `Kit.laneSeq_false_le`: **the rate of the ordinary locations**; `Kit.laneSeq_false_le_half_pow`:
  its doubly exponential decrease for gadgets of a bounded size.
* `Kit.laneSeq_true_le`: **the rate of the preparations of the magic states.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.2.2, Figure 15.3, eqs. (15.91)-(15.96).
-/

open Finset

namespace HilbertMB

namespace Kit

open QHam QCoh CoherentTower

/-! ### The locations on two lines that perform one location -/

/-- **The map of the two rates by the arrangement on two lines**: a location is faulty if one of at
most `E` ordinary locations is faulty or, if it is fragile, one fragile location. -/
noncomputable def laneRate (E : ℕ) (r : Bool → ℝ) (b : Bool) : ℝ :=
  (1 + r false) ^ E * (1 + if b then r true else 0) - 1

theorem laneRate_nonneg (E : ℕ) {r : Bool → ℝ} (hr : 0 ≤ r) : 0 ≤ laneRate E r := fun b => by
  have h0 : 0 ≤ r false := hr false
  have h1 : 0 ≤ r true := hr true
  refine sub_nonneg.2 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) ?_)
  split_ifs <;> linarith

theorem laneRate_false_le {E : ℕ} {r : Bool → ℝ} (hr : 0 ≤ r) (h : E * r false ≤ 1 / 2) :
    laneRate E r false ≤ 2 * E * r false := by
  have h1 := QHam.one_add_pow_sub_one_le E (hr false) h
  rw [laneRate, ite_eq_right Bool.false_ne_true, add_zero, mul_one]
  exact h1

theorem laneRate_true_le {E : ℕ} {r : Bool → ℝ} (hr : 0 ≤ r) (h : E * r false ≤ 1 / 2)
    (h' : r true ≤ 1) : laneRate E r true ≤ r true + 4 * (E * r false) := by
  have h1 := QHam.one_add_pow_sub_one_le E (hr false) h
  have h2 : 0 ≤ r true := hr true
  have h3 : 0 ≤ E * r false := mul_nonneg (Nat.cast_nonneg _) (hr false)
  rw [laneRate, ite_eq_left rfl]
  nlinarith

/-! ### The levels -/

variable (N : ℕ → ℕ) (t E : ℕ) (p : ℝ)

/-- **The rates at the levels** of a concatenation on two lines, `N m` being the number of locations
of an extended rectangle of the gadgets of the level `m`. -/
noncomputable def laneSeq : ℕ → Bool → ℝ
  | 0 => fun _ => p
  | m + 1 => fragTrunc (N m) t (laneRate E (laneSeq m))

variable {N t E p}

theorem laneSeq_nonneg (hp0 : 0 ≤ p) : ∀ m, 0 ≤ laneSeq N t E p m
  | 0 => fun _ => hp0
  | m + 1 => fragTrunc_nonneg _ _ (laneRate_nonneg E (laneSeq_nonneg hp0 m))

section Below

variable {a g : ℝ} (ht : 1 ≤ t) (hE : 1 ≤ E) (ha : 1 ≤ a) (hg : 1 ≤ g)
  (hN : ∀ m, (N m : ℝ) ≤ a * g ^ m) (hp0 : 0 ≤ p) (hp : p ≤ seqThreshold (2 * E * a) g t)

include hE ha in
theorem two_le_laneSize : 2 ≤ 2 * E * a := by
  have h1 : (1 : ℝ) ≤ E := Nat.one_le_cast.2 hE
  nlinarith

include ht hE ha hg hp in
/-- `128 a p ≤ 1` below the threshold, `a` being the size on two lines. -/
theorem laneSize_mul_le : 128 * (2 * E * a) * p ≤ 1 := by
  have h2 := two_le_laneSize hE ha
  exact mul_le_of_le_seqThreshold_of_two_le ht (one_le_two.trans h2) hg hp h2

include hE ha hg hN hp0 in
/-- The sizes on two lines times the rate of the ordinary locations. -/
theorem laneSize_mul_rate_le {m : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ p / (2 * g ^ (t + 1)) ^ m) :
    2 * E * N m * q ≤ 2 * E * a * p / 2 ^ m ∧ 2 * E * q ≤ 2 * E * a * p / 2 ^ m ∧
      2 * E * a * p / 2 ^ m ≤ 2 * E * a * p := by
  have hA := one_le_two.trans (two_le_laneSize hE ha)
  have h1 : (1 : ℝ) ≤ E := Nat.one_le_cast.2 hE
  refine ⟨size_mul_le hA hg hq0 hq ?_, size_mul_le hA hg hq0 hq ?_,
    div_le_self (by positivity) (one_le_pow₀ one_le_two)⟩
  · rw [mul_assoc (2 * (E : ℝ))]
    exact mul_le_mul_of_nonneg_left (hN m) (by positivity)
  · rw [mul_assoc (2 * (E : ℝ))]
    exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le ha
      (one_le_pow₀ hg))

include ht hE ha hg hN hp0 hp in
/-- **One level of the recursion** for the rate of the ordinary locations: the next rate is at most
the power `t + 1` of the rate times a constant. -/
theorem laneSeq_succ_false_le {m : ℕ} (ih : laneSeq N t E p m false ≤ p / (2 * g ^ (t + 1)) ^ m) :
    laneSeq N t E p (m + 1) false ≤
      2 * (4 * (2 * E * a * g ^ m)) ^ (t + 1) * laneSeq N t E p m false ^ (t + 1) := by
  have hr := laneSeq_nonneg (N := N) (t := t) (E := E) hp0 m
  have hq0 : 0 ≤ laneSeq N t E p m false := hr false
  obtain ⟨h1, h2, h3⟩ := laneSize_mul_rate_le hE ha hg hN hp0 hq0 ih
  have h4 := laneSize_mul_le ht hE ha hg hp
  have hl0 : 0 ≤ laneRate E (laneSeq N t E p m) false := laneRate_nonneg E hr false
  have hl := laneRate_false_le (E := E) hr (by linarith)
  change truncRate (N m) t (laneRate E (laneSeq N t E p m) false) ≤ _
  generalize laneSeq N t E p m false = q at *
  generalize laneRate E (laneSeq N t E p m) false = q' at *
  have h5 : (N m : ℝ) * q' ≤ N m * (2 * E * q) :=
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
  have hsm : (1 + 4 * q') ^ N m ≤ 2 :=
    one_add_pow_le_two _ (by positivity) (by linarith) (by linarith)
  have h6 : ((N m).choose (t + 1) : ℝ) ≤ (a * g ^ m) ^ (t + 1) := by
    refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) (hN m) (t + 1))
    exact_mod_cast Nat.choose_le_pow _ _
  have h7 := pow_le_pow_left₀ hl0 hl (t + 1)
  refine (truncRate_le hl0 hsm).trans ?_
  calc truncConst (N m) t * q' ^ (t + 1)
      ≤ 2 * (a * g ^ m) ^ (t + 1) * 4 ^ (t + 1) * (2 * E * q) ^ (t + 1) := by
        unfold truncConst
        gcongr
    _ = _ := by
        rw [mul_assoc (2 * (E : ℝ)), mul_pow 4, mul_pow (2 * (E : ℝ)), mul_pow (2 * (E : ℝ))]
        ring

include ht hE ha hg hN hp0 hp in
/-- **The rate of the ordinary locations at the level `m`** of a concatenation on two lines
(Gottesman, eqs. (15.91)-(15.96)). -/
theorem laneSeq_false_le : ∀ m, laneSeq N t E p m false ≤ p / (2 * g ^ (t + 1)) ^ m
  | 0 => by
    rw [pow_zero, div_one]
    exact le_rfl
  | m + 1 =>
    have ih := laneSeq_false_le m
    (laneSeq_succ_false_le ht hE ha hg hN hp0 hp ih).trans (seq_step_le ht
      (one_le_two.trans (two_le_laneSize hE ha)) hg hp0 hp
        (laneSeq_nonneg (N := N) (t := t) (E := E) hp0 m false) ih le_rfl)

include ht hE ha hg hN hp0 hp in
/-- **The rate of the preparations of the magic states at the level `m`** of a concatenation on two
lines. -/
theorem laneSeq_true_le : ∀ m, laneSeq N t E p m true ≤
    13 * (2 * E * a * p) - 12 * (2 * E * a * p / 2 ^ m)
  | 0 => by
    have h1 := two_le_laneSize hE ha
    change p ≤ _
    rw [pow_zero, div_one]
    nlinarith
  | m + 1 => by
    have ih := laneSeq_true_le m
    have hr := laneSeq_nonneg (N := N) (t := t) (E := E) hp0 m
    have hq0 : 0 ≤ laneSeq N t E p m false := hr false
    obtain ⟨h1, h2, h3⟩ := laneSize_mul_rate_le hE ha hg hN hp0 hq0
      (laneSeq_false_le ht hE ha hg hN hp0 hp m)
    have h4 := laneSize_mul_le ht hE ha hg hp
    have h0 : 0 ≤ 2 * E * a * p / 2 ^ m := (mul_nonneg (by positivity) hq0).trans h2
    have hl := laneRate_false_le (E := E) hr (by linarith)
    have hl' := laneRate_true_le (E := E) hr (by linarith) (by linarith)
    have h5 : (N m : ℝ) * laneRate E (laneSeq N t E p m) false ≤
        N m * (2 * E * laneSeq N t E p m false) :=
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
    have h6 : 2 * E * a * p / 2 ^ (m + 1) = 2 * E * a * p / 2 ^ m / 2 := by
      rw [pow_succ, div_div]
    change laneRate E (laneSeq N t E p m) true +
      4 * N m * laneRate E (laneSeq N t E p m) false ≤ _
    rw [h6]
    linarith

include ht hE ha hg hN hp0 hp in
/-- **Every level satisfies the smallness conditions** of Lemma 15.7. -/
theorem laneSeq_small (m : ℕ) : 32 * N m * laneRate E (laneSeq N t E p m) false ≤ 1 ∧
    8 * laneRate E (laneSeq N t E p m) true ≤ 1 := by
  have hr := laneSeq_nonneg (N := N) (t := t) (E := E) hp0 m
  have hq0 : 0 ≤ laneSeq N t E p m false := hr false
  obtain ⟨h1, h2, h3⟩ := laneSize_mul_rate_le hE ha hg hN hp0 hq0
    (laneSeq_false_le ht hE ha hg hN hp0 hp m)
  have h0 : 0 ≤ 2 * E * a * p / 2 ^ m := (mul_nonneg (by positivity) hq0).trans h2
  have h4 := laneSize_mul_le ht hE ha hg hp
  have h7 := laneSeq_true_le ht hE ha hg hN hp0 hp m
  have hl := laneRate_false_le (E := E) hr (by linarith)
  have hl' := laneRate_true_le (E := E) hr (by linarith) (by linarith)
  have h5 : (N m : ℝ) * laneRate E (laneSeq N t E p m) false ≤
      N m * (2 * E * laneSeq N t E p m false) :=
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
  exact ⟨by linarith, by linarith⟩

omit hg hp in
include ht hE ha hp0 in
/-- **The doubly exponential decrease of the rate of the ordinary locations** (Gottesman, eq.
(15.96)), for gadgets whose size does not depend on the level. -/
theorem laneSeq_false_le_half_pow (hN : ∀ m, (N m : ℝ) ≤ a)
    (hp : p ≤ seqThreshold (2 * E * a) 1 t) (m : ℕ) :
    laneSeq N t E p m false ≤ (1 / 2) ^ 2 ^ m := by
  have hN' : ∀ m, (N m : ℝ) ≤ a * 1 ^ m := fun m => by simpa using hN m
  have hA := two_le_laneSize hE ha
  set C : ℝ := 2 * (4 * (2 * E * a)) ^ (t + 1) with hC
  have hP : (1 : ℝ) ≤ (4 * (2 * E * a)) ^ (t + 1) := one_le_pow₀ (by linarith)
  have hC1 : 1 ≤ C := by linarith
  have key : ∀ m, C * laneSeq N t E p m false ≤ (1 / 2) ^ 2 ^ m := by
    intro m
    induction m with
    | zero =>
      have h1 := mul_le_mul_of_nonneg_left hp (show 0 ≤ C by positivity)
      refine h1.trans (le_of_eq ?_)
      rw [seqThreshold, mul_one, hC, pow_zero, pow_one]
      field_simp
      norm_num
    | succ m ih =>
      have h1 := laneSeq_succ_false_le ht hE ha le_rfl hN' hp0 hp
        (laneSeq_false_le ht hE ha le_rfl hN' hp0 hp m)
      have h0 : 0 ≤ laneSeq N t E p m false :=
        laneSeq_nonneg (N := N) (t := t) (E := E) hp0 m false
      rw [one_pow, mul_one, ← hC] at h1
      generalize laneSeq N t E p m false = q at *
      have h2 : q ≤ 1 := (le_mul_of_one_le_left h0 hC1).trans
        (ih.trans (pow_le_one₀ (by norm_num) (by norm_num)))
      calc C * laneSeq N t E p (m + 1) false ≤ C * (C * q ^ (t + 1)) := by gcongr
        _ ≤ C * (C * q ^ 2) := by
          have := pow_le_pow_of_le_one h0 h2 (show 2 ≤ t + 1 by omega)
          gcongr
        _ = (C * q) ^ 2 := by ring
        _ ≤ ((1 / 2) ^ 2 ^ m) ^ 2 := pow_le_pow_left₀ (by positivity) ih 2
        _ = _ := by rw [← pow_mul, ← pow_succ]
  exact (le_mul_of_one_le_left (laneSeq_nonneg (N := N) (t := t) (E := E) hp0 m false) hC1).trans
    (key m)

end Below

end Kit

end HilbertMB
