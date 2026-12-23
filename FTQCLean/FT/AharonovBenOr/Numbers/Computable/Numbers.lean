/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Digits

/-!
# Polynomial-time complex numbers

Dyadic approximations with error bounds, closure under ring operations, contracting iterations, and
algebraic numbers.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

/-!
## Binary subtraction with a possible incoming borrow
-/

section

open Fast (fst snd)

abbrev Borrow := (Bool × Bool) × Pair

def borrowCode := both (both flag flag) numerals

def borrow (p : Pair) : Borrow :=
  (order p, p.1 - p.2, p.1 - p.2 - 1)

/-- Store the positive part and its predecessor. The high-column
comparison resolves the two cases where a subtraction saturates. -/
def columnSub (b : Bool × Bool) (r : Borrow) : Borrow :=
  let even := 2 * r.2.1
  let before := if r.1.1 then 0 else Nat.bit true r.2.2
  let after := if r.1.2 then Nat.bit true r.2.1 else 0
  (columnOrder b r.1,
    if b.1 then if b.2 then (even, before) else (after, even)
    else if b.2 then (before, 2 * r.2.2) else (even, before))

theorem columnSub_spec (p : Pair) :
    columnSub (low p) (borrow (high p 1)) = borrow p := by
  apply Prod.ext
  · exact columnOrder_spec p
  have ha := Nat.mod_two_of_bodd p.1
  have hb := Nat.mod_two_of_bodd p.2
  cases h : p.1.bodd <;> cases k : p.2.bodd <;>
    simp [columnSub, borrow, low, order, high, h, k] at ha hb ⊢ <;>
    split_ifs <;> omega

theorem columnSub_fast : Fast₂ (both flag flag) borrowCode borrowCode columnSub := by
  let a := both (both flag flag) borrowCode
  have f : Fast a binary fun p => p.2.2.1 := fst.comp (snd.comp snd)
  have g : Fast a binary fun p => p.2.2.2 := snd.comp (snd.comp snd)
  have pre := (fst.comp (fst.comp snd) : Fast a flag _).cond (Fast.const 0)
    (Fast₂.bit.comp (Fast.const true) g)
  have post := (snd.comp (fst.comp snd) : Fast a flag _).cond
    (Fast₂.bit.comp (Fast.const true) f) (Fast.const 0)
  have even := Fast.double.comp f
  apply Fast₂.mk
  exact (columnOrder_fast.comp fst (fst.comp snd)).pair
    ((fst.comp fst).cond ((snd.comp fst).cond (even.pair pre) (post.pair even))
      ((snd.comp fst).cond (pre.pair (Fast.double.comp g)) (even.pair pre)))

end

/-!
## Removing cancelling high bits from signed dyadics
-/

theorem Fast₂.binary_sub : Fast₂ binary binary binary Nat.sub := by
  have h : Fast numerals binary Prod.fst := Fast.fst
  have hr : Bound (length numerals) (fun p => (borrowCode (borrow p)).length) := by
    apply (((Bound.const _ 12).mul h.binary_bound).add (Bound.const _ 13)).mono
    intro p
    have hs : (both flag flag (order p)).length = 4 := rfl
    rw [borrowCode, both, pair_length]
    simp only [borrow, hs]
    simp only [numerals, both, pair_length, binary_length]
    have hx := Nat.size_le_size (Nat.sub_le p.1 p.2)
    have hy := Nat.size_le_size (Nat.sub_le (p.1 - p.2) 1)
    omega
  have hh := Fast.columns_rec (F := borrow) columnSub_fast columnSub_spec hr
  exact Fast.fst.comp (Fast.snd.comp hh)

def balance (p : Signed) : Signed := (p.1 - p.2, p.2 - p.1)

def reduceDigit (p : Digit) : Digit := (balance p.1, balance p.2)

theorem balance_fast : Fast signed signed balance :=
  (Fast₂.binary_sub.comp Fast.fst Fast.snd).pair (Fast₂.binary_sub.comp Fast.snd Fast.fst)

theorem reduce_fast : Fast digitCode digitCode reduceDigit :=
  (balance_fast.comp Fast.fst).pair (balance_fast.comp Fast.snd)

theorem balance_value (p : Signed) : Signed.value (balance p) = Signed.value p := by
  simp only [balance, Signed.value]
  rcases le_total p.1 p.2 with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, Nat.cast_sub h]
    ring
  rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, Nat.cast_sub h, sub_zero]

theorem reduce_value (p : Digit) : Digit.value (reduceDigit p) = Digit.value p :=
  Complex.ext (balance_value _) (balance_value _)

theorem balance_bound (p : Signed) :
    ((balance p).1 : ℝ) ≤ |Signed.value p| ∧ ((balance p).2 : ℝ) ≤ |Signed.value p| := by
  have h (a b : ℕ) : ((a - b : ℕ) : ℝ) ≤ |(a : ℝ) - b| := by
    rcases le_total a b with ha | ha
    · rw [Nat.sub_eq_zero_of_le ha, Nat.cast_zero]
      exact abs_nonneg _
    rw [Nat.cast_sub ha]
    exact le_abs_self _
  exact ⟨h _ _, (h p.2 p.1).trans_eq (abs_sub_comm _ _)⟩

theorem reduced_within (p : Digit) (h : ‖Digit.value p‖ ≤ n) : Within (reduceDigit p) n := by
  have hx := (Complex.abs_re_le_norm _).trans h
  have hy := (Complex.abs_im_le_norm _).trans h
  exact ⟨Nat.cast_le.mp ((balance_bound p.1).1.trans hx),
    Nat.cast_le.mp ((balance_bound p.1).2.trans hx),
    Nat.cast_le.mp ((balance_bound p.2).1.trans hy),
    Nat.cast_le.mp ((balance_bound p.2).2.trans hy)⟩

/-!
## Error accounting for Gaussian dyadics at arbitrary scales
-/

section

def dyad (k : ℕ) (v : Digit) := (radius k : ℂ) * Digit.value v

def Accurate (k : ℕ) (v : Digit) (z : ℂ) (C : ℝ) :=
  ‖dyad k v - z‖ ≤ C * radius k

variable {v w : Digit} {C D : ℝ}

theorem scale_dyad (k : ℕ) (v : Digit) : (2 : ℂ) ^ k * dyad k v = Digit.value v := by
  have he : (2 : ℂ) ^ k * (radius k : ℂ) = 1 := by exact_mod_cast radius_cancel k
  rw [dyad, ← mul_assoc, he, one_mul]

theorem accurate_iff :
    Accurate k v z C ↔ ‖Digit.value v - (2 : ℂ) ^ k * z‖ ≤ C := by
  rw [Accurate, ← scaled_bound, ← rescale, scale_dyad]

theorem Accurate.mono (h : Accurate k v z C) (hc : C ≤ D) : Accurate k v z D :=
  le_trans h (mul_le_mul_of_nonneg_right hc (radius_pos k).le)

def rescaleDigit (k l : ℕ) (v : Digit) := Digit.cut (2 ^ k) (2 ^ l) v

theorem rescale_error (k l : ℕ) (v : Digit) :
    Accurate k (rescaleDigit k l v) (dyad l v) 2 := by
  rw [accurate_iff, dyad, ← mul_assoc]
  have he : (((2 ^ k : ℕ) / (↑(2 ^ l : ℕ) : ℝ) : ℝ) : ℂ) =
      (2 : ℂ) ^ k * (radius l : ℂ) := by
    simp [radius, div_eq_mul_inv]
  rw [← he]
  exact FinitePrecision.digit_cut _ _ (by positivity)

theorem Accurate.rescale (h : Accurate l v z C) (hc : C * radius l ≤ radius k) :
    Accurate k (rescaleDigit k l v) z 3 := by
  have hh := rescale_error k l v
  unfold Accurate at *
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hh (h.trans hc)).trans_eq (by ring))

theorem rescale_fast {p q : α → ℕ} {v : α → Digit} (hp : Fast a unary p)
    (hq : Fast a unary q) (hv : Fast a digitCode v) :
    Fast a digitCode fun i => rescaleDigit (p i) (q i) (v i) :=
  digit_cut hp hq hv

theorem shift_error (C : ℝ) : ∃ p : ℕ, ∀ k : ℕ, C * radius (k + p) ≤ radius k := by
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ) < 2 by norm_num)
  refine ⟨p, fun k => ?_⟩
  rw [radius_add, mul_left_comm]
  have hc : C * radius p ≤ 1 :=
    (mul_le_mul_of_nonneg_right hp.le (radius_pos p).le).trans_eq (radius_cancel p)
  exact mul_le_of_le_one_right (radius_pos k).le hc

end

/-!
## Polynomial-time complex numbers and uniform evaluation on bounded domains
-/

section

/-- One signed Gaussian integer per requested precision. The signs are
encoded by pairs of natural numbers written in binary. -/
def PolyNumber (z : ℂ) :=
  ∃ v : ℕ → Digit, Fast unary digitCode v ∧ ∀ k, Accurate k (v k) z 3

/-- The machine is total on all inputs. Only its approximation guarantee
is restricted to the indicated domain. -/
structure Calculates (a : α → Bits) (P : α → Prop) (f : α → ℂ) : Prop where
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, P i → ‖f i‖ ≤ C
  eval : ∃ v : α → ℕ → Digit, Fast₂ a unary digitCode v ∧
    ∀ i, P i → ∀ k, Accurate k (v i k) (f i) 3

variable {P : α → Prop} {f g : α → ℂ}

theorem PolyNumber.const (h : PolyNumber z) (a : α → Bits) (P : α → Prop) :
    Calculates a P (fun _ => z) := by
  obtain ⟨v, hv, he⟩ := h
  exact ⟨⟨_, norm_nonneg z, fun _ _ => le_rfl⟩, fun _ => v,
    hv.comp Fast.snd, fun _ _ => he⟩

theorem Calculates.at_point (h : Calculates a P f) (i : α) (hi : P i) :
    PolyNumber (f i) := by
  obtain ⟨v, hv, he⟩ := h.eval
  exact ⟨v i, hv.comp (Fast.const i) (Fast.identity _), he i hi⟩

theorem PolyNumber.of_algebraic_small (h : IsAlgebraic ℤ z) (hz : ‖z‖ ≤ 1) : PolyNumber z :=
  ⟨_, digit_fast h hz, fun k => accurate_iff.mpr ((digit_error _).trans (by norm_num))⟩

theorem PolyNumber.zero : PolyNumber 0 :=
  of_algebraic_small isAlgebraic_zero (by simp)

theorem PolyNumber.one : PolyNumber 1 :=
  of_algebraic_small isAlgebraic_one (by simp)

theorem Calculates.exact_dyad {k : α → ℕ} {v : α → Digit}
    (hk : Fast a unary k) (hv : Fast a digitCode v) {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ i, P i → ‖dyad (k i) (v i)‖ ≤ C) :
    Calculates a P (fun i => dyad (k i) (v i)) :=
  ⟨⟨_, hc, he⟩, fun i t => rescaleDigit t (k i) (v i),
    rescale_fast Fast.snd (hk.comp Fast.fst) (hv.comp Fast.fst),
    fun _ _ _ => (rescale_error _ _ _).mono (by norm_num)⟩

end

/-!
## Uniform error slack and addition
-/

section

variable {P : α → Prop} {f g : α → ℂ}

theorem rescale_to {k l : ℕ} {v : Digit} (h : ‖dyad l v - z‖ ≤ radius k) :
    Accurate k (rescaleDigit k l v) z 3 := by
  have hh := rescale_error k l v
  unfold Accurate at *
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hh h).trans_eq (by ring))

theorem Calculates.of_error {C B : ℝ} {s : ℕ → ℕ} {v : α → ℕ → Digit}
    (hB : 0 ≤ B) (hb : ∀ i, P i → ‖f i‖ ≤ B)
    (hs : Fast unary unary s) (hv : Fast₂ a unary digitCode v)
    (he : ∀ i, P i → ∀ k, ‖dyad (s k) (v i k) - f i‖ ≤ C * radius k) :
    Calculates a P f := by
  obtain ⟨p, hp⟩ := shift_error C
  have hk : Fast (both a unary) unary (fun r => r.2 + p) :=
    Fast₂.add.comp Fast.snd (Fast.const _)
  refine ⟨⟨_, hB, hb⟩, (fun i t => rescaleDigit t (s (t + p)) (v i (t + p))),
    rescale_fast Fast.snd (hs.comp hk) (hv.comp Fast.fst hk), fun i hi k => ?_⟩
  exact rescale_to ((he i hi _).trans (hp k))

theorem Calculates.add (h : Calculates a P f) (g' : Calculates a P g) :
    Calculates a P fun i => f i + g i := by
  obtain ⟨X, hX, hx⟩ := h.bounded
  obtain ⟨Y, hY, hy⟩ := g'.bounded
  obtain ⟨u, hu, h₁⟩ := h.eval
  obtain ⟨v, hv, h₂⟩ := g'.eval
  refine of_error (v := fun i k => u i k + v i k) (C := 6) (add_nonneg hX hY)
    (fun i hi => (norm_add_le _ _).trans (add_le_add (hx i hi) (hy i hi)))
    (Fast.identity _) (digit_add.comp hu hv) ?_
  intro i hi k
  change ‖dyad k (u i k + v i k) - _‖ ≤ _
  rw [dyad, FinitePrecision.digit_add, mul_add, add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add (h₁ i hi k) (h₂ i hi k)).trans_eq (by ring))

end

/-!
## Gaussian multiplication at twice the working scale
-/

section

theorem dyad_mul (k : ℕ) (u v : Digit) :
    dyad (k + k) (Digit.times u v) = dyad k u * dyad k v := by
  rw [dyad, dyad, dyad, radius_add, Complex.ofReal_mul, FinitePrecision.digit_times]
  ring

theorem product_error {X Y r : ℝ} {u v : ℂ} (hr : r ≤ 1)
    (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ Y) (hu : ‖u - x‖ ≤ 3 * r) (hv : ‖v - y‖ ≤ 3 * r) :
    ‖u * v - x * y‖ ≤ (3 * (3 + Y) + X * 3) * r := by
  have hb : ‖v‖ ≤ 3 + Y :=
    (norm_le_norm_sub_add v y).trans (add_le_add (hv.trans (by linarith)) hy)
  rw [show u * v - x * y = (u - x) * v + x * (v - y) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  exact (add_le_add (mul_le_mul hu hb (norm_nonneg _) ((norm_nonneg _).trans hu))
    (mul_le_mul hx hv (norm_nonneg _) ((norm_nonneg _).trans hx))).trans_eq (by ring)

variable {P : α → Prop} {f g : α → ℂ}

theorem Calculates.mul (h : Calculates a P f) (g' : Calculates a P g) :
    Calculates a P fun i => f i * g i := by
  obtain ⟨X, hX, hx⟩ := h.bounded
  obtain ⟨Y, hY, hy⟩ := g'.bounded
  obtain ⟨u, hu, h₁⟩ := h.eval
  obtain ⟨v, hv, h₂⟩ := g'.eval
  refine of_error (s := fun k => k + k) (v := fun i k => Digit.times (u i k) (v i k))
    (C := 3 * (3 + Y) + X * 3) (mul_nonneg hX hY) (fun i hi => ?_)
    (Fast₂.add.comp (Fast.identity _) (Fast.identity _)) (digit_times.comp hu hv) ?_
  · rw [norm_mul]
    exact mul_le_mul (hx i hi) (hy i hi) (norm_nonneg _) hX
  intro i hi k
  rw [dyad_mul]
  exact product_error (radius_le_one _) (hx i hi) (hy i hi) (h₁ i hi k) (h₂ i hi k)

end

/-!
## Closure under ring operations and involution
-/

section

variable {P : α → Prop} {f g : α → ℂ}

theorem Calculates.sub (h : Calculates a P f) (g' : Calculates a P g) :
    Calculates a P fun i => f i - g i := by
  have hn := PolyNumber.of_algebraic_small (z := -1) isAlgebraic_one.neg (by simp)
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add ((hn.const a P).mul g')

theorem Calculates.pow (h : Calculates a P f) (n : ℕ) :
    Calculates a P fun i => f i ^ n := by
  induction n with
  | zero => simpa using PolyNumber.one.const a P
  | succ n ih =>
    simp_rw [pow_succ]
    exact ih.mul h

theorem PolyNumber.add (h : PolyNumber x) (g : PolyNumber y) : PolyNumber (x + y) :=
  ((h.const unary (fun _ => True)).add (g.const _ _)).at_point 0 trivial

theorem PolyNumber.sub (h : PolyNumber x) (g : PolyNumber y) : PolyNumber (x - y) :=
  ((h.const unary (fun _ => True)).sub (g.const _ _)).at_point 0 trivial

theorem PolyNumber.mul (h : PolyNumber x) (g : PolyNumber y) : PolyNumber (x * y) :=
  ((h.const unary (fun _ => True)).mul (g.const _ _)).at_point 0 trivial

theorem PolyNumber.pow (h : PolyNumber x) (n : ℕ) : PolyNumber (x ^ n) :=
  ((h.const unary (fun _ => True)).pow n).at_point 0 trivial

theorem PolyNumber.two : PolyNumber 2 := by
  rw [← one_add_one_eq_two]
  exact one.add one

theorem PolyNumber.natCast (n : ℕ) : PolyNumber n := by
  induction n with
  | zero => simpa using zero
  | succ n ih =>
    rw [Nat.cast_succ]
    exact ih.add one

def adjointDigit (v : Digit) : Digit := (v.1, v.2.swap)

theorem adjointDigit_value (v : Digit) :
    Digit.value (adjointDigit v) = star (Digit.value v) :=
  Complex.ext rfl (signed_swap _)

theorem PolyNumber.starred (h : PolyNumber z) : PolyNumber (star z) := by
  obtain ⟨v, hv, he⟩ := h
  have swap : Fast signed signed (@Prod.swap ℕ ℕ) := Fast.snd.pair Fast.fst
  refine ⟨fun i => adjointDigit (v i),
    (Fast.fst.comp hv).pair (swap.comp (Fast.snd.comp hv)), fun k => ?_⟩
  have hh : star ((2 : ℂ) ^ k * z) = (2 : ℂ) ^ k * star z := by simp
  rw [accurate_iff, adjointDigit_value, ← hh, ← star_sub, norm_star]
  exact accurate_iff.mp (he k)

end

/-!
## All algebraic numbers have polynomial-time dyadic names
-/

theorem PolyNumber.algebraic (h : IsAlgebraic ℤ z) : PolyNumber z := by
  obtain ⟨m, hm⟩ := shift_error ‖z‖
  have hr : ‖(radius m : ℂ) * z‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (radius_pos _).le, mul_comm]
    simpa only [Nat.zero_add, radius_zero] using hm 0
  have ha : IsAlgebraic ℤ (radius m : ℂ) := by
    have hc : IsAlgebraic ℤ (2 : ℂ) := by
      rw [← one_add_one_eq_two]
      exact isAlgebraic_one.add isAlgebraic_one
    simpa only [radius, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
      using (hc.pow m).inv
  have hh := (two.pow m).mul (of_algebraic_small (ha.mul h) hr)
  have he : (2 : ℂ) ^ m * (radius m : ℂ) = 1 := by exact_mod_cast radius_cancel m
  rw [← mul_assoc, he, one_mul] at hh
  exact hh

theorem PolyNumber.sum {I : Type} {f : I → ℂ} (s : Finset I)
    (h : ∀ i, PolyNumber (f i)) : PolyNumber (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem PolyNumber.prod {I : Type} {f : I → ℂ} (s : Finset I)
    (h : ∀ i, PolyNumber (f i)) : PolyNumber (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i).mul ih

/-!
## Dyadic iterations with bounded intermediate storage
-/

abbrev Point := ℕ × Digit

def pointCode := both unary digitCode

def valueAt (q : Point) := dyad q.1 q.2

def iterateDigit (p : ℕ) (v : Digit) (step : Point → ℕ → Digit) : ℕ → Digit
  | 0 => v
  | k + 1 => step (p + k, reduceDigit (iterateDigit p v step k)) (p + k + 1)

theorem value_reduced (t : ℕ) (v : Digit) : dyad t (reduceDigit v) = dyad t v := by
  rw [dyad, dyad, reduce_value]

theorem storage {v : Digit} (h : ‖dyad k v‖ ≤ (2 : ℝ) ^ l) :
    (digitCode (reduceDigit v)).length ≤ 40 * (k + l + 1) + 16 := by
  apply digit_length
  apply reduced_within
  rw [← scale_dyad k, norm_mul, norm_pow, Nat.cast_pow, pow_add]
  simpa only [Complex.norm_ofNat, Nat.cast_ofNat] using
    (mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 2 ^ k by positivity))

theorem iterate_fast {p : ℕ} {v : Digit} {step : Point → ℕ → Digit}
    (hs : Fast₂ pointCode unary digitCode step)
    (h : ∀ k : ℕ, ‖dyad (p + k) (iterateDigit p v step k)‖ ≤ (2 : ℝ) ^ l) :
    Fast unary digitCode fun k => reduceDigit (iterateDigit p v step k) := by
  let s (_ k : ℕ) := reduceDigit (iterateDigit p v step k)
  let f (_ : ℕ) (q : Point) := reduceDigit (step (p + q.1, q.2) (p + q.1 + 1))
  have hk : Fast pointCode unary (fun q => p + q.1) :=
    Fast₂.add.comp (Fast.const p) Fast.fst
  have hf : Fast pointCode digitCode (f 0) :=
    reduce_fast.comp (hs.comp (hk.pair Fast.snd) (Fast.succ.comp hk))
  have hb := ((Bound.const _ 40).mul (((Bound.const _ p).add
    (Fast.identity unary).unary_bound).add (Bound.const _ l)).succ).add (Bound.const _ 16)
  refine Fast.recurse (s := s) (f := f) (Fast.identity unary) (Fast.const _)
    (hf.comp Fast.snd) (fun _ _ _ => rfl) hb ?_
  intro x i hi
  exact (storage (h i)).trans (by dsimp only [id]; omega)

/-!
## Uniform error propagation around an attracting fixed point
-/

section

def nearPoint (z : ℂ) (r : ℝ) (q : Point) := ‖valueAt q - z‖ < r

theorem evaluates_variable (z : ℂ) {r : ℝ} (hr : 0 < r) :
    Calculates pointCode (nearPoint z r) valueAt := by
  apply Calculates.exact_dyad (k := Prod.fst) (v := Prod.snd) Fast.fst Fast.snd
    (add_nonneg hr.le (norm_nonneg z))
  intro q hq
  exact (norm_le_norm_sub_add (valueAt q) z).trans (add_le_add (le_of_lt hq) le_rfl)

variable {F : ℂ → ℂ} {r : ℝ} {p : ℕ} {v : Digit} {step : Point → ℕ → Digit}

theorem iterate_accuracy (hp : 6 * radius p < r)
    (hf : ∀ w : ℂ, ‖w - z‖ < r → ‖F w - z‖ ≤ 1 / 4 * ‖w - z‖)
    (hs : ∀ q, nearPoint z r q → ∀ k : ℕ, Accurate k (step q k) (F (valueAt q)) 3)
    (hv : Accurate p v z 6) (k : ℕ) :
    Accurate (p + k) (iterateDigit p v step k) z 6 := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    let q := (p + k, reduceDigit (iterateDigit p v step k))
    have he : ‖valueAt q - z‖ ≤ 6 * radius (p + k) := by
      dsimp only [valueAt, q]
      rw [value_reduced]
      exact ih
    have hh : nearPoint z r q :=
      lt_of_le_of_lt (he.trans (mul_le_mul_of_nonneg_left
        (radius_anti (Nat.le_add_right p k)) (by norm_num))) hp
    have h₁ := hs q hh (p + k + 1)
    have h₂ := hf (valueAt q) hh
    change ‖dyad (p + k + 1) (step q (p + k + 1)) - z‖ ≤ 6 * radius (p + k + 1)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (F (valueAt q)) _).trans
    apply (add_le_add h₁ h₂).trans
    rw [radius_step]
    linarith

end

/-!
## A finite bit machine for contracting iterations
-/

def Evaluates (F : ℂ → ℂ) :=
  ∀ (P : Point → Prop), Calculates pointCode P valueAt →
    Calculates pointCode P (fun q => F (valueAt q))

theorem PolyNumber.contract {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ w : ℂ, ‖w - z‖ < r → ‖F w - z‖ ≤ 1 / 4 * ‖w - z‖)
    (hc : Evaluates F) : PolyNumber z := by
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt (6 / r) (show (1 : ℝ) < 2 by norm_num)
  have hs : 6 * radius p < r := by
    rw [radius, ← div_eq_mul_inv, div_lt_iff₀ (by positivity), mul_comm]
    exact (div_lt_iff₀ hr).mp hp
  let v := digit ((2 : ℂ) ^ p * z)
  have hv : Accurate p v z 6 := accurate_iff.mpr ((digit_error _).trans (by norm_num))
  obtain ⟨step, hstep, he⟩ := (hc _ (evaluates_variable z hr)).eval
  have ha := iterate_accuracy hs hf he hv
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (6 + ‖z‖) (show (1 : ℝ) < 2 by norm_num)
  have hb (k : ℕ) : ‖dyad (p + k) (iterateDigit p v step k)‖ ≤ (2 : ℝ) ^ l := by
    have he' : ‖dyad (p + k) (iterateDigit p v step k) - z‖ ≤ 6 :=
      le_trans (ha k) (mul_le_of_le_one_right (by norm_num) (radius_le_one _))
    exact (norm_le_norm_sub_add _ z).trans ((add_le_add he' le_rfl).trans hl.le)
  have h := iterate_fast hstep hb
  obtain ⟨t, ht⟩ := shift_error 6
  have hk : Fast unary unary (fun k => k + t) :=
    Fast₂.add.comp (Fast.identity unary) (Fast.const _)
  refine ⟨fun k => rescaleDigit k (p + (k + t)) (reduceDigit (iterateDigit p v step (k + t))),
    rescale_fast (Fast.identity unary) (Fast₂.add.comp (Fast.const _) hk) (h.comp hk),
    fun k => ?_⟩
  apply rescale_to
  rw [value_reduced]
  exact le_trans (ha _) ((mul_le_mul_of_nonneg_left
    (radius_anti (Nat.le_add_left _ p)) (by norm_num)).trans (ht k))

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
