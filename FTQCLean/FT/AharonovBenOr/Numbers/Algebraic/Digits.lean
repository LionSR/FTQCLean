/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Compiler
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Digits of algebraic numbers

A polynomial-time machine that computes the binary digits of an algebraic number from an integer
polynomial and an isolating interval.
-/

namespace FTQCLean.BitTime

open AharonovBenOr AharonovBenOr.FinitePrecision

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

section

open Fast (fst snd)

/-!
## Polynomial sign at a dyadic argument in polynomial Turing time

The numerator is binary and the denominator exponent is unary.
Adding polynomials clears denominators by cross multiplication.
All powers and shift counts here use integer operations.
-/

theorem scale_fast (r : ℕ) :
    Fast (both binary unary) signed (fun t => ((2 ^ t.2) ^ r, 0)) := by
  simp_rw [← pow_mul]
  exact (Fast.power.comp (Fast₂.mul.comp snd (Fast.const r))).pair (Fast.const 0)

theorem signed_constant (z : ℤ) : ∃ s : Signed, Signed.value s = z := by
  cases z with
  | ofNat n => exact ⟨(n, 0), by simp [Signed.value]⟩
  | negSucc n => exact ⟨(0, n + 1), by simp [Signed.value]⟩

theorem clear (p : ℤ[X]) :
    ∃ (r : ℕ) (f : ℕ × ℕ → Signed), Fast (both binary unary) signed f ∧
      ∀ n k : ℕ, Signed.value (f (n, k)) =
        ((2 : ℝ) ^ k) ^ r * aeval ((n : ℝ) / 2 ^ k) p := by
  induction p using Polynomial.induction_on with
  | C z =>
    obtain ⟨s, hs⟩ := signed_constant z
    exact ⟨0, _, Fast.const s, fun _ _ => by rw [hs, pow_zero, one_mul, aeval_C]; rfl⟩
  | add p q hp hq =>
    obtain ⟨r, f, hf, he⟩ := hp
    obtain ⟨s, g, hg, hh⟩ := hq
    refine ⟨r + s, _, signed_add.comp (signed_times.comp (scale_fast s) hf)
      (signed_times.comp (scale_fast r) hg), fun n k => ?_⟩
    rw [FinitePrecision.signed_add, FinitePrecision.signed_times, FinitePrecision.signed_times,
      he, hh, map_add, pow_add]
    simp only [Signed.value, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, sub_zero]
    ring
  | monomial m z ih =>
    obtain ⟨r, f, hf, he⟩ := ih
    refine ⟨r + 1, _, signed_times.comp hf (fst.pair (Fast.const 0)), fun n k => ?_⟩
    rw [FinitePrecision.signed_times, he, pow_succ, pow_succ X, ← mul_assoc,
      map_mul _ (C z * X ^ m), aeval_X]
    simp only [Signed.value, Nat.cast_zero, sub_zero]
    field_simp

theorem fast_sign (p : ℤ[X]) :
    Fast (both binary unary) flag
      (fun t => decide (aeval ((t.1 : ℝ) / 2 ^ t.2) p ≤ 0)) := by
  obtain ⟨r, f, hf, he⟩ := clear p
  apply (Fast₂.binary_le.comp (fst.comp hf) (snd.comp hf)).of_eq
  rintro ⟨n, k⟩
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [← mul_le_mul_iff_right₀ (show 0 < ((2 : ℝ) ^ k) ^ r by positivity), mul_zero, ← he,
    Signed.value, sub_nonpos, Nat.cast_le]

/-!
## Generating all dyadic scales and charging intermediate lists
-/

theorem Fast.values {v : ℕ → α} (hv : Fast unary a v) :
    Fast unary (lists a) fun k => List.ofFn (fun i : Fin k => v i) := by
  let s (_ : ℕ) (k : ℕ) := List.ofFn (fun i : Fin k => v i)
  let f (_ : ℕ) (p : ℕ × List α) := p.2 ++ [v p.1]
  have hf : Fast₂ unary (both unary (lists a)) (lists a) f :=
    Fast₂.append.comp (snd.comp snd)
      (Fast₂.cons.comp (hv.comp (fst.comp snd)) (Fast.const []))
  have h := Fast.identity unary
  obtain ⟨P, hp⟩ := hv.size
  have hr := h.unary_bound.record
    (show Bound (length unary) (fun n => P.eval (length unary n)) from ⟨P, fun _ => le_rfl⟩)
  refine Fast.recurse (s := s) h (Fast.const []) hf ?_ hr ?_
  · intro x i _
    simp only [f, s]
    rw [List.ofFn_succ', List.concat_eq_append]
    rfl
  intro n i hi
  apply (lists_bound (n := P.eval (length unary n)) ?_).trans
  · simp only [s, List.length_ofFn]
    exact record_mono hi le_rfl
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  apply (hp j).trans
  apply monotone_eval
  simpa [length] using (j.isLt.le.trans hi)

theorem Fast.power_unary {k : α → ℕ} (h : Fast a unary k) (j : ℕ) :
    Fast a unary fun t => k t ^ j := by
  induction j with
  | zero => simpa using (Fast.const (a := a) (b := unary) 1)
  | succ j ih =>
    simp_rw [pow_succ]
    exact Fast₂.mul.comp ih h

theorem cutoff_fast (q : Data (Fin m) d) : Fast unary unary q.cutoff := by
  have h := Fast.identity unary
  have hp := Fast₂.mul.comp (Fast.const q.baseline) (Fast.succ.power_unary (3 * q.fan))
  exact Fast₂.add.comp (Fast₂.add.comp h (Fast.const (3 * q.b)))
    (Fast₂.mul.comp (Fast.const 2) (Fast₂.mul.comp Fast.succ hp))

theorem packet_fast {x : Input (Fin m) d} {y : ℕ → Grid d}
    (hx : Fast unary (array m (grid d)) x) (hy : Fast unary (grid d) y)
    (q : Data (Fin m) d) :
    Fast unary (tape m d) fun k => packet x y k (q.cutoff k) := by
  have h := Fast.succ.comp (cutoff_fast q)
  exact (Fast.identity _).pair ((hx.values.comp h).pair (hy.values.comp h))

end

/-!
## A simple integer polynomial for an algebraic real

We descend through derivatives, so repeated roots in the initial
presentation never cause the sign test to miss the desired root.
-/

section

open Filter Topology

variable {x : ℝ}

theorem simple_factor (hx : IsAlgebraic ℤ x) :
    ∃ (p : ℤ[X]) (q : ℝ[X]), p.map (algebraMap ℤ ℝ) = (X - C x) * q ∧ q.eval x ≠ 0 := by
  obtain ⟨p, hp, he⟩ := hx
  induction p using WellFounded.induction (measure Polynomial.natDegree).wf with
  | h p ih =>
    by_cases hd : aeval x (derivative p) = 0
    · have hn : p.natDegree ≠ 0 := by
        intro h
        have hC := eq_C_of_natDegree_eq_zero h
        rw [hC, aeval_C] at he
        have hz : p.coeff 0 = 0 := by
          change (↑(p.coeff 0) : ℝ) = 0 at he
          exact_mod_cast he
        exact hp (hC.trans (by rw [hz, map_zero]))
      exact ih _ (natDegree_derivative_lt hn) (derivative_ne_zero.mpr hn) hd
    · rw [aeval_def, eval₂_eq_eval_map] at he hd
      obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr he)
      refine ⟨p, q, hq, ?_⟩
      rw [← derivative_map, hq, derivative_mul, derivative_X_sub_C] at hd
      simpa using hd

theorem simple_positive (hx : IsAlgebraic ℤ x) :
    ∃ (p : ℤ[X]) (q : ℝ[X]), p.map (algebraMap ℤ ℝ) = (X - C x) * q ∧ 0 < q.eval x := by
  obtain ⟨p, q, he, hn⟩ := simple_factor hx
  rcases lt_or_gt_of_ne hn with hn | hn
  · exact ⟨-p, -q, by rw [Polynomial.map_neg, he, mul_neg], by simpa using hn⟩
  exact ⟨p, q, he, hn⟩

theorem isolating (hx : IsAlgebraic ℤ x) :
    ∃ (p : ℤ[X]) (δ : ℝ), 0 < δ ∧ ∀ y : ℝ, |y - x| < δ → (aeval y p ≤ 0 ↔ y ≤ x) := by
  obtain ⟨p, q, he, hn⟩ := simple_positive hx
  obtain ⟨δ, hd, h⟩ := Metric.eventually_nhds_iff.mp
    (q.continuous.continuousAt.eventually (Ioi_mem_nhds hn))
  refine ⟨p, δ, hd, fun y hy => ?_⟩
  have hq : 0 < q.eval y := h (by rwa [Real.dist_eq])
  rw [aeval_def, eval₂_eq_eval_map, he, eval_mul, eval_sub, eval_X, eval_C,
    ← sub_nonpos (a := y) (b := x),
    ← mul_le_mul_iff_left₀ (b := y - x) hq, zero_mul]

end

/-!
## Recovering the next binary digit by an exact comparison

Equality at the midpoint rounds toward the upper interval. This
case also covers terminating dyadic expansions.
-/

section

variable {x : ℝ}

def trunc (x : ℝ) (k : ℕ) : ℕ := ⌊(2 : ℝ) ^ k * x⌋₊

def middle (j k : ℕ) : ℝ := ((2 * j + 1 : ℕ) : ℝ) / 2 ^ (k + 1)

theorem middle_error (hx : 0 ≤ x) (k : ℕ) :
    |middle (trunc x k) k - x| < (1 / 2 : ℝ) ^ k := by
  have h := Nat.floor_le (show 0 ≤ (2 : ℝ) ^ k * x by positivity)
  have hh := Nat.lt_floor_add_one ((2 : ℝ) ^ k * x)
  simp only [middle, trunc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    pow_succ, one_div, inv_pow, abs_lt]
  constructor <;> field_simp <;> linarith

theorem trunc_succ (hx : 0 ≤ x) (k : ℕ) :
    Nat.bit (decide (middle (trunc x k) k ≤ x)) (trunc x k) = trunc x (k + 1) := by
  have h := Nat.floor_le (show 0 ≤ (2 : ℝ) ^ k * x by positivity)
  have hh := Nat.lt_floor_add_one ((2 : ℝ) ^ k * x)
  let j := trunc x k
  have hl : (j : ℝ) ≤ 2 ^ k * x := h
  have hu : 2 ^ k * x < (j : ℝ) + 1 := hh
  change Nat.bit (decide (middle j k ≤ x)) j = _
  by_cases he : middle j k ≤ x
  · rw [decide_eq_true he, Nat.bit_true]
    rw [middle, div_le_iff₀ (by positivity)] at he
    push_cast at he
    symm
    unfold trunc
    apply (Nat.floor_eq_iff (by positivity)).mpr
    push_cast
    rw [pow_succ] at he ⊢
    constructor <;> linarith
  rw [decide_eq_false he, Nat.bit_false]
  rw [not_le, middle, lt_div_iff₀ (by positivity)] at he
  push_cast at he
  symm
  unfold trunc
  apply (Nat.floor_eq_iff (by positivity)).mpr
  push_cast
  rw [pow_succ] at he ⊢
  constructor <;> linarith

theorem trunc_size (hx : x ≤ 1) (k : ℕ) : (trunc x k).size ≤ k + 1 := by
  rw [Nat.size_le]
  have h : trunc x k ≤ 2 ^ k := by
    apply Nat.floor_le_of_le
    push_cast
    exact mul_le_of_le_one_right (by positivity) hx
  exact h.trans_lt (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _))

end

/-!
## A fixed polynomial-time machine for the digits of an algebraic real

The finitely many digits before the isolating scale are constants.
Every subsequent transition compares the signed integer registers
from the polynomial evaluation. The state is the current prefix.
-/

section

open Fast (fst snd)

theorem Fast.initial {n : α → ℕ} {f : α → β} (hn : Fast a unary n)
    (hf : Fast a b f) (v : ℕ → β) (k : ℕ) :
    Fast a b fun x => if n x < k then v (n x) else f x := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    apply ((Fast₂.eq.comp hn (Fast.const k)).cond (Fast.const (v k)) ih).of_eq
    intro x
    by_cases h : n x = k
    · simp [h]
    have hh : n x < k + 1 ↔ n x < k := by omega
    simp [hh, h]

def crossing (p : ℤ[X]) (t : ℕ × ℕ) :=
  decide (aeval (middle t.2 t.1) p ≤ 0)

theorem crossing_fast (p : ℤ[X]) : Fast (both unary binary) flag (crossing p) := by
  have h : Fast (both unary binary) (both binary unary)
      (fun t => (2 * t.2 + 1, t.1 + 1)) :=
    (Fast.binary_succ.comp (Fast.double.comp snd)).pair (Fast.succ.comp fst)
  apply ((fast_sign p).comp h).of_eq
  intro t
  rfl

variable {x : ℝ}

theorem next_digit (hx : IsAlgebraic ℤ x) (hl : 0 ≤ x) :
    ∃ f : ℕ × ℕ → ℕ, Fast (both unary binary) binary f ∧
      ∀ k, f (k, trunc x k) = trunc x (k + 1) := by
  obtain ⟨p, δ, hd, hp⟩ := isolating hx
  obtain ⟨l, hh⟩ := exists_pow_lt_of_lt_one hd (show (1 / 2 : ℝ) < 1 by norm_num)
  have h := Fast₂.bit.comp (crossing_fast p) snd
  refine ⟨_, Fast.initial fst h (fun k => trunc x (k + 1)) l, fun k => ?_⟩
  by_cases hk : k < l
  · exact ite_eq_left hk
  rw [ite_eq_right hk]
  have he := (middle_error hl k).trans
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_not_gt hk)).trans_lt hh)
  simp only [crossing, hp _ he]
  exact trunc_succ hl k

theorem trunc_fast (hx : IsAlgebraic ℤ x) (hl : 0 ≤ x) (hu : x ≤ 1) :
    Fast unary binary (trunc x) := by
  obtain ⟨f, hf, he⟩ := next_digit hx hl
  have h := Fast.identity unary
  have hr := ((Bound.const _ 4).mul h.unary_bound.succ).succ
  exact Fast.recurse (s := fun _ i => trunc x i) (f := fun _ t => f t) h
    (Fast.const _) (hf.comp snd) (fun _ i _ => he i) hr (fun k i hi => by
      rw [binary_length]
      exact Nat.succ_le_succ
        (Nat.mul_le_mul_left _ ((trunc_size hu _).trans (Nat.succ_le_succ hi))))

end

/-!
## Algebraic real and imaginary parts and their signed registers
-/

section

open scoped ComplexConjugate

theorem cast_algebraic {x : ℝ} : IsAlgebraic ℤ (x : ℂ) ↔ IsAlgebraic ℤ x :=
  isAlgebraic_algebraMap_iff (S := ℝ) (A := ℂ) Complex.ofReal_injective

theorem conj_algebraic {z : ℂ} (hz : IsAlgebraic ℤ z) : IsAlgebraic ℤ (conj z) :=
  hz.algHom (Complex.conjAe.toAlgHom.restrictScalars ℤ)

theorem i_algebraic : IsAlgebraic ℤ Complex.I := by
  apply IsAlgebraic.of_pow (show 0 < 2 by decide)
  rw [Complex.I_sq]
  exact isAlgebraic_one.neg

theorem half_algebraic : IsAlgebraic ℤ ((2 : ℂ)⁻¹) :=
  (show IsAlgebraic ℤ (2 : ℂ) by
    rw [← one_add_one_eq_two]
    exact isAlgebraic_one.add isAlgebraic_one).inv

theorem re_algebraic {z : ℂ} (hz : IsAlgebraic ℤ z) : IsAlgebraic ℤ z.re := by
  have h := (hz.add (conj_algebraic hz)).mul half_algebraic
  rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm (2 : ℂ), mul_assoc,
    mul_inv_cancel₀ (by norm_num), mul_one] at h
  exact cast_algebraic.mp h

theorem im_algebraic {z : ℂ} (hz : IsAlgebraic ℤ z) : IsAlgebraic ℤ z.im := by
  have h := re_algebraic (hz.mul i_algebraic.neg)
  simpa using h

theorem trunc_signed {x : ℝ} (hx : IsAlgebraic ℤ x) (hu : x ≤ 1) :
    Fast unary binary (trunc x) := by
  rcases le_total 0 x with hl | hl
  · exact trunc_fast hx hl hu
  apply (Fast.const (b := binary) 0).of_eq
  intro k
  exact (Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hl)).symm

theorem round_fast {x : ℝ} (hx : IsAlgebraic ℤ x) (hu : |x| ≤ 1) :
    Fast unary signed fun k => FinitePrecision.round ((2 : ℝ) ^ k * x) := by
  apply ((trunc_signed hx (le_trans (le_abs_self _) hu)).pair
    (trunc_signed hx.neg ((neg_le_abs x).trans hu))).of_eq
  intro k
  simp only [FinitePrecision.round, trunc, mul_neg]

end

/-!
## Polynomial-time generation of the canonical finite descriptions
-/

section

def Algebraic {E F : Type} (U : Matrix E F ℂ) := ∀ i j, IsAlgebraic ℤ (U i j)

theorem digit_fast {z : ℂ} (h : IsAlgebraic ℤ z) (hz : ‖z‖ ≤ 1) :
    Fast unary digitCode fun k => digit ((2 : ℂ) ^ k * z) := by
  have hr := round_fast (re_algebraic h) ((Complex.abs_re_le_norm _).trans hz)
  have hi := round_fast (im_algebraic h) ((Complex.abs_im_le_norm _).trans hz)
  apply (hr.pair hi).of_eq
  intro k
  rw [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_pow]
  simp only [digit, Complex.re_ofReal_mul, Complex.im_ofReal_mul]

variable {U : Matrix.specialUnitaryGroup (Fin d) ℂ}
    {g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ}
    {q : Data (Fin m) d}

theorem name_fast (h : Algebraic U.val) : Fast unary (grid d) (name U.val) :=
  Fast.make_grid fun i j => digit_fast (h i j) (entry_bound U i j)

theorem describe_fast (q : Data (Fin m) d)
    (hg : ∀ i, Algebraic (g i).val) (h : Algebraic U.val) :
    Fast unary (tape m d) (describe q g U) :=
  packet_fast (x := input g) (Fast.array fun i => name_fast (hg i)) (name_fast h) q

theorem addresses_fast (hq : Ready q g)
    (hg : ∀ i, Algebraic (g i).val) (h : Algebraic U.val) (on : Fin m → Bool) :
    Fast unary (word m) fun k => emit q on (describe q g U k) :=
  (emit_fast hq.offset.pos on).comp (describe_fast q hg h)

end

end

end FTQCLean.BitTime
