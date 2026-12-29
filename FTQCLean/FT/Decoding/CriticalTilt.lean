/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# An extra penalty for a balanced pair of blocks

Local stochasticity bounds only upper moments of the error indicators.
The usual exponential moment at the half-occupation tilt does not
penalize a sequence that stays close to half occupation at many scales.
Here we insert a nonnegative Fourier weight in the expansion over
subsets. This distinguishes approximately equal error counts in two
consecutive blocks, while retaining the moment inequalities on all
unused sites. No independence of the physical faults is required.
-/

open Finset Complex
open scoped ComplexConjugate

namespace SyndromePacking.Critical

variable {L h k l : ℕ} {z : ℂ} {s r : ℝ}

/-- Real part of the characteristic function at an integer multiple
of a frequency, for any point in the closed unit disk. -/
theorem re_power (hz : ‖z‖ ≤ 1) (n : ℕ) :
    1 - (z ^ n).re ≤ (n : ℝ) ^ 2 * (1 - z.re) := by
  have hn : ‖z ^ n - 1‖ ≤ n * ‖z - 1‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', show z * z ^ n - 1 = z * (z ^ n - 1) + (z - 1) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add_left ((mul_le_of_le_one_left (norm_nonneg _) hz).trans ih) _
  have hm := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, normSq_sub, normSq_sub, map_pow] at hm
  simp only [map_one, mul_one] at hm
  have hsq : normSq z ≤ 1 := by
    rw [normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) hz
  have hb := one_add_mul_le_pow (show -2 ≤ normSq z - 1 by
    linarith [normSq_nonneg z]) n
  rw [add_sub_cancel] at hb
  have ht : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide) n
  linarith [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hsq)]

/-- A unit complex number with a prescribed real part. -/
theorem frequency (hL : 0 < L) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z.re = 1 - 1 / L := by
  let a := 1 - 1 / (L : ℝ)
  have ha : 0 ≤ a := sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num)
    (show (1 : ℝ) ≤ L by exact_mod_cast hL) |>.trans (by norm_num))
  have ha' : a ≤ 1 := sub_le_self _ (by positivity)
  have hw : 0 ≤ 1 - a ^ 2 := sub_nonneg.mpr (pow_le_one₀ ha ha')
  let w : ℂ := ⟨a, Real.sqrt (1 - a ^ 2)⟩
  refine ⟨w, ?_, rfl⟩
  have he : ‖w‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, normSq_apply]
    change a * a + Real.sqrt (1 - a ^ 2) * _ = 1
    rw [← sq, ← sq, Real.sq_sqrt hw]
    ring
  nlinarith [norm_nonneg w]

/-- The characteristic function of independent retention at rate `s`. -/
noncomputable def mark (s : ℝ) (z : ℂ) := 1 - (s : ℂ) + s * z

theorem mark_norm (hz : ‖z‖ = 1) (he : z.re = 1 - 1 / L) (s : ℝ) :
    normSq (mark s z) = 1 - 2 * s * (1 - s) / L := by
  have hh : z.re * z.re + z.im * z.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hz, one_pow]
  rw [mark, normSq_apply]
  simp only [add_re, sub_re, one_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero, add_im,
    sub_im, one_im, mul_im, add_zero, zero_add]
  rw [he] at hh ⊢
  linear_combination s ^ 2 * hh

theorem frequency_pair (z : ℂ) (h : k ≤ l) :
    (z ^ k * conj z ^ l).re = normSq z ^ k * (z ^ (l - k)).re := by
  rw [show conj z ^ l = conj z ^ k * conj z ^ (l - k) by rw [← pow_add, Nat.add_sub_of_le h],
    ← mul_assoc, ← mul_pow, Complex.mul_conj, ← map_pow (starRingEnd ℂ), ← Complex.ofReal_pow]
  simp only [mul_re, ofReal_re, ofReal_im, conj_re, zero_mul, sub_zero]

theorem frequency_swap (z : ℂ) (k l : ℕ) :
    (z ^ k * conj z ^ l).re = (z ^ l * conj z ^ k).re := by
  rw [← conj_re (z ^ k * _), map_mul, map_pow, map_pow, starRingEnd_self_apply, mul_comm]

/-- Near-equal counts give a large Fourier coefficient. -/
theorem marked_lower (hz : ‖z‖ = 1) (he : z.re = 1 - 1 / L) (hL : 0 < L)
    (hw : 64 * h ^ 2 ≤ L) (hs : 12 / 13 ≤ s) (hs' : s ≤ 1)
    (hk : k ≤ L) (hk' : k ≤ l + 2 * h) (hl' : l ≤ k + 2 * h) :
    4 / 5 ≤ (mark s z ^ k * conj (mark s z) ^ l).re := by
  have hn : (0 : ℝ) < L := by exact_mod_cast hL
  have hs₀ : 0 ≤ s := by linarith
  have hv : 2 * s * (1 - s) ≤ 1 / 7 := by nlinarith
  have hnorm : ‖mark s z‖ ≤ 1 := by
    have hh := mark_norm hz he s
    rw [normSq_eq_norm_sq] at hh
    nlinarith [div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hs')) hn.le
      (a := 2 * s * (1 - s))]
  have hmain : 6 / 7 ≤ normSq (mark s z) ^ min k l := by
    refine le_trans ?_ (pow_le_pow_of_le_one (normSq_nonneg _)
      (by rw [normSq_eq_norm_sq]; exact pow_le_one₀ (norm_nonneg _) hnorm)
      ((min_le_left _ _).trans hk))
    have hb := one_add_mul_le_pow (show -2 ≤ normSq (mark s z) - 1 by
      linarith [normSq_nonneg (mark s z)]) L
    rw [add_sub_cancel, mark_norm hz he] at hb
    rw [mark_norm hz he]
    have hi : (L : ℝ) * (2 * s * (1 - s) / L) = 2 * s * (1 - s) :=
      mul_div_cancel₀ _ hn.ne'
    linarith
  have hres (j : ℕ) (hj : j ≤ 2 * h) : 15 / 16 ≤ (mark s z ^ j).re := by
    have hcut : 16 * (j : ℝ) ^ 2 ≤ L := by
      have := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hj 2)
      have hc : 16 * j ^ 2 ≤ L := this.trans (by convert hw using 1; ring)
      exact_mod_cast hc
    have hm : (mark s z).re = 1 - s / L := by simp [mark, he]; ring
    have hx := re_power hnorm j
    rw [hm, sub_sub_cancel, ← mul_div_assoc] at hx
    have hy : (j : ℝ) ^ 2 * s / L ≤ 1 / 16 :=
      (div_le_iff₀ hn).mpr (by nlinarith [mul_le_of_le_one_right (sq_nonneg (j : ℝ)) hs'])
    linarith
  have hz' : 4 / 5 ≤ normSq (mark s z) ^ min k l * (15 / 16) := by linarith
  rcases le_total k l with hkl | hlk
  · rw [frequency_pair _ hkl]
    rw [min_eq_left hkl] at hz'
    exact hz'.trans (mul_le_mul_of_nonneg_left (hres _ (by omega))
      (pow_nonneg (normSq_nonneg _) _))
  · rw [frequency_swap, frequency_pair _ hlk]
    rw [min_eq_right hlk] at hz'
    exact hz'.trans (mul_le_mul_of_nonneg_left (hres _ (by omega))
      (pow_nonneg (normSq_nonneg _) _))

/-- The coefficient is strictly smaller at the reference rate,
where the two blocks are occupied in full. -/
theorem marked_upper (hz : ‖z‖ = 1) (he : z.re = 1 - 1 / L) (hL : 0 < L)
    (hr : 6 / 13 ≤ r) (hr' : r ≤ 1 / 2) :
    (mark r z ^ L * conj (mark r z) ^ L).re ≤ 11 / 16 := by
  have hn : (0 : ℝ) < L := by exact_mod_cast hL
  rw [frequency_pair _ le_rfl, Nat.sub_self, pow_zero, one_re, mul_one, mark_norm hz he]
  let c := 2 * r * (1 - r)
  have hc : 5 / 11 ≤ c := by unfold c; nlinarith
  have hc' : c ≤ 1 := by unfold c; nlinarith [sq_nonneg (r - 1 / 2)]
  have hx : 0 ≤ c / L := div_nonneg (by linarith) hn.le
  have hy : 0 ≤ 1 - c / L := sub_nonneg.mpr
    (div_le_one_of_le₀ (hc'.trans (by exact_mod_cast hL)) hn.le)
  have ht := one_add_mul_le_pow (show -2 ≤ c / L by linarith) L
  rw [mul_div_cancel₀ _ hn.ne'] at ht
  have h₁ : (1 - c / L) ^ L * (1 + c) ≤ 1 := calc
    _ ≤ (1 - c / L) ^ L * (1 + c / L) ^ L :=
      mul_le_mul_of_nonneg_left ht (pow_nonneg hy _)
    _ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg hy (by positivity)) (by nlinarith [sq_nonneg (c / L)])
  change (1 - c / L) ^ L ≤ 11 / 16
  nlinarith [mul_le_mul_of_nonneg_left hc (pow_nonneg hy L)]

section Expand

variable {V : Type*} {f : V → ℂ} {y : ℝ} {A B S E : Finset V}

/-- Extra factor in the powerset expansion. -/
noncomputable def bonus (f : V → ℂ) (T : Finset V) : ℝ := 1 + (∏ i ∈ T, f i).re

theorem bonus_nonneg (hf : ∀ i, ‖f i‖ = 1) (T : Finset V) : 0 ≤ bonus f T := by
  have ht := Complex.abs_re_le_norm (∏ i ∈ T, f i)
  rw [norm_prod] at ht
  simp only [hf, prod_const_one] at ht
  unfold bonus
  linarith [(abs_le.mp ht).1]

theorem expand (S : Finset V) (f : V → ℂ) (h : (1 + y) * s = y) :
    ∑ T ∈ S.powerset, y ^ #T * bonus f T =
      (1 + y) ^ #S * (1 + (∏ i ∈ S, mark s (f i)).re) := by
  have hp : (1 + y) ^ #S = ∑ T ∈ S.powerset, y ^ #T := by
    simpa only [prod_const] using prod_one_add (f := fun _ => y) S
  have hc : ((1 + y : ℝ) : ℂ) ^ #S * ∏ i ∈ S, mark s (f i) =
      ∑ T ∈ S.powerset, (y : ℂ) ^ #T * ∏ i ∈ T, f i := by
    have hmk (i : V) : ((1 + y : ℝ) : ℂ) * mark s (f i) = 1 + (y : ℂ) * f i := by
      have hh := congrArg Complex.ofReal h
      push_cast at hh ⊢
      rw [mark]
      linear_combination (f i - 1) * hh
    rw [← prod_const, ← prod_mul_distrib]
    simp_rw [hmk]
    rw [prod_one_add]
    simp only [prod_mul_distrib, prod_const]
  have he := congrArg Complex.re hc
  simp only [← Complex.ofReal_pow, mul_re, re_sum, ofReal_re, ofReal_im, zero_mul, sub_zero] at he
  simp only [bonus, mul_add, mul_one, sum_add_distrib]
  rw [← hp, he]

variable [DecidableEq V]

/-- Opposite signs on the first block and its complement. -/
noncomputable def phases (A : Finset V) (z : ℂ) (i : V) : ℂ :=
  if i ∈ A then z else conj z

theorem phases_unit (A : Finset V) (hz : ‖z‖ = 1) (i : V) : ‖phases A z i‖ = 1 := by
  unfold phases
  split <;> simp [hz]

theorem phases_prod (hd : Disjoint A B) (z : ℂ) (s : ℝ) :
    ∏ i ∈ A ∪ B, mark s (phases A z i) =
      mark s z ^ #A * conj (mark s z) ^ #B := by
  rw [prod_union hd, ← prod_const, ← prod_const]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [phases, ite_eq_left hi]
  · exact prod_congr rfl fun i hi => by
      rw [phases, ite_eq_right (disjoint_right.mp hd hi)]
      simp [mark]

theorem phases_inter (hd : Disjoint A B) (z : ℂ) (s : ℝ) (E : Finset V) :
    ∏ i ∈ (A ∪ B) ∩ E, mark s (phases A z i) =
      mark s z ^ #(A ∩ E) * conj (mark s z) ^ #(B ∩ E) := by
  have hd' : Disjoint (A ∩ E) (B ∩ E) := hd.mono inter_subset_left inter_subset_left
  rw [union_inter_distrib_right, ← phases_prod hd' z s]
  refine prod_congr rfl fun i hi => ?_
  have h : i ∈ E := (union_subset inter_subset_right inter_subset_right) hi
  simp [phases, h]

end Expand

section Weight

variable {V : Type*} [Fintype V] [DecidableEq V] {w : Finset V → ℝ}
  {U S A B : Finset V} {p C : ℝ}

/-- Local stochastic upper moments on sites not yet used, with a
free scale factor for the unnormalized measure. -/
structure Bound (p : ℝ) (U : Finset V) (C : ℝ) (w : Finset V → ℝ) : Prop where
  nonneg : ∀ E, 0 ≤ w E
  moment : ∀ T, Disjoint U T → ∑ E with T ⊆ E, w E ≤ C * p ^ #T

theorem Bound.total (hw : Bound p U C w) : ∑ E, w E ≤ C := by
  simpa using hw.moment ∅ (disjoint_empty_right _)

theorem Bound.cap (hw : Bound p U C w) : 0 ≤ C :=
  (sum_nonneg fun E _ => hw.nonneg E).trans hw.total

theorem expand_weight (T S : Finset V) (w c : Finset V → ℝ) :
    ∑ E with T ⊆ E, w E * (∑ R ∈ (S ∩ E).powerset, c R) =
      ∑ R ∈ S.powerset, (∑ E with T ∪ R ⊆ E, w E) * c R := by
  have he (E : Finset V) : (S ∩ E).powerset = S.powerset.filter fun R => R ⊆ E := by
    ext R
    simp [subset_inter_iff]
  simp_rw [he, sum_filter, mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun E _ => ?_
  by_cases h : T ⊆ E <;> simp [union_subset_iff, h]

/-- Attach a fresh block, using a majorant in the cone generated by
the events that specified subsets are faulty. -/
theorem Bound.attach (hw : Bound p U C w) (hp : 0 ≤ p) (hd : Disjoint U S)
    {J c : Finset V → ℝ} {d cost : ℝ} (hJ : ∀ E, 0 ≤ J E) (hc : ∀ R, 0 ≤ c R)
    (hd' : 0 < d) (hmaj : ∀ E, J E * d ≤ ∑ R ∈ (S ∩ E).powerset, c R)
    (hcost : ∑ R ∈ S.powerset, p ^ #R * c R ≤ cost * d) :
    Bound p (U ∪ S) (C * cost) (fun E => w E * J E) := by
  refine ⟨fun E => mul_nonneg (hw.nonneg E) (hJ E), fun T hT => ?_⟩
  obtain ⟨hu, hs⟩ := disjoint_union_left.mp hT
  rw [← mul_le_mul_iff_left₀ hd', sum_mul]
  simp_rw [mul_assoc (w _)]
  refine (sum_le_sum fun E _ => mul_le_mul_of_nonneg_left (hmaj E) (hw.nonneg E)).trans ?_
  rw [expand_weight]
  calc
    _ ≤ ∑ R ∈ S.powerset, (C * p ^ #T) * (p ^ #R * c R) := by
      refine sum_le_sum fun R hR => ?_
      have hsub := mem_powerset.mp hR
      have hm := hw.moment (T ∪ R) (disjoint_union_right.mpr ⟨hu, hd.mono_right hsub⟩)
      rw [card_union_of_disjoint (hs.symm.mono_right hsub), pow_add, ← mul_assoc] at hm
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hm (hc R)
    _ ≤ C * p ^ #T * (cost * d) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hcost (mul_nonneg hw.cap (pow_nonneg hp _))
    _ = _ := by ring

end Weight

section Tilt

variable {b : ℕ} {p : ℝ}

/-- Parameters for the half-occupation tilt. The two mark rates are
`s` on the actual errors and `s / 2` on the reference set. -/
structure Tilt (b : ℕ) (p : ℝ) where
  u : ℝ
  y : ℝ
  s : ℝ
  rate : 0 ≤ p
  branch : 0 < b
  height : 2 ≤ u
  power : 1 + y = u ^ 2
  cost : b * (1 + p * y) ≤ u
  lower : 12 / 13 ≤ s
  upper : s ≤ 1
  actual : (1 + y) * s = y
  reference : (1 + p * y) * (s / 2) = p * y

theorem tilt (hb : 2 ≤ b) (hp : 0 < p) (hp' : p ≤ 1 / 2)
    (hcrit : b * (2 * Real.sqrt (p * (1 - p))) ≤ 1) :
    Nonempty (Tilt b p) := by
  let u := (1 - p) / Real.sqrt (p * (1 - p))
  let y := (1 - 2 * p) / p
  let s := (1 - 2 * p) / (1 - p)
  have h1 : 0 < 1 - p := by linarith
  have hz : 0 < p * (1 - p) := mul_pos hp h1
  have hx := Real.sqrt_pos.mpr hz
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hs : Real.sqrt (p * (1 - p)) ≤ 1 / 4 := by nlinarith
  have hp14 : p ≤ 1 / 14 := by
    by_contra! hh
    nlinarith [Real.sq_sqrt hz.le, mul_nonneg (sub_nonneg.mpr hh.le)
      (sub_nonneg.mpr hp')]
  have hid : 1 + p * y = 2 * (1 - p) := by
    unfold y
    rw [mul_div_cancel₀ _ hp.ne']
    ring
  refine ⟨u, y, s, hp.le, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (le_div_iff₀ hx).mpr (by linarith)
  · unfold u y
    rw [div_pow, Real.sq_sqrt hz.le]
    field_simp
    ring
  · rw [hid]
    exact (le_div_iff₀ hx).mpr (by nlinarith [mul_le_mul_of_nonneg_right hcrit h1.le])
  · exact (le_div_iff₀ h1).mpr (by linarith)
  · exact (div_le_iff₀ h1).mpr (by linarith)
  · unfold y s
    field_simp
    ring
  · rw [hid]
    unfold s y
    field_simp

namespace Tilt

variable (T : Tilt b p) {V : Type*} [DecidableEq V] {U S A B : Finset V}

theorem nonneg : 0 ≤ T.y := by nlinarith [T.power, T.height]

theorem u_pos : 0 < T.u := by linarith [T.height]

theorem branch_le : (b : ℝ) ≤ T.u :=
  (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right
    (mul_nonneg T.rate T.nonneg))).trans T.cost

theorem cost_pow (n : ℕ) :
    (1 + p * T.y) ^ n ≤ ((b : ℝ)⁻¹) ^ n * T.u ^ n := by
  have hp := T.rate
  have hy := T.nonneg
  have hb := T.branch
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    ((le_inv_mul_iff₀ (by positivity)).mpr T.cost) n

/-- Normalized likelihood ratio, at least one for a half-occupied
set and at least `u^h` for an excess of `h`. -/
noncomputable def score (U E : Finset V) : ℝ := (1 + T.y) ^ #(U ∩ E) / T.u ^ #U

theorem score_nonneg (U E : Finset V) : 0 ≤ T.score U E := by
  have hu := T.u_pos
  have hy := T.nonneg
  unfold score
  positivity

theorem score_union (hd : Disjoint U S) (E : Finset V) :
    T.score (U ∪ S) E = T.score U E * T.score S E := by
  have hd' : Disjoint (U ∩ E) (S ∩ E) := hd.mono inter_subset_left inter_subset_left
  rw [score, score, score, union_inter_distrib_right, card_union_of_disjoint hd',
    card_union_of_disjoint hd, pow_add, pow_add, div_mul_div_comm]

theorem score_ge (U E : Finset V) (he : #U + h ≤ 2 * #(U ∩ E)) :
    T.u ^ h ≤ T.score U E := by
  have hu := T.u_pos
  rw [score, T.power, le_div_iff₀ (by positivity), mul_comm, ← pow_add, ← pow_mul]
  exact pow_le_pow_right₀ (by linarith [T.height]) he

variable [Fintype V] {w : Finset V → ℝ} {C : ℝ}

theorem single (hw : Bound p U C w) (hd : Disjoint U S) :
    Bound p (U ∪ S) (C * ((b : ℝ)⁻¹) ^ #S) (fun E => w E * T.score S E) := by
  have hy := T.nonneg
  have hu := T.u_pos
  refine hw.attach T.rate hd (d := T.u ^ #S) (c := fun R => T.y ^ #R) (T.score_nonneg _)
    (fun _ => by positivity) (by positivity) ?_ ?_
  · intro E
    rw [score, div_mul_cancel₀ _ (by positivity)]
    exact le_of_eq (by simpa only [prod_const] using prod_one_add (f := fun _ => T.y) (S ∩ E))
  · simp_rw [← mul_pow p T.y]
    exact le_trans (le_of_eq (by
      simpa only [prod_const] using (prod_one_add (f := fun _ => p * T.y) S).symm))
      (T.cost_pow _)

/-- The difference of the fault counts on this pair is small. -/
abbrev Close (h : ℕ) (A B E : Finset V) : Prop :=
  #(A ∩ E) ≤ #(B ∩ E) + 2 * h ∧ #(B ∩ E) ≤ #(A ∩ E) + 2 * h

/-- **Strict contraction for a pair of balanced blocks.** A product of
such tilts can be estimated recursively. The conclusion controls the
moments needed in the next step on every unused site. -/
theorem pair (hw : Bound p U C w) (hd : Disjoint U (A ∪ B)) (hd' : Disjoint A B)
    (ha : #A = L) (hb : #B = L) (hL : 0 < L) (hwid : 64 * h ^ 2 ≤ L) :
    Bound p (U ∪ (A ∪ B)) (C * (((b : ℝ)⁻¹) ^ #(A ∪ B) * (15 / 16)))
      (fun E => w E * if Close h A B E then T.score (A ∪ B) E else 0) := by
  obtain ⟨z, hz, he⟩ := frequency hL
  have hy := T.nonneg
  have hu := T.u_pos
  let S := A ∪ B
  let c := fun R => T.y ^ #R * bonus (phases A z) R
  have hc : ∀ R, 0 ≤ c R := fun R =>
    mul_nonneg (pow_nonneg hy _) (bonus_nonneg (phases_unit A hz) R)
  refine hw.attach T.rate hd (d := T.u ^ #S * (9 / 5))
    (fun E => by split <;> first | exact T.score_nonneg _ _ | exact le_rfl) hc (by positivity) ?_ ?_
  · intro E
    split
    next hE =>
      have hle := marked_lower hz he hL hwid T.lower T.upper
        ((card_le_card inter_subset_left).trans_eq ha) hE.1 hE.2
      unfold c S
      rw [score, ← mul_assoc, div_mul_cancel₀ _ (by positivity), expand _ _ T.actual,
        phases_inter hd']
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    next =>
      rw [zero_mul]
      exact sum_nonneg fun R _ => hc R
  · unfold c S
    simp_rw [← mul_assoc (p ^ _), ← mul_pow p T.y]
    rw [expand _ _ T.reference, phases_prod hd', ha, hb]
    have hle := marked_upper hz he hL (r := T.s / 2)
      (by linarith [T.lower]) (by linarith [T.upper])
    have hp := T.rate
    calc
      _ ≤ (1 + p * T.y) ^ #(A ∪ B) * (27 / 16) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (((b : ℝ)⁻¹) ^ #(A ∪ B) * T.u ^ #(A ∪ B)) * (27 / 16) :=
        mul_le_mul_of_nonneg_right (T.cost_pow _) (by norm_num)
      _ = _ := by ring

end Tilt

end Tilt

end SyndromePacking.Critical
