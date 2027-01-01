/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Pattern.SurvivorOrder
import FTQCLean.ForMathlib.Combinatorics.BooleanCube.KKL
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Independent resampling of local erasure patterns

A local pattern can be refreshed from a second sample, leaving all
other local patterns unchanged and preserving the original law on
average. The full loss may also use other data in the sample.

A bound on every binary cube of local alternatives then controls
the mean. Each pair of local alternatives is charged according to
its common survivors. The proof uses the dual bounds directly and
never needs to choose couplings realizing them.
-/

open Finset Real KKL

namespace PatternLoss

variable {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
  {w : Ω → ℝ} {n : ℕ} {Q : Fin n → Ω → Finset κ}

namespace CommonBound

/-- Slope of the chord of exp(η x) on [0,d]. -/
noncomputable def slope (η d : ℝ) : ℝ := (exp (η * d) - 1) / d

theorem slope_nonneg {η d : ℝ} (hη : 0 ≤ η) (hd : 0 ≤ d) : 0 ≤ slope η d :=
  div_nonneg (sub_nonneg.2 (one_le_exp_iff.2 (mul_nonneg hη hd))) hd

private theorem chord {x d : ℝ} (hx : 0 ≤ x) (hd : x ≤ d) (η : ℝ) :
    exp (η * x) ≤ 1 + slope η d * x := by
  rcases (hx.trans hd).eq_or_lt with h | h
  · have : x = 0 := le_antisymm (hd.trans_eq h.symm) hx
    simp [this]
  have hx' : x / d ≤ 1 := (div_le_iff₀ h).2 (by simpa using hd)
  have hc := convexOn_exp.2 (Set.mem_univ (η * d)) (Set.mem_univ 0)
    (div_nonneg hx h.le) (sub_nonneg.2 hx') (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at hc
  rw [show x / d * (η * d) = η * x by field_simp] at hc
  exact hc.trans_eq (by unfold slope; ring)

/-- Exponential moment bound for one group. The prefactor H can
include costs incurred in other groups. -/
theorem sum_exp_le [Nonempty Ω] {b η : ℝ} {X : Ω → Finset κ}
    (h : CommonBound X w b) (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (hη : 0 ≤ η) (f : Ω → ℝ) (L : ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hf : ∀ a c, f a + f c ≤ 2 * (L + H * exp (η * #(X a ∪ X c)ᶜ))) :
    ∑ a, w a * f a ≤ L + H * (1 + slope η (Fintype.card κ) * b) := by
  have ht := h.sum_le hw (mul_nonneg hH (slope_nonneg hη (Nat.cast_nonneg (Fintype.card κ))))
    (f := fun a => f a - (L + H)) (by
      intro a c
      have hc := chord (x := (#(X a ∪ X c)ᶜ : ℝ)) (d := Fintype.card κ) (by positivity)
        (by exact_mod_cast card_le_univ _) η
      linarith only [hf a c, mul_le_mul_of_nonneg_left hc hH])
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hm, one_mul] at ht
  linarith only [ht]

end CommonBound

/-- Refresh one local view from a second independent sample. -/
structure Refresh (w : Ω → ℝ) (Q : Fin n → Ω → Finset κ) where
  put : Fin n → Ω → Ω → Ω
  same : ∀ i x a, Q i (put i x a) = Q i a
  other : ∀ {i j}, j ≠ i → ∀ x a, Q j (put i x a) = Q j x
  invariant : ∀ i (f : Ω → ℝ), ∑ x, w x * (∑ a, w a * f (put i x a)) =
    ∑ x, w x * f x

namespace Refresh

omit [Fintype Ω] in
private theorem swap_sum (i : Fin n) (g : (Fin n → Bool) → Ω)
    (hg : ∀ s, g (KKL.flip i s) = g s) (f : Ω → Ω → ℝ) (a c : Ω) :
    (∑ s, f (g s) a) + ∑ s, f (g s) c =
      2 * ∑ s, f (g s) (if s i then a else c) := by
  rw [two_mul, ← sum_add_distrib]
  let u (s : Fin n → Bool) := f (g s) (if s i then a else c)
  change _ = (∑ s, u s) + ∑ s, u s
  conv_rhs => rhs; rw [← sum_flip i u]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  simp only [u, hg]
  cases h : s i <;> simp [KKL.flip, h, add_comm]

private theorem tensor [Nonempty Ω] (R : Refresh w Q)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    {b : Fin n → ℝ} (hb : ∀ i, CommonBound (Q i) w (b i))
    {η L H : ℝ} (hη : 0 ≤ η) (hH : 0 ≤ H)
    (I : Finset (Fin n)) (f : Ω → ℝ)
    (hc : ∀ (g : (Fin n → Bool) → Ω) (v : Fin n → Bool → Finset κ),
      (∀ i ∈ I, ∀ s, Q i (g s) = v i (s i)) →
      (∀ i ∉ I, ∀ s, g (KKL.flip i s) = g s) →
      ∑ s, f (g s) ≤ L + H * ∏ i ∈ I, exp (η * #(v i true ∪ v i false)ᶜ)) :
    2 ^ n * (∑ x, w x * f x) ≤
      L + H * ∏ i ∈ I, (1 + CommonBound.slope η (Fintype.card κ) * b i) := by
  induction I using Finset.induction_on generalizing f H with
  | empty =>
    have h (x : Ω) : 2 ^ n * f x ≤ L + H := by
      simpa using hc (fun _ => x) (fun _ _ => ∅) (by simp) (by simp)
    have he := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (h x) (hw x)
    simp only [mul_left_comm (w _) ((2 : ℝ) ^ n), ← mul_sum, ← sum_mul, hm, one_mul] at he
    simpa using he
  | @insert i I hi ih =>
    let m := 1 + CommonBound.slope η (Fintype.card κ) * b i
    have hm' : 0 ≤ m := add_nonneg zero_le_one (mul_nonneg
      (CommonBound.slope_nonneg hη (Nat.cast_nonneg _)) (hb i).nonneg)
    rw [← R.invariant i f, prod_insert hi, ← mul_assoc]
    apply ih (mul_nonneg hH hm')
    intro g v hQ hg
    let K := ∏ j ∈ I, exp (η * #(v j true ∪ v j false)ᶜ)
    have hK : 0 ≤ K := prod_nonneg fun _ _ => (exp_pos _).le
    rw [sum_comm]
    simp_rw [← mul_sum]
    refine ((hb i).sum_exp_le hw hm hη _ L (mul_nonneg hH hK) ?_).trans_eq ?_
    · intro a c
      let u (b : Bool) := if b then a else c
      let g' (s : Fin n → Bool) := R.put i (g s) (u (s i))
      let v' := Function.update v i (fun d => Q i (u d))
      have hc' := hc g' v' (by
        intro j hj s
        rcases mem_insert.1 hj with rfl | hj
        · simp [g', v', R.same]
        have hn : j ≠ i := ne_of_mem_of_not_mem hj hi
        simp only [g', R.other hn, hQ j hj, v', Function.update_of_ne hn]) (by
        intro j hj s
        obtain ⟨hn, hj⟩ := not_or.mp (mt mem_insert.2 hj)
        simp only [g', hg j hj]
        simp only [KKL.flip, Function.update_of_ne (Ne.symm hn)])
      have hv : ∏ j ∈ I, exp (η * #(v' j true ∪ v' j false)ᶜ) = K :=
        prod_congr rfl fun j hj => by
          simp only [v', Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
      rw [prod_insert hi, hv] at hc'
      simp only [v', Function.update_self, u, Bool.false_eq_true, ↓reduceIte] at hc'
      rw [swap_sum i g (hg i hi) (fun x t => f (R.put i x t)) a c]
      refine mul_le_mul_of_nonneg_left (hc'.trans_eq ?_) (by norm_num)
      ring
    unfold K
    ring

/-- **Product of the local moment bounds.** Each binary orientation
may result in an arbitrary global sample as long as every local
view follows its own orientation. -/
theorem average_le (R : Refresh w Q) (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    {b : Fin n → ℝ} (hb : ∀ i, CommonBound (Q i) w (b i))
    {η L H : ℝ} (hη : 0 ≤ η) (hH : 0 ≤ H) (f : Ω → ℝ)
    (hc : ∀ (g : (Fin n → Bool) → Ω) (v : Fin n → Bool → Finset κ),
      (∀ i s, Q i (g s) = v i (s i)) →
      ∑ s, f (g s) ≤ L + H * ∏ i, exp (η * #(v i true ∪ v i false)ᶜ)) :
    2 ^ n * (∑ x, w x * f x) ≤
      L + H * ∏ i, (1 + CommonBound.slope η (Fintype.card κ) * b i) := by
  have : Nonempty Ω := by
    by_contra! he
    simp at hm
  exact R.tensor hw hm hb hη hH univ f fun g v hv _ => hc g v fun i => hv i (mem_univ _)

end Refresh

end PatternLoss
