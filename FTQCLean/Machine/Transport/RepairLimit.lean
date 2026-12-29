/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.ErrorCharge
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# How many physical errors must one allow?

Write `M = min n (w*q)`. For effective deficit `q`, the probability of
passing the coherent radius-`r` Pauli filter is exponentially small until
the quaternary entropy on `M` sites pays for `q` fair bits. In particular
the necessary radius is linear in `q` whenever either the check weight or
the ratio `n / q` stays bounded. There is no assumption on the number of
checks touching a given site.
-/

open Real Finset

namespace AtomArray.Transport

open PhaseNoise

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {C : StabCode δ} {G : B → Pauli δ} {w r : ℕ} {f : δ ↪ A}
  {params : Params} {c : Conf A} {σ : List (Op A)} {ν : Conf A → PhaseNoise A}
  {q : ℝ}

private theorem four_tilt {m x : ℝ} (hm : 0 < m) (hx : 0 < x)
    (h : 4 * x ≤ 3 * m) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧
      m * log (1 + 3 * p) - x * log p = m * qaryEntropy 4 (x / m) := by
  let z := x / m
  have hz : 0 < z := div_pos hx hm
  have hz' : z ≤ 3 / 4 := (div_le_iff₀ hm).mpr (by linarith)
  have hy : 0 < 1 - z := by linarith
  let u := 3 * (1 - z)
  have hu : 0 < u := by unfold u; positivity
  refine ⟨z / u, div_pos hz hu, (div_le_one hu).mpr (by unfold u; linarith), ?_⟩
  have he : 1 + 3 * (z / u) = (1 - z)⁻¹ := by unfold u; field_simp; ring
  have ha : x = m * z := (mul_div_cancel₀ x hm.ne').symm
  change _ = m * qaryEntropy 4 z
  rw [he, ha, log_div hz.ne' hu.ne', show u = 3 * (1 - z) from rfl,
    log_mul (by norm_num) hy.ne', qaryEntropy, binEntropy, log_inv, log_inv]
  norm_num
  ring

private theorem repair_cost {q m : ℝ} (hq : 0 < q) (hm : 0 ≤ m) :
    let p := q / (12 * max q m)
    0 < p ∧ p ≤ 1 ∧ m * log (1 + 3 * p) ≤ q / 4 := by
  intro p
  have hs := le_max_left q m
  have hd : 0 < 12 * max q m := by positivity
  have hp : 0 < p := div_pos hq hd
  refine ⟨hp, (div_le_one hd).mpr (by linarith), ?_⟩
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) hm).trans ?_
  rw [add_sub_cancel_left]
  refine (mul_le_mul_of_nonneg_right (le_max_right q m) (by positivity : 0 ≤ 3 * p)).trans_eq ?_
  unfold p
  field_simp
  ring

/-- **Optimized physical error bound**, with natural logs. At radius zero
this recovers the full independent-bit exponent. -/
theorem CheckDeficit.error_entropy (h : CheckDeficit C f (evolve ν params c σ) q)
    (hq : 0 ≤ q) (hG : C.IsGeneratedBy G) (hw : ∀ i, (G i).support.card ≤ w)
    (g : δ ↪ A) (a : A → F2) (F : List F2 → Outside f → Pauli δ) (x : δ → F2)
    (hr : 4 * (r : ℝ) ≤ 3 * min (Fintype.card δ : ℝ) (w * q)) :
    let m := min (Fintype.card δ : ℝ) (w * q)
    evolve ν params c σ (errorTest C r g f a F x) ≤
      exp (m * qaryEntropy 4 (r / m) - q * log 2) := by
  intro m
  rcases r.eq_zero_or_pos with rfl | hpos
  · simp only [Nat.cast_zero, zero_div, qaryEntropy_zero, mul_zero, zero_sub]
    refine h (η := log 2) ⟨log_pos (by norm_num), le_rfl, fun L => ?_⟩
    rw [exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
    simpa [hammingBallCard] using MaskedLayer.error_ball L hG hw 0 g f a F x
  have hx : 0 < (r : ℝ) := by positivity
  have hm : 0 < m := by change 4 * (r : ℝ) ≤ 3 * m at hr; linarith
  obtain ⟨p, hp, hp', he⟩ := four_tilt hm hx hr
  refine (h.error_bound hq hG hw r g a F x hp hp').trans_eq ?_
  rw [← he, sub_right_comm]

/-- **Explicit repair requirement.** Allowing radius at most
`q / (6 log (12 max 1 (min (n / q) w)))` still costs `exp (-q/4)`. -/
theorem CheckDeficit.repair (h : CheckDeficit C f (evolve ν params c σ) q)
    (hq : 0 < q) (hG : C.IsGeneratedBy G) (hw : ∀ i, (G i).support.card ≤ w)
    (g : δ ↪ A) (a : A → F2) (F : List F2 → Outside f → Pauli δ) (x : δ → F2)
    (hr : r * log (12 * max q (min (Fintype.card δ : ℝ) (w * q)) / q) ≤ q / 6) :
    evolve ν params c σ (errorTest C r g f a F x) ≤ exp (-(q / 4)) := by
  let m := min (Fintype.card δ : ℝ) (w * q)
  have hm : 0 ≤ m := by unfold m; positivity
  obtain ⟨hp, hp', hc⟩ := repair_cost hq hm
  refine (h.error_bound hq.le hG hw r g a F x hp hp').trans (exp_le_exp.mpr ?_)
  change r * log (12 * max q m / q) ≤ q / 6 at hr
  rw [← inv_div, log_inv] at hr
  linarith only [hr, hc, mul_le_mul_of_nonneg_left log_two_gt_d9.le hq.le, hq]

end AtomArray.Transport
