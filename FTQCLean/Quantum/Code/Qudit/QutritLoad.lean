/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.QutritBand

/-!
# An analytic bound on the two-neighbour load

New certificate for the qutrit Hamming bound. The lower bound on
`QuditStep.Rlb`, after clearing denominators, is a cubic in `u = r/s`.
A quadratic tangent minorant certifies an entire interval at once.
Only the few smallest `s` need a direct bound on each neighbour sum.
-/

namespace QuditBridge.Band

variable {x u d θ z : ℚ} {s r : ℕ}

/-- For a cubic with nonpositive leading coefficient, use the expansion
at `z` and replace the coefficient of `(u-z)²` by its value at `u=1`. -/
private def cubic (a b c e z : ℚ) : Bool :=
  let m := b + a * (2 * z + 1)
  decide (a ≤ 0) && decide (0 < m) &&
    decide ((3 * a * z ^ 2 + 2 * b * z + c) ^ 2 ≤ 4 * m * (a * z ^ 3 + b * z ^ 2 + c * z + e))

private theorem cubic_sound {a b c e : ℚ} (h : cubic a b c e z) (hu : u ≤ 1) :
    0 ≤ a * u ^ 3 + b * u ^ 2 + c * u + e := by
  let m := b + a * (2 * z + 1)
  let f := a * z ^ 3 + b * z ^ 2 + c * z + e
  let g := 3 * a * z ^ 2 + 2 * b * z + c
  simp only [cubic,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ha,hm⟩,hd⟩ := h
  change 0 < m at hm
  change g ^ 2 ≤ 4 * m * f at hd
  have hq : 0 ≤ f + g * (u - z) + m * (u - z) ^ 2 := by
    apply nonneg_of_mul_nonneg_right _ hm
    linarith only [hd,sq_nonneg (2 * m * (u - z) + g)]
  have hc := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos ha (sub_nonpos.mpr hu)) (sq_nonneg (u - z))
  unfold f g m at hq
  linarith only [hq,hc]

/-- The four coefficients of the cleared inequality. -/
def checkCubic (x d θ z : ℚ) : Bool :=
  cubic (-(17 * θ + 28) * x)
    (49 * θ * (2 - x + (2 + d) * x) + 32 * θ * (110 / 17 - x + d * x) + 56)
    (49 * θ * (-(2 + d) * (2 - x) - (1 + d) * x) + 32 * θ * d * (110 / 17 - x) -
      28 * (2 - x - x * d * (1 + d)))
    (49 * θ * (1 + d) * (2 - x) - 28 * d * (1 + d) * (2 - x)) z

private theorem cleared (h : checkCubic x d θ z) (hu : u ≤ 1) :
    28 * (u + d) * (1 - u + d) * (2 - x - x * u) ≤
      49 * θ * (1 - u) * (1 - u + d) * (2 - x - x * u) +
        32 * θ * u * (u + d) * (110 / 17 - x + x * u) := by
  unfold checkCubic at h
  linarith only [cubic_sound h hu]

private def rate (x d u : ℚ) : ℚ :=
  7 * (1 - u) / (2 * (u + d)) + 16 * u * mu x u / (7 * (1 - u + d))

private theorem rate_bound (h : checkCubic x d θ z) (hx : x ≤ 371 / 200) (hθ : 3 / 100 ≤ θ)
    (hd : 0 < d) (hd1 : d ≤ 1) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    2 ≤ θ * rate x d u := by
  have hp : 0 < u + d := by positivity
  have hq : 0 < 1 - u + d := by linarith
  unfold rate mu
  split
  · rename_i he
    have he' : 0 < 2 - x - u * x := by linarith
    field_simp
    linarith only [cleared h hu1]
  · have hu' : 1 / 16 ≤ u := by linarith [mul_le_mul_of_nonneg_right hx hu]
    have hr : 200 / 3 ≤ 7 * (1 - u) / (2 * (u + d)) + 16 * u * 2000 / (7 * (1 - u + d)) := by
      refine le_add_of_nonneg_of_le (div_nonneg (by linarith) (by positivity)) ?_
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith only [mul_le_mul hθ hr (by norm_num) (by linarith : 0 ≤ θ)]

private theorem rate_le (hx : 0 ≤ x) (hs : (0 : ℚ) < s) (hr : r < s) (hd : 1 / s ≤ d) :
    rate x d (r / (s : ℚ)) ≤ QuditStep.Rlb 8 (mu x (r / (s : ℚ))) s r := by
  let v := (r : ℚ) / s
  have hu : 0 ≤ v := by unfold v; positivity
  have hu1 : v < 1 := (div_lt_one hs).mpr (by exact_mod_cast hr)
  have hm : 0 ≤ mu x v := le_trans zero_le_one (mu_lower hx hu)
  refine le_trans (b := rate x (1 / s) v) ?_ (le_of_eq ?_)
  · unfold rate
    exact add_le_add
      (div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith))
      (div_le_div_of_nonneg_left (by positivity) (by have : 0 < 1 / (s : ℚ) := by positivity
                                                     linarith) (by linarith))
  · have hrs : (r : ℚ) < s := by exact_mod_cast hr
    unfold rate QuditStep.Rlb v
    push_cast
    congr 1
    · field_simp
      ring
    · have h1 : (0 : ℚ) < s - (r : ℚ) + 1 := by linarith
      field_simp
      ring

private theorem half_load (h : checkCubic x d θ z) (hx : 0 ≤ x) (hx' : x ≤ 371 / 200)
    (hθ : 3 / 100 ≤ θ) (hd : 1 / (s : ℚ) ≤ d) (hd1 : d ≤ 1) (hs : 1 ≤ s) (r : ℕ) :
    QuditStep.ell 8 (fun r => mu x (r / (s : ℚ))) s r ≤ θ / 2 := by
  unfold QuditStep.ell
  split
  case isFalse => linarith
  case isTrue hr =>
    have hs' : (0 : ℚ) < s := by exact_mod_cast (show 0 < s by omega)
    have hu : (r : ℚ) / s ≤ 1 := (div_le_one hs').mpr (by exact_mod_cast hr.le)
    have hb := rate_bound h hx' hθ (lt_of_lt_of_le (by positivity) hd) hd1
      (by positivity) hu
    have ha := hb.trans (mul_le_mul_of_nonneg_left (rate_le hx hs' hr hd) (by linarith))
    have hp : 0 < QuditStep.Rlb 8 (mu x (r / (s : ℚ))) s r :=
      pos_of_mul_pos_right (by linarith : 0 < θ * QuditStep.Rlb 8 (mu x (r / (s : ℚ))) s r)
        (by linarith : 0 ≤ θ)
    rw [div_le_iff₀ hp]
    linarith

/-- For larger shells it suffices to certify a single cubic for all
fractions `u` and an upper bound `d` on `1/s`. -/
theorem loads_of_cubic (h : checkCubic x d θ z) (hx : 0 ≤ x) (hx' : x ≤ 371 / 200)
    (hθ : 3 / 100 ≤ θ) (hd : 1 / (s : ℚ) ≤ d) (hd1 : d ≤ 1) (hs : 1 ≤ s) :
    loads s x θ := by
  intro k
  have he := half_load h hx hx' hθ hd hd1 hs
  refine le_trans (add_le_add (b := θ / 2) ?_ (he (k + 1))) (by linarith)
  split
  · linarith
  · exact he _

/-- Direct test of the neighbour sums, used for a short initial range. -/
def checkSmall (s : ℕ) (x θ : ℚ) : Bool :=
  (List.range (s + 1)).all fun k =>
    decide ((if k = 0 then 0 else QuditStep.ell 8 (fun r => mu x (r / (s : ℚ))) s (k - 1)) +
      QuditStep.ell 8 (fun r => mu x (r / (s : ℚ))) s (k + 1) ≤ θ)

theorem loads_of_small (h : checkSmall s x θ) (hθ : 0 ≤ θ) : loads s x θ := by
  intro k
  by_cases hk : k ≤ s
  · exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr (by omega)))
  · simp [QuditStep.ell,show k ≠ 0 by omega,show ¬k - 1 < s by omega,show ¬k + 1 < s by omega,hθ]

end QuditBridge.Band
