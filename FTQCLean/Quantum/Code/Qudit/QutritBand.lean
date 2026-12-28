/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.QutritLong
import FTQCLean.Quantum.Code.Qudit.QutritLloydRatio

/-!
# Simultaneous ratio bounds on a band of qutrit shells

New estimates for Zhang–Chen (arXiv:2606.22538v2, eq. (8)). In the
remaining length range, for `xt+1 ≤ s ≤ yt+3`, a lower bound on the
ratios in the crude count depends only on `x` and the fraction `r/s`.
The Lloyd recurrence only needs an inequality at `y`. The offsets use
the four sites supplied by the improved volume bound.
-/

open QuditCrude QuditLong

namespace QuditBridge.Band

variable {t n s r : ℕ} {x y u θ b ρ : ℚ}

/-- Lower bound on the forward ratio for the support fraction `u`.
When the denominator is nonpositive, the source cannot occur. -/
def mu (x u : ℚ) : ℚ :=
  if 0 < 2 - x - x * u then (110 / 17 - x + x * u) / (2 - x - x * u) else 2000

/-- The specialization of the two-neighbour test in `QuditStep.N_le_nb`. -/
def loads (s : ℕ) (x θ : ℚ) : Prop :=
  ∀ k : ℕ, (if k = 0 then 0 else QuditStep.ell 8 (fun r => mu x (r / (s : ℚ))) s (k - 1)) +
    QuditStep.ell 8 (fun r => mu x (r / (s : ℚ))) s (k + 1) ≤ θ

theorem mu_lower (hx : 0 ≤ x) (hu : 0 ≤ u) : 1 ≤ mu x u := by
  unfold mu
  split
  · rename_i hd
    rw [le_div_iff₀ hd]
    linarith [mul_nonneg hx hu]
  · norm_num

theorem mu_upper (x u : ℚ) (hx' : x ≤ 371 / 200) :
    mu x u * (2 - x - x * u) ≤ 110 / 17 - x + x * u := by
  unfold mu
  split
  · rename_i hd
    rw [div_mul_cancel₀ _ hd.ne']
  · linarith

private theorem forward (h : Middle t n) (hx : 0 ≤ x) (hx' : x ≤ 371 / 200)
    (hl : x * t + 1 ≤ s) :
    mu x (r / (s : ℚ)) * (2 * t - s + 1 - r) ≤ 2 * n - 2 * t - s - 1 + r := by
  have hst : 0 ≤ x * (t : ℚ) := by positivity
  have hs : (0 : ℚ) < s := by linarith
  have hn : 72 * (t : ℚ) + 68 ≤ 17 * n := by exact_mod_cast h.lower
  let u := (r : ℚ) / s
  have hu : 0 ≤ u := by unfold u; positivity
  have he : u * s = r := div_mul_cancel₀ _ hs.ne'
  have hru : 0 ≤ (r : ℚ) - x * u * t := by
    linarith only [he,hu,mul_le_mul_of_nonneg_left hl hu]
  have hm := mu_lower hx hu
  change mu x u * _ ≤ _
  linarith only [hn,hru,mul_le_mul_of_nonneg_right (mu_upper x u hx') (Nat.cast_nonneg t),
    mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hl),mul_nonneg (le_trans zero_le_one hm) hru]

private theorem at_zero (h : Middle t n) (hx : 0 ≤ x) (hx' : x ≤ 371 / 200)
    (hl : x * t + 1 ≤ s) (hs : s + 1 ≤ 2 * t) :
    mu x 0 ≤ QuditCert.Aq t n s := by
  have hst : (s : ℚ) + 1 ≤ 2 * t := by exact_mod_cast hs
  have hmu := forward (r := 0) h hx hx' hl
  simp only [Nat.cast_zero,zero_div,sub_zero,add_zero] at hmu
  rw [QuditCert.Aq,le_div_iff₀ (by linarith)]
  have hm := mu_lower hx (le_refl 0)
  linarith

/-- The left endpoint suffices for the crude step. -/
theorem step (h : Middle t n) (hs : s + 1 ≤ 2 * t) (hx : 0 ≤ x) (hx' : x ≤ 371 / 200)
    (hl : x * t + 1 ≤ s) (hθ : loads s x θ) (hg : Good8 ρ (mu x 0) θ) :
    (Bq 8 t n (s + 1) : ℚ) ≤ ρ * Bq 8 t n s := by
  have := h.four
  refine step8 t n s hs (by omega) (fun r => mu x (r / (s : ℚ))) (fun r =>
    le_trans zero_le_one (mu_lower hx (by positivity))) (fun r _ _ =>
      forward (r := r) h hx hx' hl) θ ρ _ ρ hθ hg le_rfl hg.2.1 (at_zero h hx hx' hl hs)

/-- The right endpoint suffices for the Lloyd step. -/
theorem ratio (h : Middle t n) (hu : (s : ℚ) ≤ y * t + 3) (hb : 3 / 10 ≤ b) (hb' : b ≤ 1)
    (hr : 9 * b ≤ (1 - b) * (8 * (72 / 17 - y) * b - y)) : RatioTest t n s b := by
  have hn : 72 * (t : ℚ) + 68 ≤ 17 * n := by exact_mod_cast h.lower
  have h1 : 72 / 17 * (t : ℚ) - y * t + 1 ≤ n - s := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show (8 * (72 / 17 - y) * b - y) * t ≤
    8 * (n - (s : ℚ)) * b - (s - 1) from ?_) (sub_nonneg.mpr hb'))
  · linarith only [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg t)]
  · linarith only [hu,hb,mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ b)]

end QuditBridge.Band
