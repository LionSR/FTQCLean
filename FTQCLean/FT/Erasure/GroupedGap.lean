/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.GroupedConverse
import FTQCLean.FT.Noise.BernoulliTilt

/-!
# A quadratic exponent above the common-survivor bound

For n independently refreshable groups of B sites, an excess of
θ(B+2)n logical-site units over the common-survivor bound gives
entanglement fidelity at most 2 exp(−θ² n/9). The exponent is
uniform in the local dimension and in B. In particular, the
excess needed for any fixed error is of order (B+2)√n.
-/

open Finset Real

namespace PatternLoss

variable {ι κ Ω α k : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Ω] {w : Ω → ℝ} {n : ℕ} {Q : Fin n → Ω → Finset κ}

namespace CommonBound

/-- An upper bound can always be capped at the size of the register. -/
theorem cap {X : Ω → Finset κ} {b : ℝ} (h : CommonBound X w b)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1) : CommonBound X w (min b (Fintype.card κ)) := by
  intro f L hL hf
  rw [min_mul_of_nonneg _ _ hL]
  refine le_min (h f L hL hf) ?_
  have hi (x : Ω) : f (X x) ≤ Fintype.card κ * L := by
    have ha : (#(X x ∪ X x)ᶜ : ℝ) ≤ Fintype.card κ := by exact_mod_cast card_le_univ _
    linarith only [hf (X x) (X x), mul_le_mul_of_nonneg_right ha hL]
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hi x) (hw x)).trans_eq ?_
  rw [← sum_mul, hm, one_mul]

private theorem factor_le {B b : ℝ} (hB : 0 < B) (hb : 0 ≤ b) (hb' : b ≤ B)
    {η : ℝ} (hη : 0 ≤ η) :
    1 + slope η B * b ≤ exp (η * b + (η * B) ^ 2 / 8) := by
  have he : 1 + slope η B * b = 1 - b / B + b / B * exp (η * B) := by
    unfold slope
    ring
  have hp : 0 < 1 + slope η B * b :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (slope_nonneg hη hB.le) hb)
  rw [← log_le_iff_le_exp hp, he]
  refine (BernoulliLaplace.log_le_quarter (div_nonneg hb hB.le)
    ((div_le_iff₀ hB).2 (by simpa using hb')) (η * B)).trans_eq ?_
  field_simp

/-- Quadratic estimate for the product of the chord factors. -/
theorem prod_le {B η : ℝ} (hB : 0 < B) (hη : 0 ≤ η) {b : Fin n → ℝ}
    (hb : ∀ i, 0 ≤ b i) :
    ∏ i, (1 + slope η B * min (b i) B) ≤
      exp (η * ∑ i, b i + n * (η * B) ^ 2 / 8) := by
  have hi (i : Fin n) := factor_le hB (le_min (hb i) hB.le) (min_le_right (b i) B) hη
  refine (prod_le_prod₀ (fun i _ => add_nonneg zero_le_one
    (mul_nonneg (slope_nonneg hη hB.le) (le_min (hb i) hB.le))) fun i _ => hi i).trans ?_
  rw [← exp_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_fin, ← mul_div_assoc]
  exact exp_le_exp.2 (add_le_add (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => min_le_left _ _) hη) le_rfl)

end CommonBound

namespace Refresh

private theorem spectral_gap {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (n : ℕ) :
    ∃ t : ℕ, t ≤ n ∧ (t : ℝ) ≤ 2 * θ * n / 3 ∧
      SignedCube.error n t ≤ exp (-θ ^ 2 * n / 9) := by
  let t := ⌊2 * θ * n / 3⌋₊
  have ht : (t : ℝ) ≤ 2 * θ * n / 3 := Nat.floor_le (by positivity)
  have hn : (t : ℝ) ≤ n := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨t, Nat.cast_le.1 hn, ht, exp_le_exp.2 ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn'
  · norm_num [show t = 0 by simpa using hn]
  have hi : (t : ℝ) + 1 ≤ n := by
    have h : (t : ℝ) < n := by nlinarith [show (0 : ℝ) < n by positivity]
    exact_mod_cast (show t + 1 ≤ n from Nat.cast_lt.1 h)
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * θ * n / 3)
    (Nat.lt_floor_add_one (2 * θ * n / 3)).le 2
  rw [div_le_iff₀ (by positivity)]
  change (2 * θ * n / 3) ^ 2 ≤ (t + 1 : ℝ) ^ 2 at he
  linarith only [he, mul_le_mul_of_nonneg_left hi
    (show (0 : ℝ) ≤ θ ^ 2 * n by positivity)]

private theorem moment_gap {θ B η t n r b K : ℝ} (hB : 0 ≤ B)
    (hη : 0 ≤ η) (he : η * B = θ / 2) (hn : 0 ≤ n) (ht : t ≤ 2 * θ * n / 3)
    (hK : r + b + θ * (B + 2) * n ≤ K) :
    η * (r + t * (B + 3) - K) + (η * b + n * (η * B) ^ 2 / 8) ≤ -θ ^ 2 * n / 9 := by
  have h : r + b + t * (B + 3) - K ≤ -(θ * n) * B / 3 := by
    linarith only [hK, mul_le_mul_of_nonneg_right ht (show 0 ≤ B + 3 by linarith)]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left h hη, congrArg (fun x => x * θ * n) he,
    mul_nonneg (sq_nonneg θ) hn]

variable [Fintype α] [DecidableEq α] [Fintype k] [DecidableEq k] [Nonempty k]
  {U : KrausFamily k (ι → α)} {D : KrausFamily (ι → Option α) k}

/-- **All-code exponential strong converse.** If there are n independently
refreshable groups of B ≥ 1 sites, an excess of θ(B+2)n over their total
common-survivor budget (including the remainder r) forces exponential
decay at rate θ²/9 per group. All groups may have different local laws. -/
theorem fidelity_le_gap [Nonempty κ] (R : Refresh w Q) (hw : ∀ a, 0 ≤ w a)
    (hm : ∑ a, w a = 1) {b : Fin n → ℝ} (hb : ∀ i, CommonBound (Q i) w (b i))
    {loss : Ω → Finset ι} {r : ℝ}
    (hg : ∀ a c, (#(loss a ∪ loss c)ᶜ : ℝ) ≤ r + ∑ i, (#(Q i a ∪ Q i c)ᶜ : ℝ))
    (hU : U.IsTP) (hD : D.IsTP) (hd : 2 ≤ Fintype.card α)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hK : (r + (∑ i, b i) + θ * ((Fintype.card κ : ℝ) + 2) * n) *
      log (Fintype.card α) ≤ log (Fintype.card k)) :
    fidelity loss w U D ≤ 2 * exp (-θ ^ 2 * n / 9) := by
  let B := (Fintype.card κ : ℝ)
  have hB : 1 ≤ B := by unfold B; exact_mod_cast Fintype.card_pos (α := κ)
  have hB' : 0 < B := by linarith
  let η := θ / (2 * B)
  have hη : 0 ≤ η := by unfold η; positivity
  have he : η * B = θ / 2 := by unfold η; field_simp
  have hη' : η ≤ log (Fintype.card α) := by
    have ha := log_le_log (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ Fintype.card α by exact_mod_cast hd)
    nlinarith [Real.log_two_gt_d9]
  obtain ⟨t, ht, ha, hs⟩ := spectral_gap hθ hθ' n
  have h := R.fidelity_le hw hm (fun i => (hb i).cap hw hm) hg hU hD hd ht hη hη' hK
  rw [two_mul]
  refine h.trans (add_le_add hs ?_)
  refine (mul_le_mul_of_nonneg_left (CommonBound.prod_le hB' hη
    (fun i => (hb i).nonneg)) (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact exp_le_exp.2 (moment_gap hB'.le hη he (Nat.cast_nonneg n) ha le_rfl)

end Refresh

end PatternLoss
