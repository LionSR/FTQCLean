/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Cubic.CubicPrice
import FTQCLean.Machine.Transport.Timing.PulseScale

/-!
# Joint gate and pulse cost from marginal survival

Balance the two charges after the experiment. The unit grid controls
the endpoint-only regime. The dyadic scales give the geometric mean of
the two expected counts with no logarithmic loss and no dependence on
the number of unused sites or on a lower bound for the score.
-/

open Matrix Real

namespace AtomArray.Transport.PhaseNoise.Protocol

open Cubic Feedback InstrumentTree

private theorem optimize {x a b : ℝ} (ha : x ≤ a)
    (hp : ∀ t : ℕ, x * 2 ^ t ≤ a + b * ((2 : ℝ) ^ t) ^ 2) :
    x ≤ √(9 * a * b / 2) := by
  by_contra! hx
  let y := (x + √(9 * a * b / 2)) / 2
  have hy : √(9 * a * b / 2) < y := by unfold y; linarith only [hx]
  have hy' : y < x := by unfold y; linarith only [hx]
  have hy₀ := lt_of_le_of_lt (sqrt_nonneg _) hy
  have hh : 9 * a * b ≤ 2 * y ^ 2 := by
    rcases le_total (9 * a * b / 2) 0 with h | h
    · linarith only [h, sq_nonneg y]
    have hs := pow_le_pow_left₀ (sqrt_nonneg _) hy.le 2
    rw [sq_sqrt h] at hs
    linarith only [hs]
  obtain ⟨t, ht, _⟩ := balance_large hy₀ (hy'.trans_le ha) hh
  rw [← div_eq_mul_inv, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)] at ht
  linarith only [hp t, ht,
    mul_lt_mul_of_pos_right hy' (by positivity : 0 < (2 : ℝ) ^ t)]

variable {A Ω δ I : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ] [Fintype I]
  {params : Params} {c : Conf A} {r u v e d : ℕ} {T₂ G z ε : ℝ}
  {f : Ω → δ ↪ A} {T : Result f I → ℝ} {X : Matrix (A → F2) I ℂ}
  {κ : JointLaw A} {p : Protocol params Ω r u (fun t => v * t ^ e) c}
  {B L : List (Op A) → ℝ}

/-- **Mean tradeoff, without a joint survival assumption.** Either
use the realized pair count times two, or supply any other pathwise
endpoint budget, such as atom count times pulse count. -/
theorem LinearDemand.product (h : p.LinearDemand κ f T X d z ε)
    (hτ : 0 < T₂) (hk : κ.marginal.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep) (hr : 1 ≤ r)
    (hd : 2 ≤ d) (hG : 0 < G) (hrc : (contactLength params : ℝ) ≤ G)
    (hD : coherentLength u v e (3 * T₂) ≤ G)
    (hx : X ≠ 0) (ht : ∀ ω i, BornTest (fun Y => T ⟨ω, i, Y⟩))
    (hres : Resources params c B L) :
    z * (p.score κ f T X - ε) ≤
      60 * r * G * √(Fintype.card δ / (d : ℝ) * p.expected κ X B * p.expected κ X L) := by
  let n := Fintype.card δ
  let x := 3 / (4 * r * G) * (z * (p.score κ f T X - ε))
  let a := 9 / 2 * p.expected κ X B
  let b := 100 * (n / (d : ℝ)) * p.expected κ X L
  have hh := h.cubic_price hτ hk hu he hp hsep hr hd hG hrc hD hx ht hres
  have ha : x ≤ a := by
    simpa only [pow_zero, mul_one, mul_zero, zero_mul, add_zero] using
      hh 0 (fee_zero n d).le
  have hb (t : ℕ) : x * 2 ^ t ≤ a + b * ((2 : ℝ) ^ t) ^ 2 := by
    refine (hh t (fee_le n d t)).trans_eq ?_
    unfold a b n
    ring
  have ho := optimize ha hb
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  rw [show 9 * a * b / 2 = 45 ^ 2 * (Fintype.card δ / (d : ℝ) *
      p.expected κ X B * p.expected κ X L) by unfold a b n; ring,
    sqrt_mul (by norm_num), sqrt_sq (by norm_num : (0 : ℝ) ≤ 45)] at ho
  unfold x at ho
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at ho
  linarith only [ho]

/-- A joint law for mean endpoint and pulse counts with the contact
radius and the movement scale combined into a single hardware factor.
The zero-range instance is included by continuity. -/
theorem LinearDemand.tradeoff (h : p.LinearDemand κ f T X d z ε)
    (hτ : 0 < T₂) (hk : κ.marginal.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep) (hr : 1 ≤ r)
    (hd : 2 ≤ d) (hx : X ≠ 0) (ht : ∀ ω i, BornTest (fun Y => T ⟨ω, i, Y⟩))
    (hres : Resources params c B L) :
    let R := max (contactLength params : ℝ) (coherentLength u v e (3 * T₂))
    z * (p.score κ f T X - ε) ≤
      60 * r * R * √(Fintype.card δ / (d : ℝ) * p.expected κ X B * p.expected κ X L) := by
  intro R
  have hr' : (contactLength params : ℝ) ≤ R := le_max_left _ _
  have hR := le_trans (Nat.cast_nonneg _) hr'
  let a := 60 * r * √(Fintype.card δ / (d : ℝ) * p.expected κ X B * p.expected κ X L)
  have ha : 0 ≤ a := by unfold a; positivity
  refine le_of_forall_pos_le_add fun b hb => ?_
  let G := R + b / (1 + a)
  have hG : R ≤ G := le_add_of_nonneg_right (by positivity)
  refine (h.product hτ hk hu he hp hsep hr hd (by unfold G; positivity : 0 < G)
    (hr'.trans hG) ((le_max_right ..).trans hG) hx ht hres).trans ?_
  have hh : b / (1 + a) * a ≤ b := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [hb]
  unfold G
  unfold a at *
  linarith only [hh]

end AtomArray.Transport.PhaseNoise.Protocol
