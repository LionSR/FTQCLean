/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Latin.Limits

/-!
# The discrete price of each extra layer

At fixed degree, any bounded number of ticks above the minimum
has an explicit constant cost in controls and in gates per site.
Letting this number diverge permits sublinear controls.
-/

open Filter Topology StabCode

noncomputable section

namespace PauliReadout.Latin

variable {u p d : ℕ}

/-- Block length and logical payload request. -/
def length (u e : ℕ) := (2 ^ e) ^ (2 * u)

def target (u e : ℕ) := length u e - 3 * u * 2 ^ e

/-- The deadline consists of the cut height plus the number of
full ticks after it. -/
def deadline (u p d e : ℕ) := (2 * u - 1) * e - p + d

/-- Control and gate prices at a given deadline, per data qubit. -/
def controlPrice (u p d e : ℕ) : ℝ :=
  (leastControls (length u e) (target u e) (deadline u p d e) : ℝ) / length u e

def gatePrice (u p d e : ℕ) : ℝ :=
  (leastGatesAt (length u e) (target u e) (deadline u p d e) : ℝ) / length u e

private theorem rising (m : ℕ) (hm : 0 < m) :
    Tendsto (fun e : ℕ => ((2 : ℝ) ^ e) ^ m) atTop atTop := by
  exact (tendsto_pow_atTop hm.ne').comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

private theorem allowance_small (hu : 2 ≤ u) :
    Tendsto (fun e : ℕ => ((27 ^ u * (2 ^ e) ^ (2 * u - 1) : ℕ) : ℝ) /
      length u e) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_div_atTop
    ((27 : ℝ) ^ u)
  refine h.congr' (Eventually.of_forall fun e => ?_)
  simp only [length, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_succ,
    Nat.sub_add_cancel (by omega : 1 ≤ 2 * u)]

private theorem large_alphabet {e : ℕ} (hu : 2 ≤ u) (he : p + 5 * u ≤ e) :
    3 * u * (3 * u - 1) ≤ (3 * u - 2 ^ p) * groups u p e ∨ 3 * u ≤ 2 ^ p := by
  by_cases hv : 3 * u ≤ 2 ^ p
  · exact .inr hv
  left
  have h₀ : 18 * u ^ 2 ≤ 27 ^ u := latin_exp_dom _ (by omega)
  have h₁ : 27 ^ u ≤ 2 ^ e := by
    refine (Nat.pow_le_pow_left (by decide : 27 ≤ 2 ^ 5) _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 2 ^ e ≤ groups u p e := by
    unfold groups
    have := Nat.mul_le_mul_right e (show 2 ≤ 2 * u - 2 by omega)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega))
  nlinarith [Nat.mul_le_mul_left (3 * u) (Nat.sub_le (3 * u) 1)]

/-- Finite plan using the coarse allowance only. The alphabet
condition is independent of the deadline. -/
theorem available_trade {e : ℕ} (hu : 2 ≤ u) (he : 3 * u + 5 * u ≤ e)
    (hd : 3 * u ≤ d) (hv : 2 ^ p < d) (hv' : d < 2 * 2 ^ p) (hp : p < (2 * u - 2) * e) :
    Trade (length u e) (3 * u * 2 ^ e) (3 * u) (2 ^ p) d (deadline u p d e)
      (hardware u p d e) (27 ^ u * (2 ^ e) ^ (2 * u - 1)) (2 * 2 ^ e) := by
  refine dyadic_trade hu hd hv hv' hp ?_ (allowance_latin (by omega) (Nat.le_self_pow (by omega) _))
  intro hi
  have h₁ := Nat.lt_two_pow_self (n := p)
  exact (large_alphabet (p := p) hu (by omega)).resolve_right (by omega)

/-- Uniform in the number of ticks. Half the number of additive
classes is already order `b^(2u-2)`. The smallness assumption
keeps rounding negligible even relative to a shrinking width. -/
theorem curve {p d : ℕ → ℕ} (hu : 2 ≤ u)
    (hc : ∀ᶠ e in atTop, 3 * u ≤ d e ∧ 2 ^ p e < d e ∧ d e < 2 * 2 ^ p e ∧
      p e < (2 * u - 2) * e)
    (hs : Tendsto (fun e => (d e : ℝ) / ((2 : ℝ) ^ e) ^ (2 * u - 2)) atTop (𝓝 0)) :
    Tendsto (fun e => ((d e : ℝ) - 1) * controlPrice u (p e) (d e) e -
        load (3 * u) (2 ^ p e)) atTop (𝓝 0) ∧
    Tendsto (fun e => gatePrice u (p e) (d e) e -
      (3 * (u : ℝ) + load (3 * u) (2 ^ p e) / (d e - 1 : ℝ))) atTop (𝓝 0) := by
  let a := 3 * u
  let E := fun e : ℕ => 27 ^ u * (2 ^ e) ^ (2 * u - 1)
  let T := fun e => deadline u (p e) (d e) e
  let A := fun e => hardware u (p e) (d e) e
  let r := fun e : ℕ => a * 2 ^ e
  let w := fun e : ℕ => 2 * 2 ^ e
  have ht : ∀ᶠ e in atTop, Trade (length u e) (r e) a (2 ^ p e) (d e) (T e) (A e) (E e) (w e) ∧
      0 < length u e ∧ 0 < 2 ^ p e ∧ 2 ≤ d e ∧ 1 ≤ w e := by
    filter_upwards [hc, eventually_ge_atTop (3 * u + 5 * u)] with e h he
    obtain ⟨hd, hv, hv', hp⟩ := h
    exact ⟨available_trade hu he hd hv hv' hp,
      by unfold length; positivity, by positivity, by omega,
      by change 0 < w e; unfold w; positivity⟩
  have hw : Tendsto (fun e => (d e : ℝ) * r e * w e / length u e) atTop (𝓝 0) := by
    have hh := hs.const_mul (2 * (a : ℝ))
    rw [mul_zero] at hh
    refine hh.congr' (Eventually.of_forall fun e => ?_)
    simp only [length, r, w, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
    conv_lhs => rw [← Nat.sub_add_cancel (show 2 ≤ 2 * u by omega), pow_add]
    ring
  obtain ⟨h₁, h₂⟩ := trade_limits ht (allowance_small hu) hw
  constructor
  · simpa only [controlPrice, target, mul_div_assoc, a, r, T] using h₁
  simpa only [gatePrice, target, a, r, T, Nat.cast_mul, Nat.cast_ofNat] using h₂

/-- Sharp limiting control and gate counts at every fixed offset
above the copying time. -/
theorem fixed_curve (hu : 2 ≤ u) (hd : 3 * u ≤ d) (hv : 2 ^ p < d) (hv' : d < 2 * 2 ^ p) :
    let x := load (3 * u) (2 ^ p) / (d - 1 : ℝ)
    Tendsto (controlPrice u p d) atTop (𝓝 x) ∧
    Tendsto (gatePrice u p d) atTop (𝓝 (3 * (u : ℝ) + x)) := by
  have hh : ∀ᶠ e in atTop, 3 * u ≤ d ∧ 2 ^ p < d ∧ d < 2 * 2 ^ p ∧ p < (2 * u - 2) * e := by
    filter_upwards [eventually_gt_atTop p] with e he
    exact ⟨hd, hv, hv', he.trans_le (Nat.le_mul_of_pos_left _ (by omega))⟩
  obtain ⟨h₁, h₂⟩ := curve (p := fun _ => p) (d := fun _ => d) hu hh
    ((rising _ (by omega)).const_div_atTop _)
  have hc : (d : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by
    have : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
    exact this.ne')
  have hw := (h₁.add_const (load (3 * u) (2 ^ p))).div_const ((d : ℝ) - 1)
  have hg := h₂.add_const (3 * (u : ℝ) + load (3 * u) (2 ^ p) / (d - 1 : ℝ))
  simpa only [sub_add_cancel, zero_add, mul_div_cancel_left₀ _ hc] using And.intro hw hg

/-- At the absolute fastest deadline at degree six, one can do
no better to leading order than nine controls per ten sites and
sixty-nine two-qubit gates per ten sites. -/
theorem six_limit :
    Tendsto (controlPrice 2 2 6) atTop (𝓝 (9 / 10)) ∧
    Tendsto (gatePrice 2 2 6) atTop (𝓝 (69 / 10)) := by
  have h := fixed_curve (by decide : 2 ≤ 2) (by decide : 6 ≤ 6) (by decide : 2 ^ 2 < 6)
    (by decide)
  norm_num [load] at h ⊢
  exact h

end PauliReadout.Latin
