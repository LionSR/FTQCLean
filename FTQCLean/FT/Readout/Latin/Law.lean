/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Latin.Slack

/-!
# Inverse cost law for a growing time budget

The first term in the deadline is the binary logarithm of the
row weight. If the additional time `s` tends to infinity, the
minimum control count is asymptotic to `3un/s` over a broad range.
There is also a second term in the minimum number of gates.
-/

open Filter Topology

noncomputable section

namespace PauliReadout.Latin

/-- A deadline measured relative to the logarithm of a row load. -/
def due (u e s : ℕ) := (2 * u - 1) * e + s

def widthRatio (u e s : ℕ) : ℝ :=
  (leastControls (length u e) (target u e) (due u e s) : ℝ) / length u e

def costRatio (u e s : ℕ) : ℝ :=
  (leastGatesAt (length u e) (target u e) (due u e s) : ℝ) / length u e

variable {u : ℕ} {s : ℕ → ℕ}

/-- **Width and cost at all growing offsets** `1 ≪ s ≪ b^(2u-2)`.
Both limits concern the actual optima over codes and plans. -/
theorem inverse_law (hu : 2 ≤ u) (hs : Tendsto s atTop atTop)
    (hr : Tendsto (fun e => (s e : ℝ) / ((2 : ℝ) ^ e) ^ (2 * u - 2)) atTop (𝓝 0)) :
    Tendsto (fun e => (s e : ℝ) * widthRatio u e (s e)) atTop (𝓝 (3 * (u : ℝ))) ∧
    Tendsto (fun e => costRatio u e (s e)) atTop (𝓝 (3 * (u : ℝ))) := by
  let p := fun e => offset (s e)
  let d := fun e => s e + p e
  obtain ⟨hd, ht⟩ := offset_slow hu hs hr
  have hc : ∀ᶠ e in atTop, 3 * u ≤ d e ∧ 2 ^ p e < d e ∧ d e < 2 * 2 ^ p e ∧
      p e < (2 * u - 2) * e := ht.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  obtain ⟨h₁, h₂⟩ := curve hu hc hd
  have hl := offset_load (3 * u) hs
  have h₃ := (offset_ratio.comp hs).mul (h₁.add hl)
  rw [zero_add, one_mul, Nat.cast_mul, Nat.cast_ofNat] at h₃
  have h₄ : Tendsto (fun e => (d e : ℝ) - 1) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hs)
    filter_upwards [hs.eventually (eventually_ge_atTop 2)] with e he
    have hv := (offset_bounds he).2.2.1
    rw [Function.comp_apply, le_sub_iff_add_le]
    exact_mod_cast Nat.add_le_add_left hv (s e)
  have h₅ := h₂.add ((hl.div_atTop h₄).const_add (3 * (u : ℝ)))
  rw [zero_add, add_zero] at h₅
  constructor
  · refine h₃.congr' ?_
    filter_upwards [ht] with e he
    obtain ⟨h, _, _, _, hq⟩ := he
    have hv : (d e : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by
      have hh : (1 : ℝ) < d e := by exact_mod_cast (show 1 < s e + offset (s e) by omega)
      exact hh.ne')
    change (s e : ℝ) / ((d e : ℝ) - 1) * (((d e : ℝ) - 1) *
        controlPrice u (p e) (d e) e - load (3 * u) (2 ^ p e) + load (3 * u) (2 ^ p e)) = _
    rw [sub_add_cancel, ← mul_assoc, div_mul_cancel₀ _ hv]
    change deadline u (p e) (d e) e = due u e (s e) at hq
    rw [controlPrice, hq]
    rfl
  refine h₅.congr' ?_
  filter_upwards [ht] with e he
  have hq : deadline u (p e) (d e) e = due u e (s e) := he.2.2.2.2
  change gatePrice u (p e) (d e) e - (3 * (u : ℝ) + load (3 * u) (2 ^ p e) /
    ((d e : ℝ) - 1)) + (3 * (u : ℝ) + load (3 * u) (2 ^ p e) / ((d e : ℝ) - 1)) = _
  rw [sub_add_cancel, gatePrice, hq]
  rfl

/-- Under a deadline, additional controls and additional gates
cost the same up to the allowance and batch rounding. -/
theorem Trade.premium {n r a v d T A E w : ℕ} (h : Trade n r a v d T A E w)
    (hv : 0 < v) (hd : 2 ≤ d) :
    let B := leastControls n (n - r) T
    let G := leastGatesAt n (n - r) T
    a * n + B ≤ G + r + r * w + 2 * E ∧ G ≤ a * n + B + r + r * w + 2 * E := by
  have hb := (leastControls_spec h.plan).2
  have hg := (leastGatesAt_spec h.plan).2
  obtain ⟨hw, hc⟩ := h.gap hv hd
  have := Nat.div_le_self E (d - 1)
  dsimp
  omega

private theorem premium_bound {e : ℕ} (hu : 2 ≤ u) :
    let b := 2 ^ e
    3 * u * b + 3 * u * b * (2 * b) + 2 * (27 ^ u * b ^ (2 * u - 1)) ≤
      (9 * u + 2 * 27 ^ u) * b ^ (2 * u - 1) := by
  let b := 2 ^ e
  have hi : b ≤ b ^ (2 * u - 1) := Nat.le_self_pow (by omega) _
  have hh : b ^ 2 ≤ b ^ (2 * u - 1) := Nat.pow_le_pow_right (by unfold b; positivity) (by omega)
  dsimp
  unfold b at hi hh
  linarith [Nat.mul_le_mul_left u hi, Nat.mul_le_mul_left u hh]

/-- **Second-order gate law.** In particular a time offset of
order `log n` suffices to attain the linear gate constant, and
the excess over `3un` is asymptotic to `3un/s`. -/
theorem gate_premium (hu : 2 ≤ u) (hs : Tendsto s atTop atTop)
    (hr : Tendsto (fun e => (s e : ℝ) / (2 : ℝ) ^ e) atTop (𝓝 0)) :
    Tendsto (fun e => (s e : ℝ) * (costRatio u e (s e) - 3 * u)) atTop (𝓝 (3 * (u : ℝ))) := by
  have hi : Tendsto (fun e => (s e : ℝ) / ((2 : ℝ) ^ e) ^ (2 * u - 2)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' hr (Eventually.of_forall fun _ => by positivity) ?_
    exact Eventually.of_forall fun e => div_le_div_of_nonneg_left (by positivity)
      (by positivity) (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by omega))
  have ht := (offset_slow hu hs hi).2
  have hw := (inverse_law hu hs hi).1
  let c := 9 * u + 2 * 27 ^ u
  have he := hr.const_mul (c : ℝ)
  rw [mul_zero] at he
  have hl := hw.sub he
  have hh := hw.add he
  rw [sub_zero] at hl
  rw [add_zero] at hh
  suffices hd : ∀ᶠ e in atTop,
      (s e : ℝ) * widthRatio u e (s e) - c * ((s e : ℝ) / 2 ^ e) ≤
        (s e : ℝ) * (costRatio u e (s e) - 3 * u) ∧
      (s e : ℝ) * (costRatio u e (s e) - 3 * u) ≤
        (s e : ℝ) * widthRatio u e (s e) + c * ((s e : ℝ) / 2 ^ e) from
    hl.squeeze' hh (hd.mono fun _ h => h.1) (hd.mono fun _ h => h.2)
  filter_upwards [ht, eventually_ge_atTop (3 * u + 5 * u)] with e h h₀
  obtain ⟨hd, hv, hv', hp, hq⟩ := h
  have hx := available_trade hu h₀ hd hv hv' hp
  rw [hq] at hx
  obtain ⟨h₁, h₂⟩ := hx.premium (by positivity) (by omega)
  let B := leastControls (length u e) (target u e) (due u e (s e))
  let G := leastGatesAt (length u e) (target u e) (due u e (s e))
  have hb := premium_bound (e := e) hu
  have h₃ : 3 * u * length u e + B ≤ G + c * (2 ^ e) ^ (2 * u - 1) := by
    unfold B G c target due
    omega
  have h₄ : G ≤ 3 * u * length u e + B + c * (2 ^ e) ^ (2 * u - 1) := by
    unfold B G c target due
    omega
  have h₅ : 3 * (u : ℝ) * length u e + B ≤ (G : ℝ) + c * ((2 : ℝ) ^ e) ^ (2 * u - 1) := by
    exact_mod_cast h₃
  have h₆ : (G : ℝ) ≤ 3 * (u : ℝ) * length u e + B + c * ((2 : ℝ) ^ e) ^ (2 * u - 1) := by
    exact_mod_cast h₄
  have hn : 0 < (length u e : ℝ) := by unfold length; positivity
  have ht' : (2 : ℝ) ^ e * ((2 : ℝ) ^ e) ^ (2 * u - 1) = length u e := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * u)]
    simp [length]
  change (s e : ℝ) * ((B : ℝ) / length u e) - c * ((s e : ℝ) / 2 ^ e) ≤
      (s e : ℝ) * ((G : ℝ) / length u e - 3 * u) ∧
    (s e : ℝ) * ((G : ℝ) / length u e - 3 * u) ≤
      (s e : ℝ) * ((B : ℝ) / length u e) + c * ((s e : ℝ) / 2 ^ e)
  have h₇ := mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ (s e : ℝ) * 2 ^ e)
  have h₈ := mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ (s e : ℝ) * 2 ^ e)
  constructor <;> field_simp <;> linarith [congrArg (· * (s e * (c : ℝ))) ht']

end PauliReadout.Latin
