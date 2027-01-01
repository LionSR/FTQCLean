/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Panels
import FTQCLean.FT.Readout.TotalGates.Power
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.PowerBudget

/-!
# What a fourth-root gate budget buys

Use the same whole-budget floors as for exponents strictly above
`1/4`. The strong test asks for one circuit at the prescribed
length meeting both gate budgets and all three resource caps.
The weak test lets a relaxed competitor choose one of each.
-/

open Real StabCode.Work Symp.Checks.TripartiteLatin

namespace PauliReadout.Critical

/-- Target for each of depth, controls and spare sites. -/
def cap (ρ k : ℕ) := 3 * k.sqrt + 1 - ρ

/-- One circuit at the target length fits both prices simultaneously. -/
def Joint (c : ℝ) (ρ k : ℕ) : Prop :=
  ρ ≤ 3 * k.sqrt + 1 ∧
  ∃ G, Direct (k + cap ρ k) k (cap ρ k) G (cap ρ k) ∧
    G ≤ k + cap ρ k + 2 * k + powerBudget (1 / 4) c k ∧ G ≤ powerGates (1 / 4) c k

/-- One resource at the target, with free sign repairs. It suffices
to meet either the premium or the total gate budget. -/
def Possible (c : ℝ) (ρ k : ℕ) : Prop :=
  ρ ≤ 3 * k.sqrt + 1 ∧
  ∃ n A G T, Relaxed n k A G T ∧ min T (min A (n - k)) ≤ cap ρ k ∧
    (G ≤ n + 2 * k + powerBudget (1 / 4) c k ∨ G ≤ powerGates (1 / 4) c k)

/-- The joint circuit exists and even saving one more unit on
a single axis under either budget is impossible. -/
def ExactSaving (c : ℝ) (ρ k : ℕ) : Prop :=
  Joint c ρ k ∧ ¬ Possible c (ρ + 1) k

variable {c : ℝ} {k ρ : ℕ}

theorem Joint.possible (h : Joint c ρ k) : Possible c ρ k := by
  obtain ⟨hs, _, h, hp, _⟩ := h
  exact ⟨hs, _, _, _, _, h.relaxed, min_le_left _ _, Or.inl hp⟩

theorem Possible.mono {σ : ℕ} (h : Possible c ρ k) (hle : σ ≤ ρ) : Possible c σ k := by
  obtain ⟨hs, _, _, _, _, h, hu, he⟩ := h
  exact ⟨hle.trans hs, _, _, _, _, h, hu.trans (Nat.sub_le_sub_left hle _), he⟩

/-- The same savings are optimal for all the resource objectives.
This includes each resource alone and every nonnegative weighted sum. -/
theorem ExactSaving.optimal {R : ℕ → ℕ → ℕ → ℕ} {w : ℕ} (h : ExactSaving c ρ k)
    (r : ResourceCost R w) :
    resourceAtPremium k (powerBudget (1 / 4) c k) R = w * cap ρ k ∧
    resourceAtGates k (powerGates (1 / 4) c k) R = w * cap ρ k := by
  obtain ⟨⟨_, _, hd, hp, hg⟩, hn⟩ := h
  constructor
  · apply r.exact_of_match (hd.mono le_rfl le_rfl hp le_rfl)
    intro n A T hf
    by_contra! hu
    unfold cap at hu
    exact hn ⟨by omega, _, _, _, _, hf, by unfold cap; omega, Or.inl le_rfl⟩
  apply r.total_match (hd.mono le_rfl le_rfl hg le_rfl)
  intro n A T hf
  by_contra! hu
  unfold cap at hu
  exact hn ⟨by omega, _, _, _, _, hf, by unfold cap; omega, Or.inr le_rfl⟩

private theorem fourth (k : ℕ) : (k : ℝ) ^ (1 / 4 : ℝ) = √√(k : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  norm_num

/-- For positive savings, the board saves enough length to fit
the total budget whenever it fits the premium. -/
theorem Joint.of_price {e : ℕ} (hc : 0 ≤ c) (hρ : 1 ≤ ρ) (hr : ρ ≤ 3 * k.sqrt + 1)
    (hd : Direct (k + cap ρ k) k (cap ρ k) (k + cap ρ k + 2 * k + e) (cap ρ k))
    (hp : 3 * (e : ℝ) ≤ 23 * k.sqrt + 3 * c * √(k.sqrt : ℝ)) :
    Joint c ρ k := by
  have ht := Real.nat_sqrt_le_real_sqrt (a := k)
  have hv := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) hc
  refine ⟨hr, _, hd, Nat.add_le_add_left ?_ _, ?_⟩
  · rw [powerBudget, fourth, Nat.le_floor_iff (by positivity)]
    linarith only [hp, ht, hv]
  have hs : (cap ρ k : ℝ) ≤ 3 * (k.sqrt : ℝ) :=
    by exact_mod_cast show cap ρ k ≤ 3 * k.sqrt by unfold cap; omega
  rw [powerGates, fourth, Nat.le_floor_iff (by positivity)]
  push_cast
  linarith only [hs, ht, hp, hv]

theorem panel_test (hc : 0 ≤ c) (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * ρ ≤ k.sqrt)
    (hp : 3 * (panelPrice k ρ : ℝ) ≤ 23 * k.sqrt + 3 * c * √(k.sqrt : ℝ)) :
    Joint c ρ k :=
  Joint.of_price hc hρ (by omega) (Direct.panel hρ hk le_rfl (by unfold cap; omega)) hp

private theorem fourth_upper (k : ℕ) : √√(k : ℝ) ≤ √(k.sqrt : ℝ) + 1 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith only [Real.real_sqrt_le_nat_sqrt_succ (a := k),
    Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k.sqrt), Real.sqrt_nonneg (k.sqrt : ℝ)]

/-- A necessary condition at every length and with either gate budget. -/
theorem Possible.lower (h : Possible c ρ k) (hc : 0 ≤ c) (hk : 65536 + 5500 * ρ ≤ k.sqrt) :
    √(peakDemand k ρ : ℝ) ≤ 3 * c * √(k.sqrt : ℝ) + (80 + 13 * ρ + 3 * c) := by
  obtain ⟨_, n, A, G, T, h, ht, he⟩ := h
  have ha := Real.real_sqrt_le_nat_sqrt_succ (a := k)
  have hb := mul_le_mul_of_nonneg_left (fourth_upper k) hc
  have hr : √(peakDemand k ρ : ℝ) ≤ ((peakDemand k ρ - 1).sqrt : ℝ) + 1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have := Nat.lt_succ_sqrt' (peakDemand k ρ - 1)
    rw [Nat.succ_eq_add_one] at this
    exact_mod_cast show peakDemand k ρ ≤ ((peakDemand k ρ - 1).sqrt + 1) ^ 2 by omega
  rcases he with hp | hg
  · have he : 3 * ((n : ℝ) + 2 * k) + 23 * k.sqrt + ((peakDemand k ρ - 1).sqrt : ℝ) + 1 ≤
        3 * G + 48 + 10 * ρ := by exact_mod_cast h.peak_price hk ht
    have hh : (G : ℝ) ≤ n + 2 * k + (powerBudget (1 / 4) c k : ℝ) := by exact_mod_cast hp
    rw [powerBudget, fourth] at hh
    have hf := Nat.floor_le (by positivity : 0 ≤ 23 / 3 * √(k : ℝ) + c * √√(k : ℝ))
    linarith only [ha, hb, hr, he, hh, hf, Nat.cast_nonneg (α := ℝ) ρ]
  have he : 3 * (3 * (k : ℝ) + cap ρ k) + 23 * k.sqrt + ((peakDemand k ρ - 1).sqrt : ℝ) + 1 ≤
      3 * G + 48 + 10 * ρ := by exact_mod_cast h.total_peak_price (ρ := ρ) (by omega) ht
  have hl : 3 * (k.sqrt : ℝ) ≤ cap ρ k + (ρ : ℝ) :=
    by exact_mod_cast show 3 * k.sqrt ≤ cap ρ k + ρ by unfold cap; omega
  rw [powerGates, fourth, Nat.le_floor_iff (by positivity)] at hg
  linarith only [ha, hb, hr, he, hl, hg]

/-- A finite certificate for a specific circuit. The next saving
is tested against every relaxed competitor at either budget. -/
theorem ExactSaving.of_price {e : ℕ} (hc : 0 ≤ c) (hρ : 1 ≤ ρ)
    (hk : 65536 + 5500 * (ρ + 1) ≤ k.sqrt)
    (hd : Direct (k + cap ρ k) k (cap ρ k) (k + cap ρ k + 2 * k + e) (cap ρ k))
    (hp : 3 * (e : ℝ) ≤ 23 * k.sqrt + 3 * c * √(k.sqrt : ℝ))
    (hu : (3 * c * √(k.sqrt : ℝ) + (80 + 13 * (ρ + 1 : ℕ) + 3 * c)) ^ 2 <
      (peakDemand k (ρ + 1) : ℝ)) :
    ExactSaving c ρ k := by
  refine ⟨Joint.of_price hc hρ (by omega) hd hp, fun h => ?_⟩
  exact hu.not_ge (Real.sqrt_le_iff.mp (h.lower hc hk)).2

end PauliReadout.Critical
