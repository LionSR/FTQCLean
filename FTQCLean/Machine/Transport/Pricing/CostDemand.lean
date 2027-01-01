/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Network.LinearDemand

/-!
# From an exponential cut bound to a mean cost

A history with mean defect cost `c` retains the exponential score
`exp (-c)`. Take logarithms on that history and transfer the resulting
affine inequality to a signed Born test. Zero-amplitude branches are
kept in the tree and receive zero signed payoff.
-/

open Matrix Real
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise

open InstrumentTree

variable {A Ω δ I : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ] [Fintype I]
  {params : Params} {c : Conf A} {r u β d : ℕ} {H : ℕ → ℕ}
  {f : Ω → δ ↪ A} {T : Result f I → ℝ} {X : Matrix (A → F2) I ℂ}
  {C : StabCode δ} {η m q : ℝ}

/-- Exponential of the normalized cost, weighted by the branch mass. -/
noncomputable def retention (T : Result f I → ℝ) (y : Result f I) : ℝ :=
  exp (-(conditional T y)) * ‖y.amplitude‖ ^ 2

/-- Signed payoff of a history with allowance `q` and price `m`. -/
noncomputable def netTest (q m : ℝ) (T : Result f I → ℝ) (y : Result f I) : ℝ :=
  q * ‖y.amplitude‖ ^ 2 - m * T y

private theorem demand_log {pos : δ → Point} {E : List Link} {s : ℝ}
    (hr : 1 ≤ r) (hm : 0 < m)
    (h : ScoreDemand pos E d (q / (r * log 2)) (m / r) (2 ^ β) (exp (-s))) :
    ∃ j : ℕ, CutDemand pos E d j ∧
      (q - m * (β * log 2) - m * s) / log 2 ≤ (j : ℝ) * r := by
  obtain ⟨j, hj, he⟩ := h
  refine ⟨j, hj, ?_⟩
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hpow : (2 : ℝ) ^ β = exp (β * log 2) := by
    rw [exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [← exp_add, hpow, exp_le_exp,
    show (q / (r * log 2) - j) / (m / r) * log 2 = (q - j * r * log 2) / m by
      field_simp,
    ← le_sub_iff_add_le, div_le_iff₀ hm] at he
  rw [div_le_iff₀ hl]
  linarith only [he]

/-- A cost with an exponential cut estimate contributes additively
to the mean traffic, at the same price as initial entanglement. -/
theorem Protocol.net_demand (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (hr : 1 ≤ r) (hm : 0 < m) (hX : Seed β X)
    (hT : ∀ ω i, MatrixScore C η 1 (fun Y => retention T ⟨ω, i, Y⟩))
    (hpack : ∀ (pos : δ → Point) E y,
      (∀ U, exp (C.cutEbits (sites pos U) * η) * y ≤ 2 ^ (β + r * crossings E U)) →
        ScoreDemand pos E d (q / (r * log 2)) (m / r) (2 ^ β) y) :
    p.LinearDemand κ f (netTest (q - m * (β * log 2)) m T) X d (1 / log 2) 0 := by
  unfold LinearDemand
  intro f' P V y σ R hy ha tr htr
  by_cases hy' : y.amplitude = 0
  · refine ⟨0, fun _ _ => Nat.zero_le _, ?_⟩
    simp [V, conditional, hy']
  let W := logged (fun _ => T)
  let U := logged (fun _ => retention T)
  have hc : conditional U y = exp (-(conditional W y)) := by
    change exp (-(conditional W y)) * ‖y.amplitude‖ ^ 2 / ‖y.amplitude‖ ^ 2 = _
    exact mul_div_cancel_right₀ _ (by positivity)
  have hv : 0 < conditional U y := hc.symm ▸ exp_pos _
  have hh := (p.valid.recorded []).charge (κ.reference params) hX hr
    (T := U) (fun z i => hT z.2 i) hpack y σ R hy hv ha tr htr
  rw [hc, div_one] at hh
  have he : V y = q - m * (β * log 2) - m * conditional W y := by
    change ((q - m * (β * log 2)) * ‖y.amplitude‖ ^ 2 - m * W y) / ‖y.amplitude‖ ^ 2 = _
    rw [sub_div, mul_div_cancel_right₀ _ (by positivity), mul_div_assoc]
    rfl
  rw [he, sub_zero, div_mul_eq_mul_div, one_mul]
  exact demand_log hr hm hh

end AtomArray.Transport.PhaseNoise
