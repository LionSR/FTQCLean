/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.WholeLaw

/-!
# Gate prices for the two budget conventions

At fixed premium, the register length adds to the allowance.
At fixed total, the allowance is the same at every length.
We use the same inverse-price argument for both. In particular
`Charge.total.price` reduces to `gatesAtCost`.
-/

open Filter Real Topology StabCode.Work StabCode.Work.CubicSurplus StabCode.Work.Whole

namespace PauliReadout.Whole

open Cubic
open CeilingGrid Critical

/-- What the budget counts. -/
inductive Charge
  | premium
  | total

namespace Charge

variable (b : Charge)

/-- Reference point from which the surcharge is measured. -/
noncomputable def base (k : ℕ) := match b with
  | .premium => 23 / 3 * √(k : ℝ)
  | .total => 3 * (k : ℝ) + 32 / 3 * √(k : ℝ)

theorem base_nonneg (k : ℕ) : 0 ≤ b.base k := by cases b <;> unfold base <;> dsimp <;> positivity

noncomputable def budget (g : ℕ → ℝ) (k : ℕ) := ⌊b.base k + g k⌋₊

/-- The resulting total allowance for a register of length `n`. -/
def grant (k e n : ℕ) := match b with
  | .premium => n + 2 * k + e
  | .total => e

theorem grant_mono {x y : ℕ} (h : x ≤ y) (k n : ℕ) : b.grant k x n ≤ b.grant k y n := by
  cases b
  · exact Nat.add_le_add_left h _
  exact h

/-- Lower and upper saving corrections at the cube root. -/
noncomputable def lower (z : ℝ) : ℝ := match b with
  | .premium => 153 / 686 * z
  | .total => 108 / 343 * z

noncomputable def upper (z : ℝ) : ℝ := match b with
  | .premium => 27 / 98 * z
  | .total => 18 / 49 * z

/-- Minimum resource cost for the prescribed budget. -/
noncomputable def cost (k e : ℕ) (R : ℕ → ℕ → ℕ → ℕ) :=
  sInf {c | ∃ n A T, Direct n k A (b.grant k e n) T ∧ R (n - k) A T ≤ c}

/-- Feasibility at a cap `c` on the resource cost. -/
def Feasible (k c : ℕ) (R : ℕ → ℕ → ℕ → ℕ) (e : ℕ) :=
  ∃ n A T, Direct n k A (b.grant k e n) T ∧ R (n - k) A T ≤ c

/-- Minimum budget at a resource cap. Use `price_iff` with
one feasible budget to ensure the minimum is attained. -/
noncomputable def price (k c : ℕ) (R : ℕ → ℕ → ℕ → ℕ) :=
  sInf {e | b.Feasible k c R e}

variable {b} {k c e F l u w : ℕ} {R : ℕ → ℕ → ℕ → ℕ}

theorem price_iff (hf : b.Feasible k c R F) : b.price k c R ≤ e ↔ b.Feasible k c R e := by
  constructor
  · intro he
    obtain ⟨n, A, T, hd, hu⟩ : b.Feasible k c R (b.price k c R) :=
      Nat.sInf_mem (s := {t | b.Feasible k c R t}) ⟨F, hf⟩
    exact ⟨n, A, T, hd.mono le_rfl le_rfl (b.grant_mono he _ _) le_rfl, hu⟩
  exact fun hp => Nat.sInf_le hp

theorem Feasible.cost_le (hf : b.Feasible k c R e) : b.cost k e R ≤ c :=
  Nat.sInf_le hf

theorem Feasible.optimal (hf : b.Feasible k c R e) :
    b.Feasible k (b.cost k e R) R e :=
  Nat.sInf_mem (s := {t | b.Feasible k t R e}) ⟨c, hf⟩

variable (r : ResourceCost R w) (hw : 0 < w)
include r hw

theorem fits (p : Bracket k (b.grant k e) l u) (hu : u ≤ c / w) :
    b.Feasible k c R e := by
  refine ⟨_, _, _, p.upper, ?_⟩
  rw [Nat.add_sub_cancel_left]
  exact (r.same u).trans (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hw).mp hu)

theorem excludes (p : Bracket k (b.grant k e) l u) (hl : c / w < l) :
    ¬ b.Feasible k c R e := by
  rintro ⟨n, A, T, hd, hu⟩
  apply hl.not_ge
  rw [Nat.le_div_iff_mul_le hw, mul_comm]
  exact (Nat.mul_le_mul_left w (p.lower hd.relaxed)).trans ((r.lower _ _ _).trans hu)

/-- Integer division keeps the bounds even for nonintegral costs per unit. -/
theorem interval (p : Bracket k (b.grant k e) l u) :
    b.cost k e R / w ∈ Set.Icc l u := by
  have hf := fits r hw (c := w * u) p (by rw [Nat.mul_div_cancel_left _ hw])
  refine ⟨le_of_not_gt fun ht => excludes r hw p ht hf.optimal, ?_⟩
  exact (Nat.div_le_div_right hf.cost_le).trans_eq (Nat.mul_div_cancel_left _ hw)

variable (b) {g : ℕ → ℝ} {z : ℝ} (h : GateSurplus g) (hz : Tendsto (second g) atTop (𝓝 z))
include h hz

omit r hw in
theorem bracket {x y : ℝ} (hx : x < b.lower z) (hy : b.upper z < y) :
    ∀ᶠ k in atTop, Bracket k (b.grant k (b.budget g k)) (roundedCap g y k) (roundedCap g x k) := by
  cases b
  · exact premium_bracket h hz hx hy
  exact total_bracket h hz hx hy

theorem measured :
    Measured g (fun k => ((b.cost k (b.budget g k) R / w : ℕ) : ℝ)) (b.lower z) (b.upper z) := by
  intro ε he
  filter_upwards [b.bracket h hz (x := b.lower z - ε) (y := b.upper z + ε)
    (by linarith) (by linarith)] with k hk
  have hp := interval r hw hk
  exact ⟨Nat.cast_le.mpr hp.1, Nat.cast_le.mpr hp.2⟩

end Charge

end PauliReadout.Whole
