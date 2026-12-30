/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.GateWidth

/-!
# How many gates can be removed at the optimum?

The refund is the number of gates that can be removed without
changing the optimized cost. The upgrade is the number to add
to save one unit of weight. Together they span the price step.
-/

open Filter Real Topology StabCode.Work StabCode.Work.CubicSurplus StabCode.Work.Whole

namespace PauliReadout.Whole

open Cubic
open CeilingGrid Critical

namespace Charge

/-- Optimized resource cost at each payload. -/
noncomputable def optimum (b : Charge) (g : ℕ → ℝ) (R : ℕ → ℕ → ℕ → ℕ) (k : ℕ) :=
  b.cost k (b.budget g k) R

/-- Maximum gate reduction preserving the optimum, with reoptimization. -/
noncomputable def refund (b : Charge) (g : ℕ → ℝ) (R : ℕ → ℕ → ℕ → ℕ) (k : ℕ) :=
  b.budget g k - b.price k (b.optimum g R k) R

/-- Minimum extra gates to reduce the cost by at least one diagonal unit. -/
noncomputable def upgrade (b : Charge) (g : ℕ → ℝ) (R : ℕ → ℕ → ℕ → ℕ) (w k : ℕ) :=
  b.price k (b.optimum g R k - w) R - b.budget g k

/-- The original optimum and the tighter cap are both attainable. -/
structure Valid (b : Charge) (g : ℕ → ℝ) (R : ℕ → ℕ → ℕ → ℕ) (w k : ℕ) : Prop where
  current : b.Feasible k (b.optimum g R k) R (b.budget g k)
  size : w ≤ b.optimum g R k
  tighter : ∃ F, b.Feasible k (b.optimum g R k - w) R F

namespace Valid

variable {b : Charge} {g : ℕ → ℝ} {k w : ℕ} {R : ℕ → ℕ → ℕ → ℕ}
  (p : b.Valid g R w k)
include p

theorem affordable : b.price k (b.optimum g R k) R ≤ b.budget g k :=
  (price_iff p.current).mpr p.current

theorem refund_iff (d : ℕ) : d ≤ b.refund g R k ↔
    d ≤ b.budget g k ∧ b.Feasible k (b.optimum g R k) R (b.budget g k - d) := by
  rw [← price_iff p.current, refund]
  have := p.affordable
  omega

theorem unchanged {d : ℕ} (hd : d ≤ b.refund g R k) :
    b.cost k (b.budget g k - d) R = b.optimum g R k := by
  have hf := ((p.refund_iff d).mp hd).2
  refine hf.cost_le.antisymm ?_
  exact ((price_iff hf.optimal).mp (((price_iff hf.optimal).mpr hf.optimal).trans
    (Nat.sub_le _ _))).cost_le

theorem upgrade_iff (d : ℕ) : b.upgrade g R w k ≤ d ↔
    b.Feasible k (b.optimum g R k - w) R (b.budget g k + d) := by
  obtain ⟨_, hf⟩ := p.tighter
  rw [← price_iff hf, upgrade]
  omega

theorem strict (hw : 0 < w) : b.budget g k < b.price k (b.optimum g R k - w) R := by
  obtain ⟨_, hf⟩ := p.tighter
  by_contra! hn
  have ht : b.optimum g R k ≤ b.optimum g R k - w := ((price_iff hf).mp hn).cost_le
  have := p.size
  omega

theorem split (hw : 0 < w) :
    b.refund g R k + b.upgrade g R w k = b.width k (b.optimum g R k) R w := by
  have := p.affordable
  have := p.strict hw
  unfold refund upgrade width
  omega

end Valid

variable (b : Charge) {g : ℕ → ℝ} {z : ℝ} {R : ℕ → ℕ → ℕ → ℕ} {w : ℕ}
  (h : GateSurplus g) (hz : Tendsto (second g) atTop (𝓝 z))
  (r : ResourceCost R w) (hw : 0 < w)

include h hz r hw

theorem optimum_near : Near g (fun k => b.optimum g R k / w) := by
  have hh := (b.measured r hw h hz).bounds h
  refine ⟨max (b.upper z + 1) (2 - b.lower z), ?_⟩
  filter_upwards [hh.1 (-b.upper z - 1) (by linarith), hh.2 (2 - b.lower z) (by linarith)]
    with k hl hu
  rw [abs_le]
  unfold optimum
  unfold deviation at hl hu
  exact ⟨by linarith only [hl, le_max_left (b.upper z + 1) (2 - b.lower z)],
    hu.le.trans (le_max_right _ _)⟩

theorem valid : ∀ᶠ k in atTop, b.Valid g R w k := by
  have hc := b.optimum_near h hz r hw
  have hf := b.feasible_quote h hz r hw (near_lower hc) (sub_one_lt (b.lower z))
  filter_upwards [b.bracket h hz (sub_one_lt (b.lower z)) (lt_add_one (b.upper z)),
    (hc.large h).eventually (eventually_ge_atTop 1), hf] with k hp hk ht
  have hu := fits r hw (c := w * roundedCap g (b.lower z - 1) k) hp
    (by rw [Nat.mul_div_cancel_left _ hw])
  exact ⟨hu.optimal, by simpa using (Nat.le_div_iff_mul_le hw).mp hk, _, ht⟩

omit hz in
/-- The two directions add to one marginal price for every sufficiently
large payload up to a vanishing relative error. -/
theorem split_limit (hzero : Tendsto (second g) atTop (𝓝 0)) :
    Tendsto (fun k => ((b.refund g R k : ℝ) + b.upgrade g R w k) * g k / √(k : ℝ))
      atTop (𝓝 (7 / 3)) := by
  apply (b.width_limit h r hw (b.optimum_near h hzero r hw) hzero).congr'
  filter_upwards [b.valid h hzero r hw] with k hk
  rw [← hk.split hw, Nat.cast_add]

end Charge

end PauliReadout.Whole
