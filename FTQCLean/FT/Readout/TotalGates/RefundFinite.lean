/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Refund

/-!
# Certified finite gate reductions and next-unit costs

One panel price and one squared exclusion bound the price at a
given cap. At two adjacent caps this gives a guaranteed refund,
a ceiling on the refund, and the corresponding bounds on an upgrade.
-/

open StabCode.Work Symp.Checks.TripartiteLatin

namespace PauliReadout.Whole.Charge

/-- At `u` a single circuit meets all three caps. Below `l`
even a relaxed circuit cannot meet one of them. -/
structure PriceRange (b : Charge) (k s l u : ℕ) : Prop where
  direct : Direct (k + s) k s (b.grant k u (k + s)) s
  excluded : ∀ {e n A T}, e < l → Relaxed n k A (b.grant k e n) T →
    s < min T (min A (n - k))

namespace PriceRange

variable {b : Charge} {k s l u v y ρ w : ℕ} {R : ℕ → ℕ → ℕ → ℕ}

theorem of_panel (hs : s = 3 * k.sqrt + 1 - ρ) (hr : 1 ≤ ρ)
    (hk : 65536 + 5500 * ρ ≤ k.sqrt) (hl : 0 < l) (hu : panelPrice k ρ ≤ u)
    (hx : 7 * ρ ^ 2 + (3 * (l - 1) + 40 + 9 * ρ + shiftCost k.sqrt ρ - 23 * k.sqrt) ^ 2 <
      peakDemand k ρ) :
    PriceRange .premium k s l u ∧ PriceRange .total k s (3 * k + s + l) (3 * k + s + u) := by
  subst s
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (Direct.panel hr hk le_rfl (by omega)).mono le_rfl le_rfl
      (Nat.add_le_add_left hu _) le_rfl
  · intro e n A T he hd
    change Relaxed n k A (n + 2 * k + e) T at hd
    by_contra! ht
    have hp := (hd.peak_square hk ht).2
    rw [Nat.add_sub_cancel_left] at hp
    exact hx.not_ge (hp.trans (Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) _) _))
  · exact (Direct.panel_total hr hk).mono le_rfl le_rfl (Nat.add_le_add_left hu _) le_rfl
  intro e n A T he hd
  change Relaxed n k A e T at hd
  by_contra! ht
  exact hx.not_ge (hd.total_peak_square (ρ := ρ) (e := l - 1) (by omega) ht (by omega)).2

variable (p : b.PriceRange k s l u) (r : ResourceCost R w) (hw : 0 < w)
include p r

theorem feasible : b.Feasible k (w * s) R u :=
  ⟨_, _, _, p.direct, by rw [Nat.add_sub_cancel_left]; exact r.same _⟩

include hw

theorem prices : b.price k (w * s) R ∈ Set.Icc l u := by
  have hp := p.feasible r
  refine ⟨?_, (price_iff hp).mpr hp⟩
  by_contra! hn
  obtain ⟨_, _, _, hd, hu⟩ := (price_iff hp).mp le_rfl
  have ht := (r.lower _ _ _).trans hu
  exact (p.excluded hn hd.relaxed).not_ge (Nat.le_of_mul_le_mul_left ht hw)

/-- Combine certificates at adjacent caps. Every length and
every positive-weight resource cost are covered. -/
theorem bounds {g : ℕ → ℝ} (q : b.PriceRange k (s - 1) v y) (hs : 0 < s)
    (he : b.budget g k ∈ Set.Ico u v) :
    b.Valid g R w k ∧ b.optimum g R k = w * s ∧
      b.refund g R k ∈ Set.Icc (b.budget g k - u) (b.budget g k - l) ∧
      b.upgrade g R w k ∈ Set.Icc (v - b.budget g k) (y - b.budget g k) := by
  have hf := (price_iff (p.feasible r)).mp ((p.prices r hw).2.trans he.1)
  have hc : b.optimum g R k = w * s := by
    refine hf.cost_le.antisymm ?_
    obtain ⟨_, _, _, hd, ht⟩ := hf.optimal
    have := q.excluded he.2 hd.relaxed
    exact (Nat.mul_le_mul_left w (by omega)).trans ((r.lower _ _ _).trans ht)
  have hu : w * s - w = w * (s - 1) := by rw [Nat.mul_sub, Nat.mul_one]
  have hv : b.Valid g R w k := by
    refine ⟨hf.optimal, hc.symm ▸ Nat.le_mul_of_pos_right _ hs, y, ?_⟩
    rw [hc, hu]
    exact q.feasible r
  refine ⟨hv, hc, ?_⟩
  rw [refund, upgrade, hc, hu]
  have hp := p.prices r hw
  have hq := q.prices r hw
  exact ⟨⟨Nat.sub_le_sub_left hp.2 _, Nat.sub_le_sub_left hp.1 _⟩,
    ⟨Nat.sub_le_sub_right hq.1 _, Nat.sub_le_sub_right hq.2 _⟩⟩

end PriceRange

end PauliReadout.Whole.Charge
