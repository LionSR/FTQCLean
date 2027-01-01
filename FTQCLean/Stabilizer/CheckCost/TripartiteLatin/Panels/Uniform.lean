/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Concentrated
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Parity
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Increments
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Tariff

/-!
# A shared panel at every sufficiently large payload

The large panel absorbs the leading terms of both constraints.
Two exact corrections then fit on the same alphabet and clock.
Their combined cost is at most `24⌊√⌊√b⌋⌋+94`, of eighth-root
order in the logical payload.
-/

namespace Symp.Checks.TripartiteLatin

variable {k b x l w z m c g d : ℕ}

namespace Allocation

variable (h : Allocation k b x l w z m c g d)
include h

private theorem corrections {n : ℕ} (hn : n ≤ g) :
    6 * (d / 2).sqrt + 20 + (3 * n.sqrt + 6 * (2 * n.sqrt).sqrt + 59) ≤
      24 * b.sqrt.sqrt + 94 := by
  obtain ⟨_, hp, _, _⟩ := h.scale
  have hx := h.width
  have h₁ := h.leftover
  have h₂ := h.remaining
  have hu := Nat.lt_succ_sqrt' b.sqrt
  have hl : (d / 2).sqrt < 2 * b.sqrt.sqrt + 2 := by
    apply Nat.sqrt_lt'.mpr
    have ht : d / 2 ≤ 2 * b.sqrt + 257 := by omega
    nlinarith only [hu, ht, hp]
  have hs : n.sqrt < 2 * b.sqrt.sqrt + 4 := by
    apply Nat.sqrt_lt'.mpr
    have ht : n ≤ 4 * b.sqrt + 53 := by omega
    nlinarith only [hu, ht, hp]
  have hh : (2 * n.sqrt).sqrt < b.sqrt.sqrt + 1 := Nat.sqrt_lt'.mpr (by nlinarith)
  omega

theorem fill :
    ∃ a j r, Component a 0 d j r a ∧ 1 + j + r = g ∧ a ≤ 24 * b.sqrt.sqrt + 94 ∧
      j ≤ 3 + a := by
  obtain ⟨h₁, j, r, f, ha, hj, hr⟩ := Component.correct h.space
  have hg := h.reserve
  let n := g - 1 - j - r
  obtain ⟨h₂, ⟨i, s, t, hi, hs⟩, hb⟩ := Increment.cover (m := n) (by unfold n; omega)
  have := h.corrections (n := n) (by unfold n; omega)
  refine ⟨_, _, _, f.add t, ?_, by omega, by omega⟩
  unfold n at hi
  omega

theorem panel :
    Component (2 * (z + c) + 1) x (x * (m + 2 * c + 1))
      1 (2 * x * z) (2 * x + 2 * (z + c) + 1) := by
  have hx := h.even
  have hl := h.size
  rw [hx, show 2 * (2 * l) = 4 * l by omega]
  exact Component.bulk (by omega) h.shifts

theorem design : Design k b (price k b) := by
  obtain ⟨a, j, r, f, hg, ha, hj⟩ := h.fill
  have hp := h.cost
  have he := h.tariff_bound
  obtain ⟨hu, _, hm, hb⟩ := h.scale
  have hw := h.lists
  have hd := h.count
  have hk := h.payload
  unfold price
  apply (h.panel.add f).design
  all_goals omega

end Allocation

/-- The panel fills the payload exactly. No extra rows are
needed for the residue or for the two-qubit clock. -/
theorem Range.design (h : Range k b) : Design k b (price k b) := by
  obtain ⟨_, _, _, a⟩ := h.round
  obtain ⟨_, _, _, _, _, f⟩ := a.allocate
  exact f.design

end Symp.Checks.TripartiteLatin
