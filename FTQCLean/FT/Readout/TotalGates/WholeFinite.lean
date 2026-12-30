/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Whole

/-!
# Finite intervals of gate budgets with no change in any optimum

One panel and the exclusion at the next cap suffice to certify
a whole interval. The price of the register shifts the interval
by `3k + s` at cap `s`. No asymptotic assumptions are needed.
-/

open StabCode.Work StabCode.Work.Whole Symp.Checks.TripartiteLatin

namespace PauliReadout.Whole

open Cubic

/-- All budgets in the two indicated intervals give the same optimum. -/
structure Plateau (k s l u : ℕ) : Prop where
  nonempty : l ≤ u
  premium : ∀ {e}, e ∈ Set.Icc l u → Bracket k (fun n => n + 2 * k + e) s s
  total : ∀ {G}, G ∈ Set.Icc (3 * k + s + l) (3 * k + s + u) → Bracket k (fun _ => G) s s

namespace Plateau

variable {k s l u e G ρ : ℕ}

theorem of_panel (hs : s = 3 * k.sqrt + 1 - ρ) (hr : 1 ≤ ρ)
    (hl : panelPrice k ρ ≤ l) (hu : GateStep k ρ u) (hle : l ≤ u) :
    Plateau k s l u := by
  have hk := hu.room
  subst s
  have hd := Direct.panel hr (k := k) (A := 3 * k.sqrt + 1 - ρ) (by omega) le_rfl (by omega)
  refine ⟨hle, ?_, ?_⟩
  · intro e he
    have hu' : GateStep k ρ e :=
      ⟨hk, by have := hu.strict; have := he.2; omega⟩
    exact ⟨hd.mono le_rfl le_rfl (Nat.add_le_add_left (hl.trans he.1) _) le_rfl,
      fun h => hu'.premium_floor rfl h⟩
  intro G hG
  exact ⟨hd.mono le_rfl le_rfl (by have := hG.1; omega) le_rfl,
    fun h => hu.total_floor rfl h hG.2⟩

variable (p : Plateau k s l u)
include p

variable {R : ℕ → ℕ → ℕ → ℕ} {w : ℕ}

theorem premium_optimal (he : e ∈ Set.Icc l u) (r : ResourceCost R w) :
    resourceAtPremium k e R = w * s :=
  r.exact_of_match (p.premium he).upper (p.premium he).lower

theorem total_optimal (hg : G ∈ Set.Icc (3 * k + s + l) (3 * k + s + u)) (r : ResourceCost R w) :
    resourceAtGates k G R = w * s :=
  r.total_match (p.total hg).upper (p.total hg).lower

theorem match_of_mem {g : ℕ → ℝ} (hs : roundedCap g 0 k = s)
    (he : premiumBudget g k ∈ Set.Icc l u)
    (hg : totalBudget g k ∈ Set.Icc (3 * k + s + l) (3 * k + s + u)) : Match g k := by
  unfold Match
  rw [hs]
  exact ⟨p.premium he, p.total hg⟩

end Plateau

end PauliReadout.Whole
