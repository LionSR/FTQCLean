/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Frequency
import Mathlib.Algebra.Order.Floor.Div

/-!
# Whole units saved by a resource optimum

For unit price `w > 0`, round the optimum cost up to a
whole number of units. Measure positive savings from `3t+1`.
An infeasible budget has zero savings. In particular, the
infimum of an empty set of costs cannot give a spurious saving.
-/

open StabCode.Work Symp.Checks.TripartiteLatin Filter Asymptotics Topology

namespace PauliReadout.Critical

/-- A saving function lies between joint achievability and
the relaxed obstruction for every positive integer target. -/
structure Savings (c : ℝ) (f : ℕ → ℕ) : Prop where
  joint {ρ k : ℕ} : 1 ≤ ρ → Joint c ρ k → ρ ≤ f k
  possible {ρ k : ℕ} : 1 ≤ ρ → ρ ≤ f k → Possible c ρ k

/-- Whole units of resource budget left at a premium cap. -/
noncomputable def premiumSaving (c : ℝ) (R : ℕ → ℕ → ℕ → ℕ) (w k : ℕ) :=
  let e := powerBudget (1 / 4) c k
  if premium k ≤ e then 3 * k.sqrt + 1 - resourceAtPremium k e R ⌈/⌉ w else 0

/-- Whole units of resource budget left at an absolute gate cap. -/
noncomputable def gateSaving (c : ℝ) (R : ℕ → ℕ → ℕ → ℕ) (w k : ℕ) :=
  let G := powerGates (1 / 4) c k
  if totalWork k ≤ G then 3 * k.sqrt + 1 - resourceAtGates k G R ⌈/⌉ w else 0

variable {c : ℝ} {ρ k w : ℕ} {R : ℕ → ℕ → ℕ → ℕ} {f : ℕ → ℕ}

private theorem threshold {m : ℕ} (hw : 0 < w) (hρ : 1 ≤ ρ) :
    ρ ≤ 3 * k.sqrt + 1 - m ⌈/⌉ w ↔ ρ ≤ 3 * k.sqrt + 1 ∧ m ≤ w * cap ρ k := by
  rw [← ceilDiv_le_iff_le_mul hw, cap]
  omega

theorem premium_savings (c : ℝ) (r : ResourceCost R w) (hw : 0 < w) :
    Savings c (premiumSaving c R w) := by
  constructor
  · rintro ρ k hρ ⟨hr, G, hd, hp, _⟩
    have h := hd.mono le_rfl le_rfl hp le_rfl
    simp only [premiumSaving, ite_eq_left (iff_spare.mp h.work_bound).1]
    exact (threshold hw hρ).mpr ⟨hr, r.upper h⟩
  intro ρ k hρ hs
  dsimp only [premiumSaving] at hs
  split at hs
  next he =>
    obtain ⟨hr, hu⟩ := (threshold hw hρ).mp hs
    obtain ⟨n, A, T, hd, hm⟩ := resourceAtPremium_spec R he
    exact ⟨hr, _, _, _, _, hd.relaxed,
      Nat.le_of_mul_le_mul_left (((r.lower _ _ _).trans_eq hm).trans hu) hw, Or.inl le_rfl⟩
  omega

theorem gate_savings (c : ℝ) (r : ResourceCost R w) (hw : 0 < w) :
    Savings c (gateSaving c R w) := by
  constructor
  · rintro ρ k hρ ⟨hr, G, hd, _, hg⟩
    have h := hd.mono le_rfl le_rfl hg le_rfl
    simp only [gateSaving, ite_eq_left h.work_bound.totalWork_le]
    exact (threshold hw hρ).mpr ⟨hr, r.total_upper h⟩
  intro ρ k hρ hs
  dsimp only [gateSaving] at hs
  split at hs
  next he =>
    obtain ⟨hr, hu⟩ := (threshold hw hρ).mp hs
    obtain ⟨n, A, T, hd, hm⟩ := resourceAtGates_spec R he
    exact ⟨hr, _, _, _, _, hd.relaxed,
      Nat.le_of_mul_le_mul_left (((r.lower _ _ _).trans_eq hm).trans hu) hw, Or.inr le_rfl⟩
  omega

namespace Savings

variable (h : Savings c f)
include h

theorem rate (hc : 0 ≤ c) (hρ : 1 ≤ ρ) :
    (fun N => fraction (fun k => ρ ≤ f k) N - share c ρ) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (-7 / 32 : ℝ)) :=
  Critical.rate hc hρ (fun _ => h.joint hρ) (fun _ => h.possible hρ)

theorem density (hc : 0 ≤ c) (hρ : 1 ≤ ρ) :
    Tendsto (fraction fun k => ρ ≤ f k) atTop (𝓝 (share c ρ)) :=
  Prefix.density_of_rate (h.rate hc hρ)

theorem exact (he : ExactSaving c ρ k) (hρ : 1 ≤ ρ) : f k = ρ :=
  (Nat.le_of_not_gt (fun hx => he.2 (h.possible (Nat.le.step hρ) hx))).antisymm
    (h.joint hρ he.1)

end Savings

end PauliReadout.Critical
