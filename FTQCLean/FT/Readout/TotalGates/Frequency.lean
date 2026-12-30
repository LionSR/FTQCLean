/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Strip

/-!
# The distribution of whole-unit savings at the critical exponent

At surcharge `c k^(1/4)` above the leading terms, the fraction
of payloads where a saving of `ρ ≥ 1` is possible tends to

`min 1 (max 0 ((9c²-56-42ρ)/126))`.

The limit is unchanged between the two extreme decisions
`Joint` and `Possible`. Their common step sizes give the
frequency of an exact simultaneous optimum for both budgets.
-/

open Real Finset Filter Asymptotics Topology

namespace PauliReadout.Critical

variable {c : ℝ} {ρ N : ℕ} {P Q : ℕ → Prop}

/-- The radius and the threshold are explicit. -/
theorem fraction_bound (hc : 0 ≤ c) (hρ : 1 ≤ ρ)
    (lo : ∀ k, Joint c ρ k → P k) (hi : ∀ k, P k → Possible c ρ k) (hn : 1 ≤ N) :
    |fraction P N - share c ρ| ≤
      (((max 172000 (65536 + 5500 * ρ) : ℕ) : ℝ) ^ 2 + 1) / N +
        3 / √(N : ℝ) + radius c ρ * (N : ℝ) ^ (-7 / 32 : ℝ) :=
  Prefix.fraction_bound hn (share_nonneg _ _) (share_le _ _) (radius_nonneg hc _)
    (fun _ => strip hc hρ lo hi hn)

theorem rate (hc : 0 ≤ c) (hρ : 1 ≤ ρ)
    (lo : ∀ k, Joint c ρ k → P k) (hi : ∀ k, P k → Possible c ρ k) :
    (fun N => fraction P N - share c ρ) =O[atTop] (fun N : ℕ => (N : ℝ) ^ (-7 / 32 : ℝ)) :=
  Prefix.rate (M := max 172000 (65536 + 5500 * ρ)) (share_nonneg _ _) (share_le _ _)
    (radius_nonneg hc ρ) (fun _ hn _ => strip hc hρ lo hi hn)

theorem density (hc : 0 ≤ c) (hρ : 1 ≤ ρ)
    (lo : ∀ k, Joint c ρ k → P k) (hi : ∀ k, P k → Possible c ρ k) :
    Tendsto (fraction P) atTop (𝓝 (share c ρ)) :=
  Prefix.density_of_rate (rate hc hρ lo hi)

theorem Joint.density (hc : 0 ≤ c) (hρ : 1 ≤ ρ) :
    Tendsto (fraction (Joint c ρ)) atTop (𝓝 (share c ρ)) :=
  Critical.density hc hρ (fun _ => id) (fun _ => Joint.possible)

theorem Possible.density (hc : 0 ≤ c) (hρ : 1 ≤ ρ) :
    Tendsto (fraction (Possible c ρ)) atTop (𝓝 (share c ρ)) :=
  Critical.density hc hρ (fun _ => Joint.possible) (fun _ => id)

theorem fraction_or (h : ∀ k, P k → ¬ Q k) (N : ℕ) :
    fraction (fun k => P k ∨ Q k) N = fraction P N + fraction Q N := by
  classical
  have hd : Disjoint ((range N).filter P) ((range N).filter Q) := by
    refine disjoint_left.mpr fun k hp hq => ?_
    exact h k (mem_filter.mp hp).2 (mem_filter.mp hq).2
  unfold fraction
  simp only [Nat.count_eq_card_filter_range]
  rw [← add_div, ← Nat.cast_add, ← card_union_of_disjoint hd]
  congr 3
  ext k
  simp only [mem_filter, mem_union, and_or_left]

/-- Fraction where the same integer saving is optimal under
both budgets, even against relaxed competitors. -/
noncomputable def mass (c : ℝ) (ρ : ℕ) := share c ρ - share c (ρ + 1)

theorem ExactSaving.rate (hc : 0 ≤ c) (hρ : 1 ≤ ρ) :
    (fun N => fraction (ExactSaving c ρ) N - mass c ρ) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (-7 / 32 : ℝ)) := by
  let P := fun k => ExactSaving c ρ k ∨ Possible c (ρ + 1) k
  have hl (k) : Joint c ρ k → P k := by
    intro h
    by_cases hp : Possible c (ρ + 1) k
    · exact Or.inr hp
    exact Or.inl ⟨h, hp⟩
  have hu (k) : P k → Possible c ρ k :=
    fun h => h.elim (fun he => he.1.possible) (fun hp => hp.mono (Nat.le_succ _))
  have ha := Critical.rate hc hρ hl hu
  have hb := Critical.rate hc (Nat.le.step hρ) (P := Possible c (ρ + 1))
    (fun _ => Joint.possible) (fun _ => id)
  apply (ha.sub hb).congr' _ EventuallyEq.rfl
  refine Eventually.of_forall fun N => ?_
  have he : fraction P N = fraction (ExactSaving c ρ) N + fraction (Possible c (ρ + 1)) N :=
    fraction_or (fun _ h => h.2) _
  simp only [he, mass]
  ring

theorem ExactSaving.density (hc : 0 ≤ c) (hρ : 1 ≤ ρ) :
    Tendsto (fraction (ExactSaving c ρ)) atTop (𝓝 (mass c ρ)) :=
  Prefix.density_of_rate (ExactSaving.rate hc hρ)

end PauliReadout.Critical
