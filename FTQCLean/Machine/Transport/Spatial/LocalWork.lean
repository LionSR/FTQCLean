/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Spatial.TileCuts

/-!
# Partitions controlled by local outgoing work

A positive linear functional evaluates the total weight of any
link statistic. We will apply it to a finite network in which a CZ
has weight one and a flying qubit has its survival probability.
-/

open Finset

namespace AtomArray.Transport

/-- Length charged to the site at which a directed link starts. -/
def fromRegion (U : Finset Point) (e : Link) : ℕ := if e.1 ∈ U then length e else 0

private theorem shifted_incidence (U : Finset Point) {L : ℕ} (hL : 0 < L) (e : Link) :
    (∑ s ∈ range L ×ˢ range L, incidences (tileParts U L s) e) ≤
      L ^ 2 * crosses U e + 2 * L * fromRegion U e := by
  refine (sum_le_sum fun s _ => tileParts_incidence U L s e).trans ?_
  rw [sum_add_distrib, sum_const, card_product, card_range, smul_eq_mul,
    ← mul_sum, sum_separated hL, ← pow_two]
  refine Nat.add_le_add_left ?_ _
  by_cases hi : e.1 ∈ U
  · rw [ite_eq_left hi, fromRegion, ite_eq_left hi, mul_assoc]
    exact Nat.mul_le_mul_left _ ((separated_le L e).trans
      (Nat.mul_le_mul_left _ (min_le_right ..)))
  simp [hi, fromRegion]

/-- Total mass of link statistics, including multiplicity. -/
abbrev LinkMeasure := (Link → ℝ) →ₗ[ℝ] ℝ

namespace LinkMeasure

variable (μ : LinkMeasure) {U : Finset Point} {L : ℕ}

/-- Integral of a natural-valued link statistic. -/
noncomputable def cost (z : Link → ℕ) : ℝ := μ (fun e => (z e : ℝ))

/-- Boundary price of a finite region. -/
noncomputable def boundary (U : Finset Point) : ℝ := μ.cost (crosses U)

/-- Weighted length at the sources in a region. -/
noncomputable def outgoing (U : Finset Point) : ℝ := μ.cost (fromRegion U)

theorem incidence_cost (P : Finpartition U) :
    μ.cost (incidences P) = ∑ V ∈ P.parts, μ.boundary V := by
  unfold boundary cost
  rw [← map_sum]
  congr 1
  ext e
  simp [incidences]

variable {μ}

theorem cost_nonneg (hm : Monotone μ) (z : Link → ℕ) : 0 ≤ μ.cost z := by
  rw [cost, ← μ.map_zero]
  exact hm (fun _ => Nat.cast_nonneg _)

theorem outgoing_le (hm : Monotone μ) (U : Finset Point) : μ.outgoing U ≤ μ.cost length := by
  apply hm
  intro e
  exact Nat.cast_le.mpr (by simp [fromRegion]; split <;> omega)

private theorem shifted_cost (hm : Monotone μ) (hL : 0 < L) (U : Finset Point) :
    (∑ s ∈ range L ×ˢ range L, μ.cost (incidences (tileParts U L s))) ≤
      (L : ℝ) ^ 2 * μ.boundary U + (2 * L) * μ.outgoing U := by
  unfold boundary outgoing cost
  rw [← map_sum, ← smul_eq_mul, ← smul_eq_mul (2 * (L : ℝ)), ← map_smul, ← map_smul,
    ← map_add]
  apply hm
  intro e
  rw [Finset.sum_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact_mod_cast shifted_incidence U hL e

/-- The shift can be chosen within the specified tile family, retaining
the diameter bound as well as controlling total crossing cost. -/
theorem split_grid (hm : Monotone μ) (hL : 0 < L) (U : Finset Point) :
    ∃ s, L * (∑ V ∈ (tileParts U L s).parts, μ.boundary V) ≤
      L * μ.boundary U + 2 * μ.outgoing U := by
  let T := range L ×ˢ range L
  have ht : T.Nonempty := (nonempty_range_iff.mpr hL.ne').product (nonempty_range_iff.mpr hL.ne')
  have hs : (∑ s ∈ T, (L : ℝ) * μ.cost (incidences (tileParts U L s))) ≤
      ∑ _s ∈ T, (L * μ.boundary U + 2 * μ.outgoing U) := by
    rw [← mul_sum, sum_const, nsmul_eq_mul, show T.card = L ^ 2 by simp [T, pow_two],
      Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_left (shifted_cost hm hL U) (Nat.cast_nonneg _)).trans_eq (by ring)
  obtain ⟨s, _, h⟩ := exists_le_of_sum_le ht hs
  exact ⟨s, by rwa [← incidence_cost]⟩

/-- For some shift the increase in crossing price is at most twice
the local work divided by the tile side. This also works for a region
that is sparse, disconnected, or has a large outer boundary. -/
theorem split (hm : Monotone μ) (hL : 0 < L) (U : Finset Point) :
    ∃ P : Finpartition U, (∀ V ∈ P.parts, V.card ≤ L ^ 2) ∧
      L * (∑ V ∈ P.parts, μ.boundary V) ≤ L * μ.boundary U + 2 * μ.outgoing U := by
  obtain ⟨s, h⟩ := split_grid hm hL U
  exact ⟨tileParts U L s, fun _ hV => tileParts_card hL s hV, h⟩

end LinkMeasure

end AtomArray.Transport
