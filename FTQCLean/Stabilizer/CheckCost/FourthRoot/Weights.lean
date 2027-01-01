/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Balance

/-!
# Two signed tests of a four-coloring

A test gives zero or negative weight to triangles and charges
single edges to their two distinct endpoints. One test rewards
the two edges of a perfect matching on the colors. The other
rewards all four edges of a two-against-two cut.
-/

open Finset

namespace Symp.Checks.Corners

/-- Coefficients for the balance inequality. The potential
at each vertex pays for a single edge at that vertex. -/
structure WeightTest where
  edge : Fin 4 → Fin 4 → ℤ
  potential : Fin 4 → ℤ
  symm : ∀ a b, edge a b = edge b a
  bounded : ∀ a b, |edge a b| ≤ 4
  triangle : ∀ a b c, edge a b + edge a c + edge b c ≤ 0
  charge : ∀ a b, edge a b ≤ potential a + potential b

namespace WeightTest

/-- Reward the matching `0–1, 2–3`, penalize a loop on
either color fourfold, and charge a unit for the other pairs. -/
def matching : WeightTest where
  edge a b := if a = b then -4 else if (a < 2 ↔ b < 2) then 2 else -1
  potential a := if a < 2 then 1 else if a = 2 then -2 else 4
  symm := by decide
  bounded := by decide
  triangle := by decide
  charge := by decide

/-- Reward edges crossing the cut `{0,1} | {2,3}`. -/
def cut : WeightTest where
  edge a b := if (a < 2 ↔ b < 2) then -4 else 2
  potential a := if a < 2 then -2 else 4
  symm := by decide
  bounded := by decide
  triangle := by decide
  charge := by decide

variable {κ : Type*} (w : WeightTest) (f : κ → Fin 4)

def weight (j k : κ) := w.edge (f j) (f k)

def cost (j k : κ) := |w.weight f j k|

theorem symmetric (j k : κ) : w.weight f j k = w.weight f k j := w.symm _ _

theorem cost_comm (j k : κ) : w.cost f j k = w.cost f k j :=
  congrArg abs (w.symmetric f j k)

theorem cost_le (j k : κ) : w.cost f j k ≤ 4 := w.bounded _ _

end WeightTest

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {g : κ → Symp ι F2} {i : ι} {A B C : Finset κ}
  {p : ι} {D T S E : Finset ι}

namespace SitePartition

variable (h : SitePartition g p D T S E) (w : WeightTest) (f : κ → Fin 4)

include h

theorem stars_le {R : Finset ι} (hr : R ⊆ S) :
    (∑ i ∈ R, score g (w.cost f) i) ≤ 16 * (#R : ℤ) := by
  have hh : (∑ i ∈ R, score g (w.cost f) i) ≤ ∑ _ ∈ R, (16 : ℤ) := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨a, b, c, hn, r⟩ := h.star i (hr hi)
    rw [r.star_score hn (w.cost_comm f)]
    have := w.cost_le f a b
    have := w.cost_le f a c
    omega
  simpa [mul_comm] using hh

theorem edges_le :
    (∑ i ∈ D, score g (w.weight f) i) ≤
      2 * (∑ j ∈ D.biUnion (active g), w.potential (f j)) := by
  rw [sum_biUnion h.endpoints, mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨a, b, r⟩ := h.edge i hi
  obtain ⟨he, hn, _⟩ := r.ends
  rw [r.edge_score (w.symmetric f), he, sum_pair hn]
  exact mul_le_mul_of_nonneg_left (w.charge _ _) (by decide)

theorem triangles_le : (∑ i ∈ T, score g (w.weight f) i) ≤ 0 := by
  refine sum_nonpos fun i hi => ?_
  obtain ⟨a, b, c, r⟩ := h.tri i hi
  rw [r.tri_score (w.symmetric f)]
  exact mul_nonpos_of_nonneg_of_nonpos (by decide) (w.triangle _ _ _)

/-- Price the peak together with a set of stars that introduce
no repeated pairs. Unused stars pay at most 16 apiece. -/
theorem test_on {V : Finset ι} (hv : SimplePairs g (insert p V)) (hu : V ⊆ S) :
    21 * (score g (w.weight f) p + ∑ i ∈ V, score g (w.weight f) i) ≤
      42 * (∑ j ∈ D.biUnion (active g), w.potential (f j)) + 336 * (#(S \ V) : ℤ) +
      2 * (∑ i ∈ univ.erase p, (penalty g i : ℤ)) ^ 2 +
      432 * ∑ i ∈ E, (siteLoad g i : ℤ) := by
  have hc (i) (hi : i ∈ S) : i ∈ insert p V ∨ i ∈ S \ V := by
    by_cases hm : i ∈ V
    · exact Or.inl (mem_insert_of_mem hm)
    exact Or.inr (mem_sdiff.mpr ⟨hi, hm⟩)
  have hp : p ∉ V := fun h' => h.peak.ne (h.star_load (hu h')).symm
  have hh : (∑ i ∈ insert p V, score g (w.weight f) i) ≤
      (∑ i ∈ D, score g (w.weight f) i) + (∑ i ∈ T, score g (w.weight f) i) +
      (∑ i ∈ S \ V, score g (w.cost f) i) + ∑ i ∈ E, score g (w.cost f) i :=
    h.balance_on hv (mem_insert_self _ _) hc _
  rw [sum_insert hp] at hh
  have he := h.exceptional (w.cost f) (w.cost_comm f) (w.cost_le f)
  have hd := h.edges_le w f
  have ht := h.triangles_le w f
  have hs := h.stars_le w f (show S \ V ⊆ S from sdiff_subset)
  omega

theorem test :
    21 * score g (w.weight f) p ≤
      42 * (∑ j ∈ D.biUnion (active g), w.potential (f j)) + 336 * (#S : ℤ) +
      2 * (∑ i ∈ univ.erase p, (penalty g i : ℤ)) ^ 2 +
      432 * ∑ i ∈ E, (siteLoad g i : ℤ) := by
  have hv : SimplePairs g (insert p ∅) := by
    intro i hi r hr _ _ _ _
    simp only [insert_empty_eq, mem_singleton] at hi hr
    exact hi.trans hr.symm
  simpa using h.test_on w f hv (empty_subset _)

end SitePartition

end Symp.Checks.Corners
