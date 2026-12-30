/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.FourthRoot.Balance

/-!
# Two signed tests of a four-coloring

A test gives zero or negative weight to triangles and charges
single edges to their two distinct endpoints. The first table
compares two rectangles incident to the same class. The second
compares a cut against its complement.
-/

open Finset

namespace Symp.Checks.Corners

/-- Coefficients for the balance inequality. The potential
at each vertex pays for a single edge at that vertex. -/
structure WeightTest where
  edge : Fin 4 → Fin 4 → ℤ
  potential : Fin 4 → ℤ
  symm : ∀ a b, edge a b = edge b a
  bounded : ∀ a b, |edge a b| ≤ 2
  triangle : ∀ a b c, edge a b + edge a c + edge b c ≤ 0
  charge : ∀ a b, edge a b ≤ potential a + potential b

namespace WeightTest

/-- Reward edges from 0 to 1 and penalize those from 0 to
the two remaining classes. Color 3 is never used on single
edges and costs nothing against colors 2 and 3. -/
def difference : WeightTest where
  edge a b :=
    if a = 0 then (if b = 0 then -2 else if b = 1 then 1 else -1)
    else if b = 0 then (if a = 1 then 1 else -1)
    else if a = b ∧ a ≠ 3 then -2 else 0
  potential a := if a = 0 then 0 else if a = 1 then 1 else if a = 2 then -1 else 2
  symm := by decide
  bounded := by decide
  triangle := by decide
  charge := by decide

/-- Reward edges crossing the cut `{0,1} | {2,3}`. -/
def cut : WeightTest where
  edge a b := if (a < 2 ↔ b < 2) then -2 else 1
  potential a := if a < 2 then -1 else 2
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

theorem cost_le (j k : κ) : w.cost f j k ≤ 2 := w.bounded _ _

end WeightTest

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {g : κ → Symp ι F2} {i : ι} {A B C : Finset κ}
  {p : ι} {D T S E : Finset ι}

namespace SitePartition

variable (h : SitePartition g p D T S E) (w : WeightTest) (f : κ → Fin 4)

include h

theorem stars_le : (∑ i ∈ S, score g (w.cost f) i) ≤ 8 * (#S : ℤ) := by
  have hh : (∑ i ∈ S, score g (w.cost f) i) ≤ ∑ _ ∈ S, (8 : ℤ) := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨a, b, c, hn, r⟩ := h.star i hi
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

/-- Price the peak against the endpoint potentials, stars
and exceptional sites. -/
theorem test :
    3 * score g (w.weight f) p ≤
      6 * (∑ j ∈ D.biUnion (active g), w.potential (f j)) +
      3 * (∑ i ∈ S, score g (w.cost f) i) +
      4 * (∑ i ∈ univ.erase p, (excess g i : ℤ)) ^ 2 +
      24 * ∑ i ∈ E, (siteLoad g i : ℤ) := by
  have hh : score g (w.weight f) p ≤
      (∑ i ∈ D, score g (w.weight f) i) + (∑ i ∈ T, score g (w.weight f) i) +
      (∑ i ∈ S, score g (w.cost f) i) + ∑ i ∈ E, score g (w.cost f) i :=
    h.balance _
  have he := h.exceptional (w.cost f) (w.cost_comm f) (w.cost_le f)
  have hd := h.edges_le w f
  have ht := h.triangles_le w f
  omega

end SitePartition

end Symp.Checks.Corners
