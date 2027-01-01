/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Syndrome.Branch
import FTQCLean.FT.Counting.LatticeSurgery.WitnessedSpread

/-!
# A physical local-stochastic draw drives the effective ledger

At most 357 physical addresses can influence each effective slot and one
address influences at most seventeen slots. This is a fixed support bound.
The physical path can correlate locations across time, bases, factory arms
and instructions. Neither conditioning on a private tape nor independence
of the two output Paulis is used.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

instance : DecidableEq Pulse := inferInstanceAs (DecidableEq (Unit ⊕ Color ⊕ Unit))
instance : DecidableEq Beat := inferInstanceAs (DecidableEq (Unit ⊕ Pulse ⊕ Pulse))

namespace Plan

variable {V Ω : Type} [Fintype V] [DecidableEq V]

def sources (A : Plan V) (v : V) : Finset (V × Beat) := A.pool v ×ˢ univ

omit [Fintype V] [DecidableEq V] in
theorem size_sources (A : Plan V) (v : V) : #(A.sources v) ≤ 357 := by
  rw [sources, card_product, card_univ, beat_count]
  exact Nat.mul_le_mul_right 21 (A.size v)

theorem fan (A : Plan V) (l : V × Beat) : #{v | l ∈ A.sources v} ≤ 17 := by
  apply le_trans _ (A.size l.1)
  apply card_le_card
  intro v hv
  exact A.symm (mem_product.mp (mem_filter.mp hv).2).1

variable (A : Plan V) (path : Ω → Finset (V × Beat)) (labels : Ω → V → Beat → Stamp)

def draw (ω : Ω) (v : V) (t : Beat) : Stamp :=
  if (v, t) ∈ path ω then labels ω v t else 0

/-- The distinguished single slot is also retained for unexpanded operations.
This conservative cover can include a zero mark. -/
def effective (ω : Ω) : Finset V :=
  univ.filter fun v => (v, single) ∈ path ω ∨ A.values (draw path labels ω) v ≠ 0

theorem hit (ω : Ω) (v : V) (h : v ∈ A.effective path labels ω) :
    ∃ l ∈ A.sources v, l ∈ path ω := by
  rcases (mem_filter.mp h).2 with a|a
  · exact ⟨(v, single), mem_product.mpr ⟨A.center v, mem_univ _⟩, a⟩
  · by_contra k
    apply a
    apply A.vanishes
    intro w hw t
    exact ite_eq_right (fun e => k ⟨(w, t), mem_product.mpr ⟨hw, mem_univ _⟩, e⟩)

omit [Fintype V] [DecidableEq V] in
theorem cost {p : V × Beat → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hp : ∀ l, p l ≤ q ^ 17 / 357) (v : V) :
    ∑ l ∈ A.sources v, p l ≤ q ^ 17 := by
  calc
    _ ≤ ∑ _l ∈ A.sources v, q ^ 17 / 357 := sum_le_sum fun l _ => hp l
    _ = (#(A.sources v) : ℝ) * (q ^ 17 / 357) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 357 * (q ^ 17 / 357) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast A.size_sources v) (by positivity)
    _ = _ := by ring

variable [Fintype Ω]

private theorem total {U : Type} [Fintype U] [DecidableEq U] (F : Ω → Finset U) (μ : Ω → ℝ) :
    ∑ s, fiberWeight F μ s = ∑ ω, μ ω := by
  simpa using sum_fiberWeight_filter F μ (fun _ => True)

theorem stochastic {μ : Ω → ℝ} {p : V × Beat → ℝ} {q : ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (noise : IsLocalStochastic (fiberWeight path μ) p)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hp : ∀ l, p l ≤ q ^ 17 / 357) :
    IsLocalStochastic (fiberWeight (A.effective path labels) μ) (fun _ => q) where
  nonneg _ := sum_nonneg fun ω _ => hμ ω
  sum_eq_one := by rw [total, ← total path, noise.sum_eq_one]
  sum_superset_le S := by
    have h : Witnessed (A.effective path labels) (fun _ => q) S
        (fun ω => S ⊆ A.effective path labels ω) (q ^ S.card) := by
      refine ⟨{S}, ?_, fun ω h => ⟨S, mem_singleton_self _, h⟩, ?_⟩
      · intro U hu
        exact (mem_singleton.mp hu).subset
      · simp [BadFamily.enumerator]
    have w := Witnessed.ofSpread A.sources (A.hit path labels) A.fan noise.rate_nonneg
      hq hq1 (A.cost hq hp) h
    rw [sum_fiberWeight_filter, prod_const]
    exact Witnessed.prob_le hμ noise w

end Plan

end LatticeSurgery.Seam.Parallel.Memory.Extraction
