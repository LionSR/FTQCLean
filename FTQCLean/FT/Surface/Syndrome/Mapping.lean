/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Syndrome.Reservation
import FTQCLean.FT.Surface.Syndrome.Wiring

/-!
# Move a physical fault distribution into the accounting table

Events retain their full joint law under the fixed injection. A request
containing a padding coordinate has probability zero. For an actual
subset the probability bound is unchanged.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

namespace Reservation

variable {Ω V : Type} (A : Reservation V)

noncomputable def expand (x : A.Event → Stamp) (v : V) (t : Beat) :=
  Function.extend A.place x 0 (v, t)

theorem expand_at (x : A.Event → Stamp) (e : A.Event) :
    A.expand x (A.place e).1 (A.place e).2 = x e := A.place.injective.extend_apply _ _ _

def path (f : Ω → Finset A.Event) (ω : Ω) := (f ω).map A.place

theorem occurs [DecidableEq V] [DecidableEq A.Event] (f : Ω → Finset A.Event)
    (x : Ω → A.Event → Stamp) (ω : Ω) (e : A.Event) :
    Plan.draw (A.path f) (fun w => A.expand (x w)) ω (A.place e).1 (A.place e).2 =
      if e ∈ f ω then x ω e else 0 := by
  rw [Plan.draw, expand_at]
  simp [path]

variable [Fintype Ω] [Fintype V] [DecidableEq V] [DecidableEq A.Event]

theorem stochastic (f : Ω → Finset A.Event) {μ : Ω → ℝ} {p : A.Event → ℝ} {q : ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (noise : IsLocalStochastic (fiberWeight f μ) p)
    (hq : 0 ≤ q) (hp : ∀ e, p e ≤ q) :
    IsLocalStochastic (fiberWeight (A.path f) μ) (fun _ => q) where
  nonneg _ := sum_nonneg fun ω _ => hμ ω
  sum_eq_one := by
    have a := sum_fiberWeight_filter (A.path f) μ (fun _ => True)
    have b := sum_fiberWeight_filter f μ (fun _ => True)
    have h₁ : ∑ S, fiberWeight (A.path f) μ S = ∑ ω, μ ω := by simpa using a
    have h₂ : ∑ S, fiberWeight f μ S = ∑ ω, μ ω := by simpa using b
    exact h₁.trans (h₂.symm.trans noise.sum_eq_one)
  sum_superset_le S := by
    rw [sum_fiberWeight_filter]
    by_cases h : ∃ U : Finset A.Event, S = U.map A.place
    · obtain ⟨U, rfl⟩ := h
      have b := noise.sum_superset_le U
      rw [sum_fiberWeight_filter] at b
      simp only [path, map_subset_map, prod_const, card_map]
      refine b.trans ?_
      rw [← prod_const]
      exact prod_le_prod₀ (fun i _ => noise.rate_nonneg i) (fun i _ => hp i)
    · have e : ∀ ω, ¬ S ⊆ A.path f ω := by
        intro ω k
        obtain ⟨U, _, rfl⟩ := subset_map_iff.mp k
        exact h ⟨U, rfl⟩
      simpa [e] using pow_nonneg hq S.card

end Reservation

end LatticeSurgery.Seam.Parallel.Memory.Extraction
