/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Mix

/-!
# A single physical draw for the complete supply reservation

Each preparation uses its own circuit and alphabet. The residuals
are functions of the physical draw alone. The terminal preparation
marks used in the comparison are never sampled independently.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Scanned.Wiring (Used Admitted)
open Bell (Contact Pulse)

namespace Route

variable {K : ℕ} {Ω A B : Type} [Fintype A] [Fintype B]
    (path : Ω → Finset (Space K A B)) (L : Ω → Space K A B → Stamp)

noncomputable def residual (ω : Ω) : Errors K A B :=
  Lots.frames Job.circuit (fresh path) (freshMarks L) Job.proof ω

noncomputable def mixed (ω : Ω) := addPath (residual path L ω) (base path ω)

noncomputable def stamps (ω : Ω) (x : Address K A B) : Stamp :=
  if x ∈ base path ω then baseLabels L ω x else 0

noncomputable def labels (ω : Ω) := adjusted (residual path L ω) (stamps path L ω)

theorem admitted : Admitted (mixed path L) := by
  intro ω x h
  rcases mem_union.mp h with he|he
  · obtain ⟨i, _, rfl⟩ := mem_map.mp he
    exact keep_used i
  obtain ⟨i, _, rfl⟩ := mem_map.mp he
  exact used i

noncomputable def joint (ω : Ω) :=
  (direct path ω).disjSum (defects (residual path L ω))

noncomputable def graph (K : ℕ) (A B : Type) :
    Contact (Existing K A B ⊕ Point K A B) (Address K A B) 2 1 :=
  (Contact.wire (.refl _) keep).beside (Contact.wire (.refl _) wire)

theorem cover (ω : Ω) :
    mixed path L ω ⊆ (graph K A B).reached (joint path L) ω := by
  intro x hx
  rcases mem_union.mp hx with h|h
  · obtain ⟨i, hi, rfl⟩ := mem_map.mp h
    exact Contact.sees _ _ (inl_mem_disjSum.mpr hi) ⟨i, rfl, rfl⟩
  obtain ⟨i, hi, rfl⟩ := mem_map.mp h
  exact Contact.sees _ _ (inr_mem_disjSum.mpr hi) ⟨i, rfl, rfl⟩

theorem charges {ρ : Space K A B → ℝ} {r : ℝ}
    (pos : ∀ i, 0 ≤ ρ i) (bound : ∀ i, ρ i ≤ Initialization.physical r) (hr : 0 ≤ r) (hu : r ≤ 1) :
    Charges path ρ univ (joint path L) r := by
  refine Charges.sum pos (Charges.direct _ _ (fun i => pos _) ?_) ?_
  · exact fun _ => (bound _).trans (physical_le hr hu)
  exact Lots.paid _ _ _ _ (fun i => pos _) (fun i => bound _) hr hu

theorem transfer {ρ : Space K A B → ℝ} {r b : ℝ} {E : Ω → Prop}
    (pos : ∀ i, 0 ≤ ρ i) (bound : ∀ i, ρ i ≤ Initialization.physical (r / 2))
    (hr : 0 ≤ r) (hu : r ≤ 1)
    (w : Witnessed (mixed path L) (fun _ => r) univ E b) :
    Witnessed path ρ univ E b :=
  (charges path L pos bound (by positivity) (by linarith)).transfer pos
    ((graph K A B).transfer _ (ρ := fun _ => r / 2) (fun _ => by positivity) hr hu
      (fun _ => by simp)
      (cover path L) w)

section Sampling

noncomputable instance eqJob (K : ℕ) (A B : Type) : DecidableEq (Job K A B) :=
  Classical.decEq _

noncomputable def sample (ω : Ω) : Draw (Inputs K A B) :=
  Lots.sample Job.circuit (fresh path) (freshMarks L) ω

def Lands (ω : Ω) (v : Inputs K A B) :=
  Lots.Lands Job.circuit (fresh path) (freshMarks L) Job.proof ω v

theorem lands (ω : Ω) : (sample path L ω).Ensures (Lands path L ω) :=
  Lots.sound _ _ _ _ _

end Sampling

end Route

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
