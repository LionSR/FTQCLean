/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Recipe

/-!
# Preallocated stabilizer resources

A separate physical alphabet and a private tape are reserved for each
role. The draw is independent of the register input. Sampling in advance
has the same meaning as sampling each reserved tape at its use, with
unused tapes summed out. No qubit storage before a role begins is billed.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open Register.Factory
open SurfaceUniversal SurfaceGrowth PatchRegister
open Memory.Extraction (Stamp)
open Bell (pa Mask)
open Relay.Ledger (restrict)

namespace Lots

variable {Ω I : Type} {P : I → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    (C : ∀ i, Recipe (P i))

abbrev Event := Σ i, (C i).Event
abbrev State {I : Type} (P : I → Type) [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)] :=
  ∀ i, Block (P i)

noncomputable instance eqEvent : DecidableEq (Event C) := Classical.decEq _

variable (path : Ω → Finset (Event C)) (L : Ω → Event C → Stamp)

noncomputable def sub (i : I) := restrict (.sigmaMk i) path
def marks (i : I) (ω : Ω) := L ω ∘ Sigma.mk i

variable [Fintype I] [DecidableEq I]

noncomputable def sample (ω : Ω) : Draw (State P) :=
  together fun i => (C i).run (sub C path i) (marks C L i) ω

variable (D : ∀ i, (C i).Model)

noncomputable def frames (ω : Ω) (i : I) :=
  (D i).error (sub C path i) (marks C L i) ω

def Lands (ω : Ω) (v : State P) :=
  ∀ i, Scanned.Phase (v i).ket (pa (frames C path L D ω i) *ᵥ (D i).goal)

theorem sound (ω : Ω) : (sample C path L ω).Ensures (Lands C path L D ω) :=
  protected_tapes (D := fun i => (C i).run (sub C path i) (marks C L i) ω)
    (Q := fun i v => Scanned.Phase v.ket (pa (frames C path L D ω i) *ᵥ (D i).goal))
    fun i => (D i).sound _ _ _

noncomputable def residuals (ω : Ω) := univ.sigma fun i => support (frames C path L D ω i)

omit [DecidableEq I] in
theorem paid {ρ : Event C → ℝ} {r : ℝ}
    (pos : ∀ i, 0 ≤ ρ i) (bound : ∀ i, ρ i ≤ physical r) (hr : 0 ≤ r) (hu : r ≤ 1) :
    Charges path ρ univ (residuals C path L D) r := by
  refine Charges.parallel (fun i ω => support (frames C path L D ω i)) pos ?_
  intro i
  exact (D i).cost (sub C path i) (marks C L i) (fun _ => pos _) (fun _ => bound _) hr hu

omit [DecidableEq I] in
theorem volume {M : ℕ} (bound : ∀ i, Fintype.card (C i).Event ≤ M) :
    Fintype.card (Event C) ≤ Fintype.card I * M := by
  rw [Fintype.card_sigma, ← card_univ, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun i _ => bound i

end Lots

end LatticeSurgery.Seam.Parallel.Initialization
