/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Preparation.Bridge

/-!
# Fault tests for a buffered supply

A comparison test is a function of the global physical draw alone.
One charge pays for the comparison path, and a separate charge
pays for the event where the comparison is inadequate. These are
proof inputs to the witness calculation only.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

open Register.Factory
open Register.Factory.Sweep.Latency.Concurrent.Live (q)
open Relay.Ledger (restrict)
open Bell (pa Mask)
open Memory.Extraction (Stamp)

namespace Buffer

noncomputable def limit (r : ℝ) := min (rate r) ((t ^ 3) ^ 17 / 357)

theorem limit_pos {r : ℝ} (h : 0 < r) : 0 < limit r :=
  lt_min (rate_pos h) (by have := positive; positivity)

theorem limit_le {r : ℝ} (h : 0 ≤ r) (u : r ≤ 1) : limit r ≤ r :=
  (min_le_left ..).trans (rate_le h u)

structure Test (Ω I : Type) where
  path : Ω → Finset I
  mark : Ω → I → Stamp
  fails : Ω → Prop

namespace Test

variable {Ω I J : Type} [Fintype I]

structure Paid (D : Test Ω I) (d : ℕ) (path : Ω → Finset I) (ρ : I → ℝ) (r : ℝ) : Prop where
  images : Charges path ρ univ D.path r
  failure : Witnessed path ρ univ D.fails (Register.cost q d)

variable [Fintype J] [DecidableEq (I ⊕ J)] (D : Test Ω I) (f : Ω → Finset (I ⊕ J))
  (M : Ω → I ⊕ J → Stamp)

noncomputable def beside : Test Ω (I ⊕ J) where
  path ω := (D.path ω).disjSum (restrict (Layout.right _ _) f ω)
  mark ω := Sum.elim (D.mark ω) (M ω ∘ Sum.inr)
  fails := D.fails

omit [Fintype I] in
theorem present (ω : Ω) (j : J) : Sum.inr j ∈ (D.beside f M).path ω ↔ Sum.inr j ∈ f ω := by
  rw [beside, inr_mem_disjSum, Relay.Ledger.mem_restrict]
  rfl

theorem earlier : restrict (Layout.left _ _) (D.beside f M).path = D.path := by
  funext ω
  ext i
  rw [Relay.Ledger.mem_restrict]
  exact inl_mem_disjSum

theorem beside_paid {d : ℕ} {ρ : I ⊕ J → ℝ} {r : ℝ}
    (pos : ∀ i, 0 ≤ ρ i) (bound : ∀ i, ρ i ≤ limit r) (hr : 0 ≤ r) (hu : r ≤ 1)
    (h : D.Paid d (restrict (Layout.left _ _) f) (ρ ∘ Sum.inl) r) :
    (D.beside f M).Paid d f ρ r := by
  refine ⟨Charges.sum pos h.images
    (Charges.direct _ _ (fun i => pos _) (fun i => (bound _).trans (limit_le hr hu))), ?_⟩
  exact (Relay.Ledger.lift (Layout.left I J) h.failure).mono (subset_univ _)
    (fun _ e => e) le_rfl

end Test

end Buffer

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (plus : Bool) (b : ℕ)
variable {Ω : Type} (path : Ω → Finset B.Location) (M : Ω → B.Location → Stamp)

noncomputable def test : Buffer.Test Ω B.Location :=
  ⟨B.comparison ∘ B.proxy plus b path M, B.label ∘ B.proxy plus b path M, B.fails plus b path M⟩

theorem paid {r : ℝ} {ρ : B.Location → ℝ} (pos : ∀ i, 0 ≤ ρ i)
    (bound : ∀ i, ρ i ≤ Buffer.limit r) (hr : 0 ≤ r) (hu : r ≤ 1)
    (hb : 1 ≤ b) (size : Fintype.card P + 1 ≤ 3 * b ^ 2) :
    (B.test plus b path M).Paid b path ρ r :=
  ⟨(B.proxy_paid plus b path M pos (fun i => (bound i).trans (min_le_left ..)) hr hu).embed
      hr B.outputSlot,
    B.failure_paid plus b path M pos (fun i => (bound i).trans (min_le_right ..)) hb size⟩

theorem compared (ω : Ω) (h : ¬ (B.test plus b path M).fails ω) :
    let D := B.test plus b path M
    (B.buffered plus b (B.draw path M ω)).Ensures (fun u =>
      Scanned.Phase u.ket (B.displaced plus (B.draw D.path D.mark ω))) :=
  (B.delivered plus b (B.draw path M ω) h).mono fun _ e =>
    chain e (B.comparison_phase plus (B.proxy plus b path M) ω)

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
