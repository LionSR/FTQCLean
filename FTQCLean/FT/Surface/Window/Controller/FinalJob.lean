/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Preparation.FinalFold
import FTQCLean.FT.Surface.Window.Controller.Jobs

/-!
# Charging each reserved preparation at the original rate

A bare square and either growth strip need only the patch charge.
The folded case also accounts for the two outputs of its last gate.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Job

variable {K : ℕ} {Ω A B : Type}

private theorem bare {P X Z : Type} [Fintype P] [DecidableEq P]
    [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (G : Initialization.Patch P X Z) (p : Bool) (b : ℕ)
    (f : Ω → Finset G.Location) (M : Ω → G.Location → Stamp)
    {ρ : G.Location → ℝ} {r : ℝ} (pos : ∀ i, 0 ≤ ρ i)
    (bound : ∀ i, ρ i ≤ Initialization.physical r) (hr : 0 ≤ r) (hu : r ≤ 1) :
    let a := G.test p b f M
    Charges f ρ univ (fun ω => support (G.residual p (G.draw a.path a.mark ω))) r :=
  (G.comparison_charge p b f M pos bound (by positivity) ((fraction hr hu).trans hu)).mono
    Subset.rfl (fun _ => Subset.rfl) (by positivity) (fraction hr hu)

private theorem standard (K : ℕ) (kind : Kind)
    (f : Ω → Finset (kind.prepare (K + 1)).Event)
    (M : Ω → (kind.prepare (K + 1)).Event → Stamp)
    {ρ : (kind.prepare (K + 1)).Event → ℝ} {r : ℝ} (pos : ∀ i, 0 ≤ ρ i)
    (bound : ∀ i, ρ i ≤ Initialization.physical r) (hr : 0 ≤ r) (hu : r ≤ 1) :
    let a := (Kind.supply _ (b := K + 2) (by omega) (area le_rfl le_rfl) kind).test f M
    Charges f ρ univ (fun ω => support ((kind.model (K + 1)).error a.path a.mark ω)) r := by
  rcases kind with ⟨_|_⟩|_
  · exact bare (square (K + 1)) false (K + 2) f M pos bound hr hu
  · exact bare (square (K + 1)) true (K + 2) f M pos bound hr hu
  exact Fold.comparison_charge (K + 2) f M pos bound hr hu

theorem charge (j : Job K A B) (f : Ω → Finset (circuit j).Event)
    (M : Ω → (circuit j).Event → Stamp) {ρ : (circuit j).Event → ℝ} {r : ℝ}
    (pos : ∀ i, 0 ≤ ρ i) (bound : ∀ i, ρ i ≤ Initialization.physical r)
    (hr : 0 ≤ r) (hu : r ≤ 1) :
    let a := (buffered j).test f M
    Charges f ρ univ (fun ω => support ((proof j).error a.path a.mark ω)) r := by
  rcases j with ⟨a, x⟩|⟨c, i, p, _|_⟩
  · exact standard K (purpose x) f M pos bound hr hu
  · exact bare (wide i) p (K + 2) f M pos bound hr hu
  exact bare (tall i) p (K + 2) f M pos bound hr hu

end Job

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
