/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceTrellisSparsity
import FTQCLean.FT.SurfaceTrellisCompiled

/-!
# The marginal of an actual data preparation

The same Bernoulli draw runs all preparation gates, all recursive
factories and the adaptive register. Take its first-port X mark
on every fault, including two-wire gates. The old sparsity event
is evaluated on the exact physical pulses of the reserved input,
before the alternative classical corrections diverge.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Streaming

namespace Comparison

open Relay.Ledger (mem_restrict)
open ToggleLaw (indicator)
open Relay (RowIndex)

theorem marginal {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (p : ℝ) (e : J ↪ I) (f : Finset J → ℝ) :
    ∑ S, ToggleLaw.weight p S * f (ToggleLaw.restrict e S) =
      ∑ R, ToggleLaw.weight p R * f R := by
  rw [← ToggleLaw.stationary e p (fun S => f (ToggleLaw.restrict e S))]
  simp only [ToggleLaw.refresh, ToggleLaw.read_back, ← sum_mul, ToggleLaw.weight,
    sum_faultWeight, one_mul]

theorem at_slot {I J : Type} [Fintype J] [DecidableEq I] (e : J ↪ I)
    (S : Finset I) (j : J) : e j ∈ S ↔ j ∈ ToggleLaw.restrict e S := by
  simp [ToggleLaw.restrict]

variable {K r n k : ℕ} (i : RowIndex K r n k)

abbrev Draws (K r n k : ℕ) := Finset (Location K r n k)
abbrev label (K r n k : ℕ) : FaultLabels (Draws K r n k) K r n k :=
  fun _ _ => Initialization.Patch.pulse

def slot : (square (K + 1)).Location ↪ Location K r n k where
  toFun e := .inr ⟨Basis.site i, e⟩
  inj' := by
    intro a b h
    exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2

theorem underlying (S : Draws K r n k) :
    Basis.pulses id (Timed.fuse (label K r n k)) S i =
    Initialization.Patch.Column.noise (square (K + 1)) (ToggleLaw.restrict (slot i) S) := by
  have path : Lots.sub Job.circuit (Route.fresh (id : Draws K r n k → _)) (Basis.site i) =
      ToggleLaw.restrict (slot i) := by
    funext U
    ext e
    simp only [Lots.sub, Route.fresh, mem_restrict, id_eq]
    exact at_slot (slot i) U e
  unfold Basis.pulses
  rw [path]
  rfl

noncomputable def passes (b : ℕ) (p : ℝ) :=
  ∑ S : Draws K r n k, faultWeight (fun _ => p) S *
    indicator (¬(square (K + 1)).overflow false b
      (Basis.pulses id (Timed.fuse (label K r n k)) S i))

theorem passes_eq (b : ℕ) (p : ℝ) : passes i b p = (square (K + 1)).sparseMass false b p := by
  unfold passes
  simp_rw [underlying]
  exact marginal p (slot i) (fun s => indicator (¬(square (K + 1)).overflow false b
    (Initialization.Patch.Column.noise (square (K + 1)) s)))

end Comparison

end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
