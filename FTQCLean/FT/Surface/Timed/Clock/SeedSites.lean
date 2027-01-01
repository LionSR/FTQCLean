/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Connected

/-!
# One embedding for all raw and growth occurrences

Unused coordinates in a small rectangular terminal are left
unassigned. Raw sites, both native scan ledgers and both terminals
inject into the existing allocation without any padding faults.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace Seed
open Route (Existing Space keep base stamps)
open Scanned.Wiring (original)
open Relay.Ledger (seedPort seedPath SeedSpace LeafEvent)
open Relay.Ledger.Growth (First Second)
open Memory.Extraction (rectRound GrowthDraw LeafDraw)
open Bell (Pulse)

variable {K : ℕ} {Ω A B : Type}

abbrev Cells (K : ℕ) := Σ i : Fin K,
  (firstScan i.val).Events (i.val + 1) ⊕ (secondScan i.val).Events (i.val + 1)

abbrev Output (K : ℕ) := Σ i : Fin K, First i.val ⊕ Second i.val

def legs (i : Fin K) : (First i.val ⊕ Second i.val) ↪ Patches (K + 1) where
  toFun := Sum.elim (Relay.Ledger.Growth.first i) (Relay.Ledger.Growth.second i)
  inj' := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl ((Relay.Ledger.Growth.first i).injective h)
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    exact congrArg Sum.inr ((Relay.Ledger.Growth.second i).injective h)

def outs : Output K ↪ Fin K × Patches (K + 1) :=
  Relay.Ledger.Growth.fromSites (P := fun i => First i.val ⊕ Second i.val) (.refl _) legs

abbrev Sites (K : ℕ) := (Raw.Idle.Address ⊕ Cells K) ⊕ Output K × Pulse

noncomputable def pack : Sites K ↪ SeedSpace K :=
  (Raw.Idle.index.toEmbedding.sumMap (.refl (Cells K))).sumMap (outs.prodMap (.refl Pulse))

theorem disjoint {b d : B} {x y : Sites K}
    (h : address (A := A) (b, pack x) = address (d, pack y)) : b = d ∧ x = y := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (address.injective h)
  exact ⟨h₁, pack.injective h₂⟩

theorem left (i : Fin K) (q : First i.val) (t : Pulse) :
    pack (K := K) (.inr (⟨i, .inl q⟩, t)) = first i q t := rfl

theorem right (i : Fin K) (q : Second i.val) (t : Pulse) :
    pack (K := K) (.inr (⟨i, .inr q⟩, t)) = second i q t := rfl

end Seed

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
