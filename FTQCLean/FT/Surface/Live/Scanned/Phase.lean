/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Capacity

/-!
# Phase comparison without rephasing a physical branch

The operation on the left is always the raw chronological circuit.
The scalar on the right is confined to the proof. It is never
evaluated by the register controller or by a state factory.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
/-- The physical branch is given first. The comparison branch can
have a different phase, including on a zero vector. -/
def Phase {V : Type} [SMul ℂ V] (v w : V) : Prop := ∃ c : ℂ, Complex.normSq c = 1 ∧ w = c • v

namespace Phase

theorem refl {V : Type} [MulAction ℂ V] (v : V) : Phase v v :=
  ⟨1, map_one _, (one_smul ..).symm⟩

variable {X Y Z : Type}

theorem mul [Fintype Y] {a a' : Matrix Z Y ℂ} {b b' : Matrix Y X ℂ}
    (h : Phase a a') (g : Phase b b') : Phase (a * b) (a' * b') := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨d, hd, rfl⟩ := g
  exact ⟨c * d, by rw [map_mul, hc, hd, one_mul],
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]⟩

theorem apply [Fintype X] {a a' : Matrix Y X ℂ} {v w : X → ℂ}
    (h : Phase a a') (g : Phase v w) : Phase (a *ᵥ v) (a' *ᵥ w) := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨d, hd, rfl⟩ := g
  exact ⟨c * d, by rw [map_mul, hc, hd, one_mul],
    by rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]⟩

theorem weight [Fintype X] {v w : X → ℂ} (h : Phase v w) : mass v = mass w := by
  obtain ⟨c, hc, rfl⟩ := h
  rw [mass_smul, hc, one_mul]

variable {m n : ℕ} {v w : PatchWord m → ℂ}

theorem normalize (h : Phase v w) : Phase (normalized v) (normalized w) := by
  have he := h.weight
  by_cases hv : v = 0
  · subst v
    obtain ⟨_, _, rfl⟩ := h
    rw [smul_zero]
    exact refl _
  have hw := mt (mass_eq_zero_iff w).mpr
    (he.symm ▸ mt (mass_eq_zero_iff v).mp hv : mass w ≠ 0)
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨c, hc, ?_⟩
  rw [normalized, normalized, ite_eq_right hv, ite_eq_right hw, ← he, smul_comm]

theorem supply (h : Phase v w) (a : Target) :
    Phase (Target.supply v a) (Target.supply w a) := by
  cases a
  · exact refl _
  · exact refl _
  · exact refl _
  · exact h.normalize

theorem read (h : Phase v w) (i : Fin n) (e y : PatchWord m) :
    Phase (Readout.actual i v e y) (Readout.actual i w e y) := by
  obtain ⟨z, rfl⟩ := (Equiv.addRight e).surjective y
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨c, hc, ?_⟩
  change Readout.actual i _ e (z + e) = _ • Readout.actual i _ e (z + e)
  rw [Readout.actual_eq, Readout.actual_eq, Readout.ideal_smul]

theorem merge (g : Pair n) (f : Merged.Ledger m m) (d : Bell.EndDraw m)
    (r : Bell.MergeTape m m) :
    Phase (Merged.surgery g f d r) (Bell.surgery g (Merged.history f) d r) := by
  refine ⟨Merged.scalar f r.1, ?_, ?_⟩
  · rw [Complex.normSq_eq_norm_sq, Merged.scalar_unit, one_pow]
  · rw [← Merged.representative_eq]
    rfl

end Phase

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
