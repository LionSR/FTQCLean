/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Source.EncoderCorrect

/-!
# Connect each growth leaf to its physical encoder

The only new fault value is a pair of Pauli labels at a joint CNOT.
At a preparation only the first label is used. At an address outside
the fault path both labels are forced to identity. The ten addresses
are fixed by the encoder embedding used in the growth budget.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Raw

open SurfaceGrowth SurfaceDelivery CodeGrowth GateTeleportation

variable {Ω Loc : Type} [DecidableEq Loc] {K m : ℕ}
  (path : Ω → Finset Loc)

structure Marks (Ω Loc : Type) (m : ℕ) where
  merge : Ω → Loc → Faults m m
  x : Ω → Loc → Bool
  z : Ω → Loc → Bool
  read : Ω → Loc → Bool
  encoder : Ω → Loc → Mark

variable (L : Marks Ω Loc m)

noncomputable def pattern (ω : Ω) (e : Fin 10 ↪ Loc) : Pattern :=
  fun i => if e (index i) ∈ path ω then L.encoder ω (e (index i)) else 0

theorem onPath (ω : Ω) (e : Fin 10 ↪ Loc) (i : Location)
    (h : pattern path L ω e i ≠ 0) : e (index i) ∈ path ω :=
  Classical.byContradiction fun hn => h (ite_eq_right hn)

noncomputable def values : Layout.Marks Ω Loc m 9 where
  merge := L.merge
  x := L.x
  z := L.z
  read := L.read
  damaged ω e := run (pattern path L ω e)

variable (e : Layout.SourceAddr 9 K ↪ Loc)

def slots (e : Layout.SourceAddr 9 K ↪ Loc) : Fin 10 ↪ Loc :=
  (Layout.left _ _).trans e

/-- Each physically used five-qubit state is already normalized. -/
theorem input_eq (ω : Ω) :
    let s := Layout.source path (values path L) e
    ∀ [Decidable (s.Hit ω)],
      normalized (if s.Hit ω then s.damaged ω else magicPatch 1) =
      run (pattern path L ω (slots e)) := by
  intro s _
  split_ifs with h
  · have hd : s.damaged ω = run (pattern path L ω (slots e)) := by
      rfl
    rw [hd, run_normalized]
  · have eq : pattern path L ω (slots e) = 0 := by
      funext i
      by_contra hi
      apply h
      exact ⟨slots e (index i), mem_map.mpr ⟨index i, mem_univ _, rfl⟩,
        onPath path L ω _ i hi⟩
    rw [eq, clean]

/-- An explicit encoder followed by the noisy growth process and its code test. -/
noncomputable def supply (F : Expansion.History K) (P : Pattern) : Draw (Patch (K + 1)) :=
  (terminal (Expansion.finished F) (run P) (run_unit P)).map
    fun a => a.getD (resetZero (K + 1))

private theorem leaf_eq (F : Expansion.History K) (P : Pattern) (v : Bits5 → ℂ)
    (h : normalized v = run P) : Expansion.leaf F v = supply F P := by
  unfold Expansion.leaf supply
  congr 2

/-- Equality of the complete private-record distributions, on every
physical draw, including when one or more of the ten locations fail. -/
theorem sample_eq (ω : Ω) :
    (Layout.source path (values path L) e).sample ω =
      supply ((Layout.source path (values path L) e).lines ω) (pattern path L ω (slots e)) := by
  classical
  rw [Source.sample]
  exact leaf_eq _ _ _ (input_eq path L e ω)

end Raw

end LatticeSurgery.Seam.Parallel.Register.Factory
