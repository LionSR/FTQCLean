/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Source.RawIdle

/-!
# Raw source including idle wires

At each of the twenty-five locations the physical path gates the
mark, including both output Paulis at a faulty CNOT. The same ten
active locations and fifteen idle locations appear in the source
failure predicate. The proof identifies the complete law before
and after growth, also on faulty preparations.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Raw.Idle

open SurfaceGrowth SurfaceDelivery CodeGrowth GateTeleportation

variable {Ω Loc : Type} [DecidableEq Loc] {K m : ℕ}
  (path : Ω → Finset Loc) (L : Raw.Marks Ω Loc m)

noncomputable def pattern (ω : Ω) (e : Fin 25 ↪ Loc) : Faults :=
  fun i => if e (index i) ∈ path ω then L.encoder ω (e (index i)) else 0

theorem onPath (ω : Ω) (e : Fin 25 ↪ Loc) (i : Address)
    (h : pattern path L ω e i ≠ 0) : e (index i) ∈ path ω :=
  Classical.byContradiction fun hn => h (ite_eq_right hn)

noncomputable def values : Layout.Marks Ω Loc m 24 where
  merge := L.merge
  x := L.x
  z := L.z
  read := L.read
  damaged ω e := run (pattern path L ω e)

variable (e : Layout.SourceAddr 24 K ↪ Loc)

def slots (e : Layout.SourceAddr 24 K ↪ Loc) : Fin 25 ↪ Loc :=
  (Layout.left _ _).trans e

theorem encoder_card : #(Layout.source path (values path L) e).encoder = 25 := by
  simp [Layout.source]

theorem hit_iff (ω : Ω) :
    (Layout.source path (values path L) e).Hit ω ↔
      ∃ i : Address, slots e (index i) ∈ path ω := by
  constructor
  · rintro ⟨q, h, hp⟩
    obtain ⟨a, _, rfl⟩ := mem_map.mp h
    obtain ⟨i, rfl⟩ := index.surjective a
    exact ⟨i, hp⟩
  · rintro ⟨i, hi⟩
    exact ⟨_, mem_map.mpr ⟨index i, mem_univ _, rfl⟩, hi⟩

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
    rw [hd, normalized_eq]
  · have eq : pattern path L ω (slots e) = 0 := by
      funext i
      by_contra hi
      exact h ((hit_iff path L e ω).mpr ⟨i, onPath path L ω _ i hi⟩)
    rw [eq, clean]

/-- An explicit encoder followed by the noisy growth process and its code test. -/
noncomputable def supply (F : Expansion.History K) (P : Faults) : Draw (Patch (K + 1)) :=
  (terminal (Expansion.finished F) (run P) (run_unit P)).map
    fun a => a.getD (resetZero (K + 1))

private theorem leaf_eq (F : Expansion.History K) (P : Faults) (v : Bits5 → ℂ)
    (h : normalized v = run P) : Expansion.leaf F v = supply F P := by
  unfold Expansion.leaf supply
  congr 2

/-- Equality of the complete private-record distributions, on every
physical draw, including when one or more of the twenty-five locations fail. -/
theorem sample_eq (ω : Ω) :
    (Layout.source path (values path L) e).sample ω =
      supply ((Layout.source path (values path L) e).lines ω) (pattern path L ω (slots e)) := by
  classical
  rw [Source.sample]
  exact leaf_eq _ _ _ (input_eq path L e ω)

end Raw.Idle

end LatticeSurgery.Seam.Parallel.Register.Factory
