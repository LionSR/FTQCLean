/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Reset

/-!
# Compressing full joint replacements without splitting clean Kraus sums
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Transit

open Selector PhysicalClock SupportedChannel

variable (a : Adapter Q T)

theorem gate_matrix (G : Alphabet Q) (g : G.Symbol) :
    matrix ((a.pack (G.output g)).comp ((G.gate g).comp (a.unpack (G.input g)))).adjoint.map =
      bank (fun _ : G.output g => leave a) * matrix (G.gate g).adjoint.map *
        bank (fun _ : G.input g => enter a) := by
  have he : ((a.pack (G.output g)).comp ((G.gate g).comp (a.unpack (G.input g)))).adjoint.map =
      (a.unpack _).adjoint.map.comp
        ((G.gate g).adjoint.map.comp (a.pack _).adjoint.map) := by
    apply LinearMap.ext
    intro M
    rw [mixed_pull_comp, mixed_pull_comp]
    rfl
  rw [he, matrix_comp, matrix_comp, matrix_pack, matrix_unpack]

/-- At every sequential cut the two adjacent masks absorb arbitrary
leakage at damaged wires. Clean letters retain their full CP map. -/
def full_fit (u : Net G J A B) (h : J → Bool) :
    LevelReduction.Fits (border a) (table (u.full (G.intact J) h))
      (table ((u.guard a).full ((G.guard a).intact J) h)) := by
  induction u with
  | gate j g =>
    change LevelReduction.Fits (border a)
      (table (if h j then ⊤ else Submodule.span ℂ {(G.gate g).adjoint.map}))
      (table (if h j then ⊤ else Submodule.span ℂ {
        ((a.pack (G.output g)).comp ((G.gate g).comp (a.unpack (G.input g)))).adjoint.map}))
    split
    · rw [table_top]
      exact LevelReduction.Fits.bad _ (a.fallback, a.fallback) _
    apply LevelReduction.Fits.good
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ rfl
    change matrix
        ((a.pack (G.output g)).comp ((G.gate g).comp (a.unpack (G.input g)))).adjoint.map ∈
      (border a).through _ _ (table (Submodule.span ℂ {(G.gate g).adjoint.map}))
    rw [gate_matrix]
    exact (border a).factor (Allows.clean fun _ => rfl) (Allows.clean fun _ => rfl)
      (inside (Submodule.subset_span rfl))
  | thenDo u v hu hv =>
    rw [Net.guard, Net.full, Net.full, table_serial, table_serial]
    exact hv.compose hu
  | both u v hu hv =>
    rw [Net.guard, Net.full, Net.full, table_parallel, table_parallel]
    exact hu.tensor hv
  | wires u i o hu =>
    rw [Net.guard, Net.full, Net.full, table_route, table_route]
    exact hu.reroute o i

theorem lower_full (u : Net G J A B) (h : J → Bool) {L : Pull T A B}
    (hl : L ∈ (u.guard a).full ((G.guard a).intact J) h) :
    a.lowerPull L ∈ u.full (G.intact J) h := by
  apply reflect_mem
  change matrix ((a.pack A).adjoint.map.comp (L.comp (a.unpack B).adjoint.map)) ∈
    table (u.full (G.intact J) h)
  rw [matrix_comp, matrix_comp, matrix_pack, matrix_unpack]
  exact (full_fit a u h).remove (fun _ => rfl) (fun _ => rfl) (inside hl)

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
