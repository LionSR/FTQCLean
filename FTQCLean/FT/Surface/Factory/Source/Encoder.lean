/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.FiveQubit

/-!
# The ten physical locations of a distance-two T-state encoder

Prepare one raw T state in the northwest, a plus at each southern
corner, and two zeros. Copy the raw bit across the top and add each
southern bit to its northern neighbor and to the center. Each CNOT
has one address for a joint Pauli on its two outputs.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal
open HGP.OpenPatch (Qubit)

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Raw

open SurfaceGrowth SurfaceDelivery CodeGrowth GateTeleportation

abbrev Location := Wire ⊕ Fin 5
abbrev Mark := (F2 × F2) × (F2 × F2)
abbrev Pattern := Location → Mark

theorem card : Fintype.card Location = 10 := by
  simp [Location, Wire, Qubit]

noncomputable def index : Location ≃ Fin 10 := Fintype.equivFinOfCardEq card

noncomputable def state (q : Wire) : F2 → ℂ :=
  if q = nw then magicStateT else if q = sw ∨ q = se then ketPlus else ketZero

noncomputable def prep : Bits5 → ℂ := fun x => ∏ q, state q (x q)

theorem prep_unit : mass prep = 1 := by
  have h (q : Wire) : ∑ t, Complex.normSq (state q t) = 1 := by
    change mass (state q) = 1
    apply Complex.ofReal_injective
    rw [mass_complex, Complex.ofReal_one, state]
    split_ifs
    · exact star_magicStateT_dotProduct
    · exact star_ketPlus_dotProduct
    · exact star_ketZero_dotProduct
  rw [mass]
  simp only [prep, map_prod]
  have H := Fintype.prod_sum (κ := fun _ : Wire => F2) (fun q t => Complex.normSq (state q t))
  simpa only [h, prod_const_one] using H.symm

noncomputable def start (F : Pattern) : Bits5 → ℂ :=
  W (fun q => (F (.inl q)).1.1) (fun q => (F (.inl q)).1.2) *ᵥ prep

noncomputable def gate (F : Pattern) (i : Fin 5) (c t : Wire) (v : Bits5 → ℂ) : Bits5 → ℂ :=
  let e := F (.inr i)
  W (Pi.single c e.1.1 + Pi.single t e.2.1) (Pi.single c e.1.2 + Pi.single t e.2.2) *ᵥ
    (Clifford.cnot c t *ᵥ v)

theorem gate_mass (F : Pattern) (i : Fin 5) {c t : Wire} (h : c ≠ t) (v : Bits5 → ℂ) :
    mass (gate F i c t v) = mass v := by
  have hu := Clifford.cnot_mem_unitaryGroup h
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hu
  rw [gate, mass_isometry (Expansion.W_iso _ _), mass_isometry hu]

noncomputable def run (F : Pattern) : Bits5 → ℂ :=
  gate F 4 se mid <| gate F 3 sw mid <| gate F 2 se ne <| gate F 1 sw nw <|
    gate F 0 nw ne (start F)

theorem run_unit (F : Pattern) : mass (run F) = 1 := by
  rw [run, gate_mass _ _ (by decide), gate_mass _ _ (by decide), gate_mass _ _ (by decide),
    gate_mass _ _ (by decide), gate_mass _ _ (by decide), start,
    mass_isometry (Expansion.W_iso _ _), prep_unit]

theorem clean_start : start 0 = prep := by
  change W 0 0 *ᵥ prep = _
  simp [W]

theorem clean_gate (i : Fin 5) {c t : Wire} (h : c ≠ t) (v : Bits5 → ℂ) (x : Bits5) :
    gate 0 i c t v x = v (Function.update x t (x t + x c)) := by
  simp [gate, W, cnot_mulVec_apply h]

end Raw

end LatticeSurgery.Seam.Parallel.Register.Factory
