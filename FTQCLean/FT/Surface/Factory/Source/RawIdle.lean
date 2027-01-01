/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Source.Raw

/-!
# Faults on every raw encoder wire in all six ticks

The first tick prepares the five physical qubits. Next come five
serial CNOTs. Each CNOT tick reserves one joint location on its two
outputs and three individual memory locations on the other wires.
The twenty-five locations may have arbitrarily correlated marks.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal
open HGP.OpenPatch (Qubit)

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


namespace Raw.Idle

open SurfaceGrowth SurfaceDelivery CodeGrowth GateTeleportation

abbrev Address := Location ⊕ (Fin 5 × Fin 3)
abbrev Faults := Address → Mark

theorem card : Fintype.card Address = 25 := by
  rw [Fintype.card_sum, Raw.card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

noncomputable def index : Address ≃ Fin 25 := Fintype.equivFinOfCardEq card

/-- In each row the first two entries are the control and target.
The last three entries are the idle wires. -/
def wires : Fin 5 → Fin 5 → Raw.Wire :=
  ![![nw, ne, sw, se, mid], ![sw, nw, ne, se, mid], ![se, ne, nw, sw, mid],
    ![sw, mid, nw, ne, se], ![se, mid, nw, ne, sw]]

theorem separate : ∀ (j a b : Fin 5), wires j a = wires j b → a = b := by decide

theorem covers (j : Fin 5) : Function.Bijective (wires j) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun a b => separate j a b, by simp [Raw.Wire, Qubit]⟩

def idle (j : Fin 5) (i : Fin 3) := wires j ⟨i.val + 2, by omega⟩

theorem apart (j : Fin 5) (i : Fin 3) :
    idle j i ≠ wires j 0 ∧ idle j i ≠ wires j 1 := by
  constructor <;> intro e <;> have := congrArg Fin.val (separate j _ _ e) <;>
    simp at this

theorem unique (j : Fin 5) : Function.Injective (idle j) := by
  intro i i' h
  have := congrArg Fin.val (separate j _ _ h)
  apply Fin.ext
  simpa using this

def active (F : Faults) : Pattern := fun i => F (.inl i)

def mark (F : Faults) (j : Fin 5) (q : Raw.Wire) : F2 × F2 :=
  ∑ i : Fin 3, if idle j i = q then (F (.inr (j, i))).1 else 0

theorem mark_idle (F : Faults) (j : Fin 5) (i : Fin 3) :
    mark F j (idle j i) = (F (.inr (j, i))).1 := by
  simp [mark, (unique j).eq_iff]

theorem mark_gate (F : Faults) (j : Fin 5) :
    mark F j (wires j 0) = 0 ∧ mark F j (wires j 1) = 0 := by
  simp [mark, fun i => (apart j i).1, fun i => (apart j i).2]

noncomputable def layer (F : Faults) (j : Fin 5) (v : Bits5 → ℂ) : Bits5 → ℂ :=
  W (fun q => (mark F j q).1) (fun q => (mark F j q).2) *ᵥ
    Raw.gate (active F) j (wires j 0) (wires j 1) v

theorem layer_mass (F : Faults) (j : Fin 5) (v : Bits5 → ℂ) :
    mass (layer F j v) = mass v := by
  have ne : wires j 0 ≠ wires j 1 := fun h => zero_ne_one (separate j _ _ h)
  rw [layer, mass_isometry (Expansion.W_iso _ _), Raw.gate_mass _ _ ne]

noncomputable def run (F : Faults) : Bits5 → ℂ :=
  layer F 4 <| layer F 3 <| layer F 2 <| layer F 1 <| layer F 0 (Raw.start (active F))

theorem run_unit (F : Faults) : mass (run F) = 1 := by
  simp only [run, layer_mass, Raw.start, mass_isometry (Expansion.W_iso _ _), Raw.prep_unit]

theorem no_idle (F : Faults) (clear : ∀ j i, (F (.inr (j, i))).1 = 0) :
    run F = Raw.run (active F) := by
  have h (j : Fin 5) (v : Bits5 → ℂ) :
      layer F j v = Raw.gate (active F) j (wires j 0) (wires j 1) v := by
    have h0 (q : Raw.Wire) : mark F j q = 0 := by simp [mark, clear]
    rw [layer]
    simp_rw [h0]
    change W 0 0 *ᵥ _ = _
    simp [W]
  simp only [run, h, Raw.run]
  rfl

theorem clean : normalized (magicPatch 1) = run 0 := by
  rw [no_idle _ (by intros; rfl)]
  exact Raw.clean

theorem normalized_eq (F : Faults) : normalized (run F) = run F := by
  have h : run F ≠ 0 := fun he => zero_ne_one
    (((mass_eq_zero_iff _).mpr he).symm.trans (run_unit F))
  rw [normalized, ite_eq_right h, run_unit, Real.sqrt_one, Complex.ofReal_one, inv_one, one_smul]

end Raw.Idle

end LatticeSurgery.Seam.Parallel.Register.Factory
