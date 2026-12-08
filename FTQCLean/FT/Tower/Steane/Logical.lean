/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Steane.Gadgets
import FTQCLean.FT.Tower.BlockFrames

/-!
# The logical frame action of the transversal gates of the Steane code

The transversal gates of the Steane code act on Pauli frames of their blocks qubit by qubit:
`H` exchanges the `X` and `Z` parts, `S` adds the `X` part to the `Z` part, and `CNOT` adds the
`X` part of the control to the target and the `Z` part of the target to the control (Gottesman,
Table 6.1). The same maps act on logical frames, so they are the logical action `w` of the gate
gadgets (`FTQCLean.Tower.Steane.wAct`). They preserve the stabilizer space and the normalizer
of every block.

## Main statements

* `FTQCLean.Tower.Steane.wAct`: the logical frame action of a kind.
* `FTQCLean.Tower.Steane.blockFrame_wAct_mem_V`, `blockFrame_wAct_mem_dual`: preservation of
  the stabilizer space and of the normalizer, block by block.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Steane

open Reflect

/-! ### Actions on one block -/

/-- Transversal `H` on one block. -/
def swapXZ (v : Symp (Fin 7) F2) : Symp (Fin 7) F2 := Symp.mk (Symp.z v) (Symp.x v)

/-- Transversal `S` on one block. -/
def phaseS (v : Symp (Fin 7) F2) : Symp (Fin 7) F2 := Symp.mk (Symp.x v) (Symp.z v + Symp.x v)

/-- The control block after a transversal `CNOT` with control `v` and target `w`. -/
def cnotC (v w : Symp (Fin 7) F2) : Symp (Fin 7) F2 := Symp.mk (Symp.x v) (Symp.z v + Symp.z w)

/-- The target block after a transversal `CNOT` with control `v` and target `w`. -/
def cnotT (v w : Symp (Fin 7) F2) : Symp (Fin 7) F2 := Symp.mk (Symp.x w + Symp.x v) (Symp.z w)

theorem swapXZ_add (v w : Symp (Fin 7) F2) : swapXZ (v + w) = swapXZ v + swapXZ w := by
  simp [swapXZ]

theorem phaseS_add (v w : Symp (Fin 7) F2) : phaseS (v + w) = phaseS v + phaseS w := by
  simp only [phaseS, map_add, Symp.mk_add]; congr 1; abel

theorem cnotC_add (v w v' w' : Symp (Fin 7) F2) :
    cnotC (v + v') (w + w') = cnotC v w + cnotC v' w' := by
  simp only [cnotC, map_add, Symp.mk_add]; congr 1; abel

theorem cnotT_add (v w v' w' : Symp (Fin 7) F2) :
    cnotT (v + v') (w + w') = cnotT v w + cnotT v' w' := by
  simp only [cnotT, map_add, Symp.mk_add]; congr 1; abel

/-! ### The action on several blocks -/

/-- **The logical frame action of a kind**: transversal `H`, `S` and `CNOT`, and the identity
for the other kinds. -/
def wAct (k : Kind) (e : Symp (Fin k.arity × Fin 7) F2) : Symp (Fin k.arity × Fin 7) F2 :=
  match k, e with
  | .H, e => gatherFrame fun j => swapXZ (blockFrame e j)
  | .S, e => gatherFrame fun j => phaseS (blockFrame e j)
  | .cnot, e => gatherFrame fun j =>
      if j.val = 0 then cnotC (blockFrame e ⟨0, by decide⟩) (blockFrame e ⟨1, by decide⟩)
      else cnotT (blockFrame e ⟨0, by decide⟩) (blockFrame e ⟨1, by decide⟩)
  | .prep0, e => e
  | .prepPlus, e => e
  | .wait, e => e
  | .measZ, e => e
  | .measX, e => e

theorem wAct_add (k : Kind) (e e' : Symp (Fin k.arity × Fin 7) F2) :
    wAct k (e + e') = wAct k e + wAct k e' := by
  cases k <;> refine frame_ext_block fun j => ?_ <;>
    simp only [wAct, blockFrame_add, blockFrame_gatherFrame, swapXZ_add, phaseS_add]
  split_ifs <;> simp only [cnotC_add, cnotT_add]

/-- The logical frame action as an additive map. -/
def wActHom (k : Kind) : Symp (Fin k.arity × Fin 7) F2 →+ Symp (Fin k.arity × Fin 7) F2 where
  toFun := wAct k
  map_zero' := by
    have h := wAct_add k 0 0
    rw [add_zero] at h
    exact add_eq_left.mp h.symm
  map_add' := wAct_add k

/-! ### Preservation of the code -/

theorem cls_add_mod (v w : Fin 7 → F2) : cls (v + w) % 8 = cls v % 8 ^^^ cls w % 8 := by
  rw [cls_add, xor_mod_eight _ _ (cls_lt _) (cls_lt _)]

/-- **The logical action preserves the stabilizer space**, block by block. -/
theorem blockFrame_wAct_mem_V (k : Kind) {e : Symp (Fin k.arity × Fin 7) F2}
    (he : ∀ j, blockFrame e j ∈ V) (j : Fin k.arity) : blockFrame (wAct k e) j ∈ V := by
  have hv := fun j => (mem_V_iff _).mp (he j)
  cases k <;> simp only [wAct, blockFrame_gatherFrame] <;> try exact he j
  · rw [mem_V_iff]; simp only [swapXZ, Symp.x_mk, Symp.z_mk]; exact ⟨(hv j).2, (hv j).1⟩
  · rw [mem_V_iff]; simp only [phaseS, Symp.x_mk, Symp.z_mk, cls_add]
    rw [(hv j).1, (hv j).2]; exact ⟨rfl, rfl⟩
  · rw [mem_V_iff]
    have h0 := hv ⟨0, by decide⟩
    have h1 := hv ⟨1, by decide⟩
    split_ifs <;> simp only [cnotC, cnotT, Symp.x_mk, Symp.z_mk, cls_add, h0.1, h0.2, h1.1, h1.2]
      <;> simp

/-- **The logical action preserves the normalizer**, block by block. -/
theorem blockFrame_wAct_mem_dual (k : Kind) {e : Symp (Fin k.arity × Fin 7) F2}
    (he : ∀ j, blockFrame e j ∈ Symp.dual V) (j : Fin k.arity) :
    blockFrame (wAct k e) j ∈ Symp.dual V := by
  have hv := fun j => (mem_dualV_iff _).mp (he j)
  cases k <;> simp only [wAct, blockFrame_gatherFrame] <;> try exact he j
  · rw [mem_dualV_iff]; simp only [swapXZ, Symp.x_mk, Symp.z_mk]; exact ⟨(hv j).2, (hv j).1⟩
  · rw [mem_dualV_iff]; simp only [phaseS, Symp.x_mk, Symp.z_mk, cls_add_mod]
    rw [(hv j).1, (hv j).2]; exact ⟨rfl, rfl⟩
  · rw [mem_dualV_iff]
    have h0 := hv ⟨0, by decide⟩
    have h1 := hv ⟨1, by decide⟩
    split_ifs <;>
      simp only [cnotC, cnotT, Symp.x_mk, Symp.z_mk, cls_add_mod, h0.1, h0.2, h1.1, h1.2]
      <;> simp

end FTQCLean.Tower.Steane
