/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Steane.Gadgets
import FTQCLean.FT.Tower.BlockFrames
import FTQCLean.FT.Tower.CSS.Action

/-!
# The logical frame action of the transversal gates of the Steane code

The transversal gates of the Steane code act on Pauli frames of their blocks qubit by qubit:
`H` exchanges the `X` and `Z` parts, `S` adds the `X` part to the `Z` part, and `CNOT` adds the
`X` part of the control to the target and the `Z` part of the target to the control (Gottesman,
Table 6.1). The same maps act on logical frames, so they are the logical action `w` of the gate
gadgets (`FTQCLean.Tower.Steane.wAct`). They preserve the stabilizer space and the normalizer
of every block: it is the columnwise action of the CSS gadgets with `S ^ 3`
(`Steane.wAct_eq_colAct`), and the preservation is the generic statement for self-dual CSS codes.

## Main statements

* `FTQCLean.Tower.Steane.wAct`: the logical frame action of a kind.
* `FTQCLean.Tower.Steane.wAct_eq_colAct`: the logical action is the columnwise action.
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

/-- **The logical action is the columnwise action of the column circuits** of the CSS gadgets
with the transversal phase gate `S ^ 3` (`CSS.colCircuit 3`). -/
theorem wAct_eq_colAct (k : Kind) (e : Symp (Fin k.arity × Fin 7) F2) :
    wAct k e = Frag.colAct (CSS.colCircuit 3 k) e := by
  cases k
  case H =>
    refine frame_ext_block fun j => ?_
    rw [CSS.blockFrame_colAct_H]
    simp only [wAct, blockFrame_gatherFrame, swapXZ]
  case S =>
    refine frame_ext_block fun j => ?_
    rw [CSS.blockFrame_colAct_S]
    have h3 : ((3 : ℕ) : F2) = 1 := rfl
    simp only [wAct, blockFrame_gatherFrame, phaseS, h3, one_smul]
  case cnot =>
    refine frame_ext_block fun j => ?_
    rw [CSS.blockFrame_colAct_cnot]
    simp only [wAct, blockFrame_gatherFrame]
    split_ifs <;> rfl
  all_goals exact (CSS.colAct_colCircuit_of_trivial (by simp) 3 e).symm

/-- **The logical action preserves the stabilizer space**, block by block: the generic statement
for a self-dual CSS code (`CSS.colAct_mem_hat`). -/
theorem blockFrame_wAct_mem_V (k : Kind) {e : Symp (Fin k.arity × Fin 7) F2}
    (he : ∀ j, blockFrame e j ∈ V) (j : Fin k.arity) : blockFrame (wAct k e) j ∈ V := by
  rw [wAct_eq_colAct]
  exact CSS.colAct_mem_hat Steane713.css Steane713.isSelfDual 3 k e he j

/-- **The logical action preserves the normalizer**, block by block: the generic statement for
a self-dual CSS code (`CSS.colAct_mem_dual_hat`). -/
theorem blockFrame_wAct_mem_dual (k : Kind) {e : Symp (Fin k.arity × Fin 7) F2}
    (he : ∀ j, blockFrame e j ∈ Symp.dual V) (j : Fin k.arity) :
    blockFrame (wAct k e) j ∈ Symp.dual V := by
  rw [wAct_eq_colAct]
  exact CSS.colAct_mem_dual_hat Steane713.css Steane713.isSelfDual 3 k e he j

end FTQCLean.Tower.Steane
