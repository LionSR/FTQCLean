/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Steane.Logical

/-!
# Fault tolerance of the transversal gate fragments of the Steane code

The gate fragments of `wait`, `H`, `S` and `CNOT` of the gadgets of the Steane code are
transversal (`Steane.isTransversal_gate`), act on an input frame by the logical action
`Steane.wAct` and return their ancillas untouched (`Steane.gate_action`), and track no frame
from their records; the first two are finite checks evaluated by the kernel. Block-wise GPP and
GCP (Gottesman, Definitions 10.10 and 10.11) are then the generic statement for transversal
gadgets, `Gadgets.isBlockGPP_GCP_of_transversal`, with the preservation of the stabilizer space
and of the normalizer by `Steane.wAct`.

## Main statements

* `FTQCLean.Tower.Steane.gate_action`: the fault-free action of a gate fragment.
* `FTQCLean.Tower.Steane.steane_gate`: block-wise GPP and GCP of the gate gadgets.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Steane

open Reflect

set_option maxRecDepth 20000 in
/-- **The fault-free action of a gate fragment**: the logical action on the blocks, the
ancillas returned untouched, and no flip of the record. -/
theorem gate_action (k : Kind) (hk : ¬k.IsMeas) (hk' : ¬k.IsPrep)
    (e : Symp (Fin k.arity × Fin 7) F2) :
    (gateFrag k).outFrame (extendInl e) 0 = extendInl (wAct k e) ∧
      (gateFrag k).flipIn (extendInl e) 0 = 0 := by
  refine ⟨Frag.outFrame_of_basis _ (wActHom k) ?_ e, Frag.flipIn_of_basis _ 0 ?_ e⟩ <;>
    cases k <;> first
      | exact absurd trivial hk | exact absurd trivial hk'
      | (simp only [wActHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.zero_apply]
         decide +kernel)

set_option maxRecDepth 20000 in
/-- **The gate fragments are transversal**: every operation acts on one position of the
blocks. -/
theorem isTransversal_gate (k : Kind) (hk : ¬k.IsMeas) (hk' : ¬k.IsPrep) :
    (gateFrag k).IsTransversal := by
  unfold Frag.IsTransversal
  cases k <;> first | exact absurd trivial hk | exact absurd trivial hk' | decide +kernel

/-- The error left on the blocks by the faults of a branch alone. -/
def gateD (k : Kind) (F : (gateFrag k).Loc → Symp (Fin k.arity × Fin 7 ⊕ Fin 14) F2) :
    Symp (Fin k.arity × Fin 7) F2 :=
  restrictInl ((gateFrag k).outFrame 0 F)

theorem gateTrack_zero_of_gate (k : Kind) (hk : ¬k.IsMeas) (hk' : ¬k.IsPrep)
    (ρ : (gateFrag k).Loc → F2) : gateTrack k 0 ρ = 0 := by
  unfold gateTrack
  rw [extendInl_zero, Frag.outFrame_zero_zero, restrictInl_zero, zero_add]
  cases k <;> first | exact absurd trivial hk | exact absurd trivial hk' | rfl

/-- **Block-wise GPP and GCP of the gate gadgets** for `t = 1`, with the logical action
`Steane.wAct`: the field `Gadgets.IsFT.gate`. -/
theorem steane_gate (k : Kind) (hk : ¬k.IsMeas) (hk' : ¬k.IsPrep) :
    IsBlockGPP (steane.gateGadget k) V 1 ∧ IsBlockGCP (steane.gateGadget k) V 1 (wAct k) :=
  steane.isBlockGPP_GCP_of_transversal k V 1 (isTransversal_gate k hk hk')
    (gateTrack_zero_of_gate k hk hk') (wActHom k)
    (fun e => by
      change restrictInl ((gateFrag k).outFrame (extendInl e) 0) = wAct k e
      rw [(gate_action k hk hk' e).1, restrictInl_extendInl])
    (fun _ he j => blockFrame_wAct_mem_V k he j) (fun _ he j => blockFrame_wAct_mem_dual k he j)

end FTQCLean.Tower.Steane
