/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Concrete.Gadgets
import FTQCLean.FT.Tower.BlockFrames

/-!
# The logical frame action of the transversal gates of the Steane code

The transversal gates of the Steane code act on Pauli frames of their blocks qubit by qubit:
`H` exchanges the `X` and `Z` parts, `S` adds the `X` part to the `Z` part, and `CNOT` adds the
`X` part of the control to the target and the `Z` part of the target to the control (Gottesman,
Table 6.1). The same maps act on logical frames, so they are the logical action `w` of the gate
gadgets (`FTQCLean.Tower.Concrete.wAct`). They preserve the stabilizer space and the normalizer
of every block, and they do not spread an error beyond the qubits of the same position.

## Main statements

* `FTQCLean.Tower.Concrete.wAct`: the logical frame action of a kind.
* `FTQCLean.Tower.Concrete.blockFrame_wAct_mem_V`, `blockFrame_wAct_mem_dual`: preservation of
  the stabilizer space and of the normalizer, block by block.
* `FTQCLean.Tower.Concrete.weight_blockFrame_wAct_le`: no block of the image of an error is
  heavier than the error.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Concrete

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

theorem frame_ext_block {n : ℕ} {B : Type} {v w : Symp (Fin n × B) F2}
    (h : ∀ j, blockFrame v j = blockFrame w j) : v = w := by
  rw [← gatherFrame_blockFrame v, ← gatherFrame_blockFrame w]
  exact congrArg gatherFrame (funext h)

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
      <;> exact ⟨rfl, rfl⟩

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
      <;> exact ⟨rfl, rfl⟩

/-! ### Errors do not spread across positions -/

theorem support_blockFrame_wAct_subset (k : Kind) (f : Symp (Fin k.arity × Fin 7) F2)
    (j : Fin k.arity) :
    Symp.support (blockFrame (wAct k f) j) ⊆
      univ.biUnion fun j' => Symp.support (blockFrame f j') := by
  intro b hb
  by_contra hn
  simp only [mem_biUnion, mem_univ, true_and, not_exists, Symp.mem_support, not_or,
    not_not] at hn
  have hx : ∀ j', blockFrame f j' (.inl b) = 0 := fun j' => (hn j').1
  have hz : ∀ j', blockFrame f j' (.inr b) = 0 := fun j' => (hn j').2
  apply (Symp.mem_support.mp hb).elim <;> intro h <;> apply h
  all_goals
    cases k <;> simp only [wAct, blockFrame_gatherFrame] <;> try first | exact hx j | exact hz j
  all_goals
    first
    | (simp only [swapXZ, Symp.mk_inl, Symp.mk_inr]
       first | exact hz j | exact hx j)
    | (simp only [phaseS, Symp.mk_inl, Symp.mk_inr, Pi.add_apply]
       first | exact hx j | (change blockFrame f j (.inr b) + blockFrame f j (.inl b) = 0
                             rw [hx j, hz j, add_zero]))
    | (split_ifs <;> simp only [cnotC, cnotT, Symp.mk_inl, Symp.mk_inr, Pi.add_apply]
       all_goals first
         | exact hx _ | exact hz _
         | (change blockFrame f _ (.inr b) + blockFrame f _ (.inr b) = 0
            rw [hz, hz, add_zero])
         | (change blockFrame f _ (.inl b) + blockFrame f _ (.inl b) = 0
            rw [hx, hx, add_zero]))

/-- **No block of the image of an error is heavier than the error.** -/
theorem weight_blockFrame_wAct_le (k : Kind) (f : Symp (Fin k.arity × Fin 7) F2)
    (j : Fin k.arity) : Symp.weight (blockFrame (wAct k f) j) ≤ Symp.weight f := by
  rw [weight_eq_sum_blockFrame f]
  exact (card_le_card (support_blockFrame_wAct_subset k f j)).trans card_biUnion_le

end FTQCLean.Tower.Concrete
