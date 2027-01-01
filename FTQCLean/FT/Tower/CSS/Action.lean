/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Columnwise
import FTQCLean.FT.Tower.Gadgets.BlockFrames
import FTQCLean.Stabilizer.CSS

/-!
# Transversal gates of CSS codes on Pauli frames

The column circuits of the transversal gadgets of a CSS code (`CSS.colCircuit`): one elementary
operation for the wait, `H`, `CNOT` and the measurements, and a power `S ^ m` of the phase gate
(on the Steane code, `S³ = S†` on every qubit is the logical `S`). Their columnwise action on the
frames of the blocks (`Frag.colAct`) is computed block by block (Gottesman, Table 6.1): `H`
exchanges the `X` and `Z` parts, `S ^ m` adds `m` times the `X` part to the `Z` part, `CNOT` adds
the `X` part of the control to the target and the `Z` part of the target to the control.

For a CSS code `C` with stabilizer space `C.toStabCode.hat` (the frames with `X` part in `C_X`
and `Z` part in `C_Z`), these actions keep the stabilizer space and the normalizer of every block
(`CSS.colAct_mem_hat`, `CSS.colAct_mem_dual_hat`): `CNOT` and the wait for every CSS code, `H`
and `S ^ m` when the code is self-dual (`C_X = C_Z`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Table 6.1, Section 6.4
(transversal gates), Section 5.1 (CSS codes) and Section 13.1.

## Main definitions

* `FTQCLean.Tower.CSS.colCircuit`: the column circuit of a kind.

## Main statements

* `FTQCLean.Tower.CSS.colAct_mem_hat`, `FTQCLean.Tower.CSS.colAct_mem_dual_hat`: the transversal
  gates keep the stabilizer space and the normalizer of a self-dual CSS code, block by block.
-/

open Finset

namespace FTQCLean.Tower.CSS

open Frag

/-- **The column circuit of a kind**: the elementary operation itself, `S ^ m` for the phase
gate, and nothing for the preparations (which are not columnwise). -/
def colCircuit (m : ℕ) : (k : Kind) → List (Op (Fin k.arity))
  | .prep0 => []
  | .prepPlus => []
  | .S => List.replicate m (Op.loc .S)
  | .wait => [Op.loc .wait]
  | .H => [Op.loc .H]
  | .cnot => [Op.loc .cnot]
  | .measZ => [Op.loc .measZ]
  | .measX => [Op.loc .measX]

variable {B : Type}

/-! ### The action block by block -/

theorem colFold_S_pow (m : ℕ) (u : Symp (Fin Kind.S.arity) F2) :
    colFold (List.replicate m (Op.loc .S)) u =
      Symp.mk (Symp.x u) (Symp.z u + (m : F2) • Symp.x u) := by
  induction m generalizing u with
  | zero => funext s; rcases s with i | i <;> simp <;> rfl
  | succ m ih =>
    change colFold (List.replicate m _) ((Op.loc .S).act u) = _
    rw [ih]
    funext s
    rcases s with i | i <;> fin_cases i <;> simp [Op.loc, Op.act, sAct]
    ring

theorem colAct_colCircuit_of_trivial {k : Kind}
    (hk : k = .prep0 ∨ k = .prepPlus ∨ k = .wait ∨ k = .measZ ∨ k = .measX)
    (m : ℕ) (e : Symp (Fin k.arity × B) F2) : colAct (colCircuit m k) e = e := by
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
  · funext s
    rcases s with ⟨j, b⟩ | ⟨j, b⟩ <;> rfl

theorem blockFrame_colAct_H (m : ℕ) (e : Symp (Fin Kind.H.arity × B) F2)
    (j : Fin Kind.H.arity) :
    blockFrame (colAct (colCircuit m .H) e) j =
      Symp.mk (Symp.z (blockFrame e j)) (Symp.x (blockFrame e j)) := by
  fin_cases j
  funext s
  rcases s with b | b <;>
    simp [blockFrame, colCircuit, colAct, colFold, Op.loc, Op.act, hAct, blockCol]

theorem blockFrame_colAct_S (m : ℕ) (e : Symp (Fin Kind.S.arity × B) F2)
    (j : Fin Kind.S.arity) :
    blockFrame (colAct (colCircuit m .S) e) j =
      Symp.mk (Symp.x (blockFrame e j)) (Symp.z (blockFrame e j) +
        (m : F2) • Symp.x (blockFrame e j)) := by
  fin_cases j
  funext s
  rcases s with b | b <;>
    simp only [blockFrame, colCircuit, colAct, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      colFold_S_pow] <;> rfl

/-- The control block of a `CNOT`. -/
abbrev c0 : Fin Kind.cnot.arity := ⟨0, by decide⟩

/-- The target block of a `CNOT`. -/
abbrev c1 : Fin Kind.cnot.arity := ⟨1, by decide⟩

theorem blockFrame_colAct_cnot (m : ℕ) (e : Symp (Fin Kind.cnot.arity × B) F2)
    (j : Fin Kind.cnot.arity) :
    blockFrame (colAct (colCircuit m .cnot) e) j = if j.val = 0 then
      Symp.mk (Symp.x (blockFrame e c0)) (Symp.z (blockFrame e c0) + Symp.z (blockFrame e c1))
    else Symp.mk (Symp.x (blockFrame e c1) + Symp.x (blockFrame e c0))
      (Symp.z (blockFrame e c1)) := by
  fin_cases j <;> funext s <;> rcases s with b | b <;>
    simp [blockFrame, colCircuit, colAct, colFold, Op.loc, Op.act, Symp.cnotAct, blockCol,
      Function.update_apply, Fin.ext_iff]

/-! ### Preservation of the code -/

variable [Fintype B] (C : CSSCode B)

theorem mem_hat_mk {x z : B → F2} : Symp.mk x z ∈ C.toStabCode.hat ↔ x ∈ C.C_X ∧ z ∈ C.C_Z := by
  rw [CSSCode.mem_hat_toStabCode, Symp.x_mk, Symp.z_mk]

theorem mem_dual_hat_mk {x z : B → F2} :
    Symp.mk x z ∈ Symp.dual C.toStabCode.hat ↔ x ∈ C.C_Z.dual ∧ z ∈ C.C_X.dual := by
  rw [CSSCode.mem_dual_hat_toStabCode, Symp.x_mk, Symp.z_mk]

/-- **The transversal gates keep the stabilizer space of a self-dual CSS code**, block by
block (Gottesman, Section 6.4): `CNOT` and the wait for every CSS code, `H` and `S ^ m` since
`C_X = C_Z`. -/
theorem colAct_mem_hat (hC : C.IsSelfDual) (m : ℕ) (k : Kind) (e : Symp (Fin k.arity × B) F2)
    (he : ∀ j, blockFrame e j ∈ C.toStabCode.hat) (j : Fin k.arity) :
    blockFrame (colAct (colCircuit m k) e) j ∈ C.toStabCode.hat := by
  have hv := fun j => CSSCode.mem_hat_toStabCode.1 (he j)
  cases k
  case H =>
    rw [blockFrame_colAct_H, mem_hat_mk]
    exact ⟨hC ▸ (hv j).2, hC ▸ (hv j).1⟩
  case S =>
    rw [blockFrame_colAct_S, mem_hat_mk]
    exact ⟨(hv j).1, add_mem (hv j).2 (Submodule.smul_mem _ _ (hC ▸ (hv j).1))⟩
  case cnot =>
    rw [blockFrame_colAct_cnot]
    split_ifs
    · rw [mem_hat_mk]; exact ⟨(hv c0).1, add_mem (hv c0).2 (hv c1).2⟩
    · rw [mem_hat_mk]; exact ⟨add_mem (hv c1).1 (hv c0).1, (hv c1).2⟩
  all_goals
    rw [colAct_colCircuit_of_trivial (by simp)]
    exact he j

/-- **The transversal gates keep the normalizer of a self-dual CSS code**, block by block. -/
theorem colAct_mem_dual_hat (hC : C.IsSelfDual) (m : ℕ) (k : Kind)
    (e : Symp (Fin k.arity × B) F2) (he : ∀ j, blockFrame e j ∈ Symp.dual C.toStabCode.hat)
    (j : Fin k.arity) : blockFrame (colAct (colCircuit m k) e) j ∈ Symp.dual C.toStabCode.hat := by
  have hv := fun j => CSSCode.mem_dual_hat_toStabCode.1 (he j)
  cases k
  case H =>
    rw [blockFrame_colAct_H, mem_dual_hat_mk]
    exact ⟨hC ▸ (hv j).2, hC ▸ (hv j).1⟩
  case S =>
    rw [blockFrame_colAct_S, mem_dual_hat_mk]
    exact ⟨(hv j).1, add_mem (hv j).2 (Submodule.smul_mem _ _ (hC ▸ (hv j).1))⟩
  case cnot =>
    rw [blockFrame_colAct_cnot]
    split_ifs
    · rw [mem_dual_hat_mk]; exact ⟨(hv c0).1, add_mem (hv c0).2 (hv c1).2⟩
    · rw [mem_dual_hat_mk]; exact ⟨add_mem (hv c1).1 (hv c0).1, (hv c1).2⟩
  all_goals
    rw [colAct_colCircuit_of_trivial (by simp)]
    exact he j

end FTQCLean.Tower.CSS
