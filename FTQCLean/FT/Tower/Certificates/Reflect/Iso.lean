/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Certificates.Tableau.Logical

/-!
# Relabelling the locations of a fragment

Two fragments on the same qubits that perform the same operations in the same order differ only
in the names of their locations: a columnwise fragment, with locations `(b, i)`, and the
fragment of the same instruction list numbered by positions (`Reflect.Num.frag`), with locations
`Fin n`. An isomorphism of fragments (`Frag.Iso`) is a bijection of the locations that keeps the
operations and the time order. Everything defined from the operations in time order is then
transported along it, proved once here: the propagation of errors (`Frag.outFrame`,
`Frag.flipIn`), the branch operators (`Frag.locOp`), the record read by positions
(`Frag.posOfLoc`), the flat circuit (`Tableau.fragCirc`) and the detector-consistent records
(`Tableau.detRecords`). An isomorphism exists as soon as the lists of operations agree, which is
a finite check (`Frag.Iso.ofCodes`, through the decidable code `Op.code` of an operation).

The kernel checks of the reflection layer (`FTQCLean.FT.Tower.Certificates.Reflect.Num`,
`FTQCLean.FT.Tower.Certificates.Reflect.Cert`) run on numbered fragments; this file carries their
results to any fragment with the same operations.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 10.2 (a
gadget is a circuit: its locations are its operations in time order).

## Main definitions

* `FTQCLean.Tower.Op.code`: a decidable code of an operation.
* `FTQCLean.Tower.Frag.Iso`: an isomorphism of fragments.
* `FTQCLean.Tower.Frag.Iso.ofCodes`: the isomorphism of two fragments with the same operations.

## Main statements

* `FTQCLean.Tower.Frag.Iso.outFrame_eq`, `FTQCLean.Tower.Frag.Iso.flipIn_eq`,
  `FTQCLean.Tower.Frag.Iso.locOp_eq`, `FTQCLean.Tower.Frag.Iso.posRec_eq`,
  `FTQCLean.Tower.Frag.Iso.mem_detRecords_iff`: the transports.
-/

open Finset

namespace FTQCLean.Tower

namespace Op

variable {Q : Type}

/-- A code of an operation: its kind and the list of its qubits. -/
def code (o : Op Q) : Kind × List Q := (o.kind, List.ofFn o.qubit)

theorem code_injective : Function.Injective (code : Op Q → Kind × List Q) := by
  rintro ⟨k, q⟩ ⟨k', q'⟩ h
  simp only [code, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have : (q : Fin k.arity → Q) = q' := List.ofFn_injective h
  congr
  exact DFunLike.coe_injective this

end Op

namespace Frag

variable {Q : Type}

/-- **An isomorphism of fragments**: a bijection of the locations that keeps the operations and
the time order. -/
structure Iso (P P' : Frag Q) where
  /-- The bijection of the locations. -/
  e : P.Loc ≃ P'.Loc
  op_e : ∀ l, P'.op (e l) = P.op l
  order_e : P'.order = P.order.map e

namespace Iso

variable {P P' : Frag Q} (I : Iso P P')
include I

theorem getElem_order (i : ℕ) (h : i < P.order.length) :
    P'.order[i]'(by rw [I.order_e, List.length_map]; exact h) = I.e P.order[i] := by
  simp only [I.order_e, List.getElem_map]

theorem length_order : P'.order.length = P.order.length := by
  rw [I.order_e, List.length_map]

/-- **The propagation of errors is transported**: the final error. -/
theorem outFrame_eq [Fintype Q] [DecidableEq Q] (v : Symp Q F2) (F : P'.Loc → Symp Q F2) :
    P'.outFrame v F = P.outFrame v (F ∘ I.e) := by
  rw [Frag.outFrame_eq, Frag.outFrame_eq, I.order_e, List.foldl_map]
  congr 1
  funext u l
  simp only [errStep, I.op_e, Function.comp_apply]

/-- **The propagation of errors is transported**: the flips of the record. -/
theorem flipIn_eq [Fintype Q] [DecidableEq Q] (v : Symp Q F2) (F : P'.Loc → Symp Q F2)
    (l : P.Loc) : P'.flipIn v F (I.e l) = P.flipIn v (F ∘ I.e) l := by
  rw [Frag.flipIn_eq, Frag.flipIn_eq, I.op_e, Frag.errBefore, Frag.errBefore, I.order_e,
    List.takeWhile_map, List.foldl_map]
  have ht : List.takeWhile ((fun x => decide (x ≠ I.e l)) ∘ ⇑I.e) P.order =
      List.takeWhile (fun x => decide (x ≠ l)) P.order := by
    congr 1
    funext x
    simp only [Function.comp_apply, ne_eq, I.e.injective.eq_iff]
  have hs : (fun x y => errStep P'.op F x (I.e y)) = errStep P.op (F ∘ I.e) := by
    funext u x
    simp only [errStep, I.op_e, Function.comp_apply]
  rw [ht, hs]
  rfl

theorem flipIn_eq' [Fintype Q] [DecidableEq Q] (v : Symp Q F2) (F : P'.Loc → Symp Q F2) :
    P'.flipIn v F = fun l' => P.flipIn v (F ∘ I.e) (I.e.symm l') := by
  funext l'
  rw [← I.flipIn_eq, Equiv.apply_symm_apply]

/-- **The branch operators are transported.** -/
theorem locOp_eq [Fintype Q] [DecidableEq Q] (t : P'.Loc → F2) :
    P'.locOp t = P.locOp (t ∘ I.e) := by
  rw [Frag.locOp, Frag.locOp, I.order_e, List.map_map]
  congr 3
  funext l
  simp only [Function.comp_apply, I.op_e]

/-- **The record read by positions is transported.** -/
theorem posRec_eq (t : P'.Loc → F2) : Frag.posOfLoc P' t = Frag.posOfLoc P (t ∘ I.e) := by
  funext n
  unfold Frag.posOfLoc
  by_cases h : n < P.order.length
  · have h' : n < P'.order.length := I.length_order ▸ h
    simp only [h, h', ↓reduceDIte, I.getElem_order n h, Function.comp_apply]
  · have h' : ¬n < P'.order.length := I.length_order ▸ h
    simp only [h, h', ↓reduceDIte]

/-- **The flat circuit is transported.** -/
theorem fragCirc_eq [DecidableEq Q] (R : Type) [DecidableEq R] :
    Tableau.fragCirc P' R = Tableau.fragCirc P R := by
  rw [Tableau.fragCirc, Tableau.fragCirc, I.order_e, List.map_map]
  congr 1
  funext l
  simp only [Function.comp_apply, I.op_e]

/-- **The detector-consistent records are transported.** -/
theorem mem_detRecords_iff [Fintype Q] [DecidableEq Q] (R : Type) [Fintype R] [DecidableEq R]
    (S : List (Tableau.SPauli (Q ⊕ R))) (t : P'.Loc → F2) :
    t ∈ Tableau.detRecords P' R S ↔ t ∘ I.e ∈ Tableau.detRecords P R S := by
  simp only [Tableau.detRecords, Set.mem_ofPred_eq, I.fragCirc_eq, I.posRec_eq]

/-- **The isomorphism of two fragments with the same operations in the same order**: the
location at the position `i` of one fragment goes to the location at the position `i` of the
other. -/
def ofCodes [DecidableEq Q] (P P' : Frag Q)
    (h : P.order.map (fun l => (P.op l).code) = P'.order.map fun l => (P'.op l).code) :
    Iso P P' where
  e := (P.nodup.getEquivOfForallMemList P.order P.mem_order).symm.trans
    ((finCongr (by simpa using congrArg List.length h)).trans
      (P'.nodup.getEquivOfForallMemList P'.order P'.mem_order))
  op_e l := by
    obtain ⟨i, rfl⟩ := (P.nodup.getEquivOfForallMemList P.order P.mem_order).surjective l
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    simp only [Equiv.trans_apply, finCongr_apply,
      List.Nodup.getEquivOfForallMemList_apply, List.get_eq_getElem, Fin.val_cast]
    have hi : i.val < (P.order.map fun l => (P.op l).code).length := by simp
    have := List.getElem_of_eq h hi
    simp only [List.getElem_map] at this
    exact Op.code_injective this.symm
  order_e := by
    have hl : P'.order.length = P.order.length := by simpa using (congrArg List.length h).symm
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    simp only [List.getElem_map, Equiv.trans_apply, finCongr_apply,
      List.Nodup.getEquivOfForallMemList_apply, List.get_eq_getElem, Fin.val_cast]
    congr 1
    have := (P.nodup.getEquivOfForallMemList P.order P.mem_order).symm_apply_apply ⟨i, by
      simpa using h2⟩
    simp only [List.Nodup.getEquivOfForallMemList_apply, List.get_eq_getElem] at this
    rw [this]

end Iso

end Frag

end FTQCLean.Tower
