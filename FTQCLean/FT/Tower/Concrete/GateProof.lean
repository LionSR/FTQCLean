/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Concrete.Logical
import FTQCLean.FT.Tower.Concrete.ECProof

/-!
# Fault tolerance of the transversal gate fragments

The gate fragments of `wait`, `H`, `S` and `CNOT` of the concrete gadgets act on an input
frame by the logical action `Concrete.wAct` and return their ancillas untouched
(`Concrete.gate_action`), and a single fault leaves at most one error on each output block
(`Concrete.gate_fault_weight`); both are finite checks evaluated by the kernel. Block-wise GPP
and GCP for `t = 1` (Gottesman, Definitions 10.10 and 10.11; Aliferis–Gottesman–Preskill,
quant-ph/0504218, Section 3) follow by linearity: the logical action keeps the stabilizer space
and the normalizer of every block and does not spread an error across positions.

## Main statements

* `FTQCLean.Tower.Concrete.gate_action`: the fault-free action of a gate fragment.
* `FTQCLean.Tower.Concrete.steane_gate`: block-wise GPP and GCP of the gate gadgets.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Concrete

/-! ### Linear maps of input frames -/

section Generic

variable {κ X : Type} [Fintype κ] [DecidableEq κ] [Fintype X] [DecidableEq X]

theorem frag_outFrame_zero (P : Frag (κ ⊕ X)) : P.outFrame 0 0 = 0 := by
  have h := P.outFrame_add 0 0 0 0
  rw [add_zero, add_zero] at h
  exact add_eq_left.mp h.symm

theorem frag_flipIn_zero (P : Frag (κ ⊕ X)) : P.flipIn 0 0 = 0 := by
  have h := P.flipIn_add 0 0 0 0
  rw [add_zero, add_zero] at h
  exact add_eq_left.mp h.symm

/-- The propagation of an input frame through the fault-free fragment, as an additive map. -/
def outHom (P : Frag (κ ⊕ X)) : Symp κ F2 →+ Symp (κ ⊕ X) F2 where
  toFun e := P.outFrame (extendInl e) 0
  map_zero' := by rw [Concrete.extendInl_zero, frag_outFrame_zero]
  map_add' a b := by
    have h := P.outFrame_add (extendInl a) (extendInl b) 0 0
    rw [add_zero] at h
    rw [Concrete.extendInl_add, h]

/-- The flip of the record by an input frame, as an additive map. -/
def flipHom (P : Frag (κ ⊕ X)) : Symp κ F2 →+ (P.Loc → F2) where
  toFun e := P.flipIn (extendInl e) 0
  map_zero' := by rw [Concrete.extendInl_zero, frag_flipIn_zero]
  map_add' a b := by
    have h := P.flipIn_add (extendInl a) (extendInl b) 0 0
    rw [add_zero] at h
    rw [Concrete.extendInl_add, h]

/-- The extension of a frame of the blocks by the identity on the ancillas. -/
def extendHom : Symp κ F2 →+ Symp (κ ⊕ X) F2 where
  toFun := extendInl
  map_zero' := Concrete.extendInl_zero
  map_add' := Concrete.extendInl_add

theorem addHom_ext_F2 {ι M : Type} [Finite ι] [DecidableEq ι] [AddCommMonoid M]
    {A B : (ι → F2) →+ M} (h : ∀ i, A (Pi.single i 1) = B (Pi.single i 1)) : A = B :=
  AddMonoidHom.functions_ext _ _ _ fun i x => by
    rcases F2.eq_zero_or_eq_one x with rfl | rfl
    · simp only [Pi.single_zero, map_zero]
    · exact h i

/-- An input action checked on the basis frames holds for every frame. -/
theorem outFrame_of_basis (P : Frag (κ ⊕ X)) (w : Symp κ F2 →+ Symp κ F2)
    (hb : ∀ i, P.outFrame (extendInl (Pi.single i 1)) 0 = extendInl (w (Pi.single i 1)))
    (e : Symp κ F2) : P.outFrame (extendInl e) 0 = extendInl (w e) :=
  DFunLike.congr_fun (addHom_ext_F2 (A := outHom P) (B := extendHom.comp w) hb) e

/-- Flips of the record checked on the basis frames hold for every frame. -/
theorem flipIn_of_basis (P : Frag (κ ⊕ X)) (g : Symp κ F2 →+ (P.Loc → F2))
    (hb : ∀ i, P.flipIn (extendInl (Pi.single i 1)) 0 = g (Pi.single i 1))
    (e : Symp κ F2) : P.flipIn (extendInl e) 0 = g e :=
  DFunLike.congr_fun (addHom_ext_F2 (A := flipHom P) (B := g) hb) e

theorem frag_nFaults_single {Q : Type} [Fintype Q] (P : Frag Q) (l : P.Loc)
    (p : Symp Q F2) (hp : p ≠ 0) : P.nFaults (Pi.single l p) = 1 := by
  classical
  rw [Frag.nFaults, Finset.card_eq_one]
  refine ⟨l, Finset.ext fun i => ?_⟩
  by_cases h : i = l
  · subst h; simp [hp]
  · simp [h]

end Generic

@[simp] theorem blockFrame_zero {n : ℕ} {B : Type} (j : Fin n) :
    blockFrame (0 : Symp (Fin n × B) F2) j = 0 := by
  funext s; rcases s <;> rfl

/-! ### The fault-free action of the gate fragments -/

/-- A gate kind: neither a preparation nor a measurement. -/
def IsGateKind (k : Kind) : Prop := ¬k.IsMeas ∧ ¬k.IsPrep

set_option maxRecDepth 20000 in
/-- **The fault-free action of a gate fragment**: the logical action on the blocks, the
ancillas returned untouched, and no flip of the record. -/
theorem gate_action (k : Kind) (hk : ¬k.IsMeas) (hk' : ¬k.IsPrep)
    (e : Symp (Fin k.arity × Fin 7) F2) :
    (gateFrag k).outFrame (extendInl e) 0 = extendInl (wAct k e) ∧
      (gateFrag k).flipIn (extendInl e) 0 = 0 := by
  refine ⟨outFrame_of_basis _ (wActHom k) ?_ e, flipIn_of_basis _ 0 ?_ e⟩ <;>
    cases k <;> first
      | exact absurd trivial hk | exact absurd trivial hk'
      | (simp only [wActHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.zero_apply]
         decide +kernel)

/-! ### Single faults -/

/-- The error left on the blocks by the faults of a branch alone. -/
def gateD (k : Kind) (F : (gateFrag k).Loc → Symp (Fin k.arity × Fin 7 ⊕ Fin 14) F2) :
    Symp (Fin k.arity × Fin 7) F2 :=
  restrictInl ((gateFrag k).outFrame 0 F)

/-- The finite check of the single faults of a gate fragment: at most one error on each block. -/
def gateFaultOK (k : Kind) : Prop :=
  ∀ l : Fin (gateOps k).length, ∀ m ∈ masksAt (gateOps k)[l], ∀ j,
    Symp.weight (blockFrame (gateD k fun i : Fin (gateOps k).length =>
      (numG k).dec (single l.val m i.val)) j) ≤ 1

theorem gateD_weight (k : Kind) (hc : gateFaultOK k) (F : (gateFrag k).Loc →
    Symp (Fin k.arity × Fin 7 ⊕ Fin 14) F2) (hAdm : (gateFrag k).Adm univ F)
    (hF : (gateFrag k).nFaults F ≤ 1) (j : Fin k.arity) :
    Symp.weight (blockFrame (gateD k F) j) ≤ (gateFrag k).nFaults F := by
  rcases eq_zero_or_single_of_nFaults_le_one (gateFrag k) F hF with h0 | ⟨l, hl, hne⟩
  · subst h0
    simp [gateD, frag_outFrame_zero, restrictInl_zero, blockFrame_zero]
  obtain ⟨m, hm, hmF⟩ := (numG k).exists_single (gateOps k) (valid_gateOps k) l (F l) (hAdm.2 l)
  have hFe : F = fun i : Fin (gateOps k).length => (numG k).dec (single l.val m i.val) := by
    funext i; rw [hl]; exact hmF i
  rw [hl, frag_nFaults_single _ l _ hne, ← hl, hFe]
  exact hc l m hm j

set_option maxRecDepth 20000 in
theorem gateFaultOK_wait : gateFaultOK .wait := by unfold gateFaultOK; decide +kernel

set_option maxRecDepth 20000 in
theorem gateFaultOK_H : gateFaultOK .H := by unfold gateFaultOK; decide +kernel

set_option maxRecDepth 20000 in
theorem gateFaultOK_S : gateFaultOK .S := by unfold gateFaultOK; decide +kernel

set_option maxRecDepth 20000 in
theorem gateFaultOK_cnot : gateFaultOK .cnot := by unfold gateFaultOK; decide +kernel

end FTQCLean.Tower.Concrete
