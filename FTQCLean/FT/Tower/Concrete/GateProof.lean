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

/-! ### Block-wise GPP and GCP -/

theorem add_add_add_self {ι : Type} (a b d : Symp ι F2) : a + d + (b + d) = a + b := by
  rw [show a + d + (b + d) = a + b + (d + d) by abel, symp_add_self, add_zero]

/-- **Block-wise GPP and GCP from the logical action and the error of the faults.** If the
output of a gate gadget is the logical action of the input plus an error `D φ` of the faults
with at most `s` errors on every block, the gadget satisfies block-wise GPP and GCP. -/
theorem blockGPP_GCP_of {Φ : Type} (k : Kind) (g : GateGadget (Fin k.arity × Fin 7) Φ)
    (D : Φ → Symp (Fin k.arity × Fin 7) F2) (hout : ∀ e φ, g.out e φ = wAct k e + D φ)
    (hD : ∀ φ, g.faults φ ≤ 1 → ∀ j, Symp.weight (blockFrame (D φ) j) ≤ g.faults φ) :
    IsBlockGPP g V 1 ∧ IsBlockGCP g V 1 (wAct k) := by
  have hwF : ∀ f : Fin k.arity → Symp (Fin 7) F2, ∀ r : Fin k.arity → ℕ,
      (∀ j, Symp.weight (f j) ≤ r j) → Symp.weight (gatherFrame f) ≤ ∑ j, r j := by
    intro f r hf
    rw [weight_eq_sum_blockFrame]
    exact sum_le_sum fun j _ => by rw [blockFrame_gatherFrame]; exact hf j
  refine ⟨fun r e φ hp hs j => ?_, fun r e l φ hl hd hs j => ?_⟩
  · choose f hf hfm using hp
    have hs1 : g.faults φ ≤ 1 := by omega
    refine ⟨blockFrame (wAct k (gatherFrame f)) j + blockFrame (D φ) j,
      (Symp.weight_add_le _ _).trans (add_le_add ((weight_blockFrame_wAct_le k _ j).trans
        (hwF f r hf)) (hD φ hs1 j)), ?_⟩
    rw [hout, blockFrame_add, add_add_add_self, ← blockFrame_add, ← wAct_add]
    exact blockFrame_wAct_mem_dual k (fun j' => by
      rw [blockFrame_add, blockFrame_gatherFrame]; exact hfm j') j
  · choose f hf hfm using hd
    have hs1 : g.faults φ ≤ 1 := by omega
    refine ⟨blockFrame (wAct k (gatherFrame f)) j + blockFrame (D φ) j,
      ((Symp.weight_add_le _ _).trans (add_le_add ((weight_blockFrame_wAct_le k _ j).trans
        (hwF f r hf)) (hD φ hs1 j))).trans hs, ?_⟩
    rw [hout, blockFrame_add, add_add_add_self, ← blockFrame_add, ← blockFrame_add, ← wAct_add,
      ← wAct_add]
    exact blockFrame_wAct_mem_V k (fun j' => by
      rw [blockFrame_add, blockFrame_add, blockFrame_gatherFrame]; exact hfm j') j

theorem gateTrack_zero_of_gate (k : Kind) (hk : ¬k.IsMeas) (hk' : ¬k.IsPrep)
    (ρ : (gateFrag k).Loc → F2) : gateTrack k 0 ρ = 0 := by
  unfold gateTrack
  rw [Concrete.extendInl_zero, frag_outFrame_zero, restrictInl_zero, zero_add]
  cases k <;> first | exact absurd trivial hk | exact absurd trivial hk' | rfl

/-- **The output of a gate gadget**: the logical action of the input plus the error of the
faults. -/
theorem gate_out (k : Kind) (hk : ¬k.IsMeas) (hk' : ¬k.IsPrep)
    (e : Symp (Fin k.arity × Fin 7) F2) (φ : (gateFrag k).Branch) :
    (steane.gateGadget k).out e φ = wAct k e + gateD k φ.1 := by
  change restrictInl ((gateFrag k).outFrame (extendInl e) φ.1) +
    gateTrack k 0 ((gateFrag k).flipIn (extendInl e) φ.1) = _
  have h := (gateFrag k).outFrame_add (extendInl e) 0 0 φ.1
  rw [add_zero, zero_add] at h
  rw [gateTrack_zero_of_gate k hk hk', add_zero, h, (gate_action k hk hk' e).1, restrictInl_add,
    restrictInl_extendInl, gateD]

theorem gateFaultOK_of_gate (k : Kind) (hk : ¬k.IsMeas) (hk' : ¬k.IsPrep) : gateFaultOK k := by
  cases k
  all_goals first
    | exact absurd trivial hk | exact absurd trivial hk'
    | exact gateFaultOK_wait | exact gateFaultOK_H | exact gateFaultOK_S | exact gateFaultOK_cnot

/-- **Block-wise GPP and GCP of the gate gadgets** for `t = 1`, with the logical action
`Concrete.wAct`: the field `Gadgets.IsFT.gate`. -/
theorem steane_gate (k : Kind) (hk : ¬k.IsMeas) (hk' : ¬k.IsPrep) :
    IsBlockGPP (steane.gateGadget k) V 1 ∧ IsBlockGCP (steane.gateGadget k) V 1 (wAct k) :=
  blockGPP_GCP_of k (steane.gateGadget k) (fun φ => gateD k φ.1) (gate_out k hk hk')
    (fun φ hφ j => gateD_weight k (gateFaultOK_of_gate k hk hk') φ.1 φ.2 hφ j)

end FTQCLean.Tower.Concrete
