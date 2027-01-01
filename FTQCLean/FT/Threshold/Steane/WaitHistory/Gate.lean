/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.PauliHistory.Reduction

/-!
# Signed Pauli transport through resident H and CNOT columns

Both phases are retained. A CNOT conjugates both incoming words before its local
pair errors are inserted; a Hadamard leaves the other resident bank untouched.
-/

open Matrix Finset Steane713.Ancilla
open Steane713.Syndrome.CNOT Steane713.Syndrome.PauliHistory
open GateTeleportation (tensorBlock)

namespace Steane713.Syndrome.WaitHistory

abbrev Frames := Bool → Pauli Wire

noncomputable def applyPair (P : Frames) := errorOp (P false) (P true)

theorem pair_mul (P Q : Frames) (d : State) : applyPair (P*Q) d = applyPair P (applyPair Q d) := by
  change Pauli.toMatrix (Gadget.twoBlockPauli ((P false * Q false),(P true * Q true))) *ᵥ d = _
  rw [show ((P false * Q false),(P true * Q true)) = (P false,P true) * (Q false,Q true) from rfl,
    map_mul, map_mul, ← mulVec_mulVec]
  rfl

theorem pair_one (d : State) : applyPair 1 d = d := by
  change Pauli.toMatrix (Gadget.twoBlockPauli (1 : Pauli Wire × Pauli Wire)) *ᵥ d = _
  rw [map_one, map_one, one_mulVec]

inductive Gate
  | hadamard (bank : Bool)
  | cnot

def Gate.active : Gate → Bool → Bool
  | .hadamard b, c => b == c
  | .cnot, _ => true

def Gate.logical : Gate → (Bool → Normal) → Logical
  | .hadamard b, N => .h b (N b)
  | .cnot, N => .cx (N false) (N true)

noncomputable def Gate.ideal : Gate → EndPair
  | .hadamard b => bankMap b H.mulVecLin
  | .cnot => U.mulVecLin

def Gate.propagate : Gate → Frames → Frames
  | .hadamard b, P, c => if c = b then PauliAut.transversalH Wire (P c) else P c
  | .cnot, P, true => ⟨(P true).x + (P false).x,(P true).z,(P true).phase⟩
  | .cnot, P, false => ⟨(P false).x,(P false).z + (P true).z,(P false).phase⟩

theorem Gate.conjugate (g : Gate) (P : Frames) (d : State) :
    g.ideal (applyPair P d) = applyPair (g.propagate P) (g.ideal d) := by
  cases g with
  | cnot =>
    let T := Gadget.twoBlockPauli (P false,P true)
    have eq : PauliAut.transversalCNOT Wire T =
        Gadget.twoBlockPauli ((Gate.cnot.propagate P) false,(Gate.cnot.propagate P) true) := by
      ext j
      · obtain ⟨b,i⟩ := j; cases b <;> rfl
      · obtain ⟨b,i⟩ := j; cases b <;> rfl
      · rfl
    change U *ᵥ (Pauli.toMatrix T *ᵥ d) = _
    rw [mulVec_mulVec, Clifford.transversalCNOT_mul_toMatrix, eq, ← mulVec_mulVec]
    rfl
  | hadamard b =>
    have step (Q : Pauli Wire) (x : Ket) :
        H *ᵥ act Q x = act (PauliAut.transversalH Wire Q) (H *ᵥ x) := by
      rw [act, mulVec_mulVec, Clifford.transversalH_mul_toMatrix, ← mulVec_mulVec]
    apply LinearMap.congr_fun (product_ext ((Gate.hadamard b).ideal.comp (applyPair P))
      ((applyPair ((Gate.hadamard b).propagate P)).comp (Gate.hadamard b).ideal) _) d
    intro x y
    cases b <;> simp only [LinearMap.comp_apply, Gate.ideal, applyPair, Gate.propagate,
      bankMap, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, blocks_product,
      error_product, LinearMap.id_apply] <;>
      simp only [Matrix.mulVecLin_apply]
    · exact congrArg₂ tensorBlock (step _ _) rfl
    · exact congrArg₂ tensorBlock rfl (step _ _)

theorem Gate.prop_support (g : Gate) (P : Frames) (b : Bool) {S : Finset Wire}
    (h : ∀ c, g.active c → (P c).support ⊆ S) (hb : g.active b) :
    (g.propagate P b).support ⊆ S := by
  intro j hj
  by_contra outside
  have zero (c : Bool) (hc : g.active c) : (P c).x j = 0 ∧ (P c).z j = 0 := by
    have out : j ∉ (P c).support := fun e => outside (h c hc e)
    simpa only [GenPauli.mem_support, not_or, not_not] using out
  cases g with
  | hadamard c =>
    have eq : c = b := by simpa [Gate.active] using hb
    subst c
    have hz := zero b hb
    simp [Gate.propagate, Pauli.transversalHFun, hz] at hj
  | cnot =>
    have hx := zero false rfl
    have hy := zero true rfl
    cases b <;> simp [Gate.propagate, hx, hy] at hj

def Gate.errors (g : Gate) (v : Bool → Label) : Frames := fun b =>
  if g.active b then pauli (v b) else 1

noncomputable def Gate.physical (g : Gate) (v : Bool → Label) : EndPair :=
  (applyPair (g.errors v)).comp g.ideal

theorem Gate.logical_run (g : Gate) (N : Bool → Normal) (spectator : ∀ b, g.active b = false →
    N b = 1) (d : State) : (g.logical N).run d = applyPair (fun b => (N b).val) (g.ideal d) := by
  cases g with
  | cnot => rfl
  | hadamard b =>
    apply LinearMap.congr_fun (product_ext (Logical.h b (N b)).run
      ((applyPair (fun c => (N c).val)).comp (Gate.hadamard b).ideal) _) d
    intro x y
    cases b <;> simp only [Logical.run, Gate.ideal, bankMap, applyPair, LinearMap.comp_apply,
      Bool.false_eq_true, ite_false, ite_true, blocks_product, error_product, LinearMap.id_apply]
    · rw [spectator true rfl]
      simp [act]
    · rw [spectator false rfl]
      simp [act]

end Steane713.Syndrome.WaitHistory
