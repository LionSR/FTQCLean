/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteanePrepAttempts
import FTQCLean.FT.Threshold.SteaneNestedRead

/-! # The outer zero encoder on seven fixed inner blocks

The nine outer operations use the seven-pair QICLean CNOT on the indicated
blocks. The five spectators in each layer have identity evolution. This
demonstration assumes these outer CNOT and idle locations are fault free. -/

open Finset Matrix QuantumCircuit Steane713.Ancilla.QIC Steane713.Syndrome
open Steane713.Syndrome.CNOT Steane713.Syndrome.PauliHistory

namespace Steane713.Ancilla.Preparation.Nested

abbrev Words := Wire → Word
abbrev Vector := Words → ℂ

noncomputable def inner := piKronecker fun _ : Wire => BareRead.Nested.encoder

def updated (g : Wire × Wire) (u : Words) : Words :=
  Function.update u g.2 (u g.2 + u g.1)

def step (g : Wire × Wire) (v : Vector) : Vector := fun u => v (updated g u)

/-- Reindexing the physical pair gate yields exactly the word permutation at
each fixed spectator configuration. The path is a native QICLean Kraus path. -/
theorem gate_row (p : Gate.ideal.circuit.Index) (v : State) (c t : Word) :
    (reindex (Gate.ideal.circuit.kraus KrausGate.ev p) *ᵥ v) (pack c t) =
      v (pack c (t+c)) := by
  rw [Gate.kraus_eq,Gate.matrix_ideal]
  have eq (y : Registers) : pack c t = (fun j : Bool × Wire =>
      if j.1 then y (true,j.2) + y (false,j.2) else y (false,j.2)) ↔ y = pack c (t+c) := by
    constructor
    · intro h
      funext ⟨b,j⟩
      have hc : c j = y (false,j) := congrFun h (false,j)
      have ht : t j = y (true,j) + y (false,j) := congrFun h (true,j)
      cases b <;> simp [pack,hc,ht,add_assoc,F2.add_self]
    · rintro rfl
      funext ⟨b,j⟩
      cases b <;> simp [pack,add_assoc,F2.add_self]
  simp [mulVec,dotProduct,Clifford.transversalCNOT,eq,ite_mul]

def place (g : Wire × Wire) (u : Words) (y : Registers) : Words :=
  Function.update (Function.update u g.1 (fun j => y (false,j))) g.2 (fun j => y (true,j))

theorem physical_step (p : Gate.ideal.circuit.Index) (g : Wire × Wire) (v : Vector) (u : Words) :
    (reindex (Gate.ideal.circuit.kraus KrausGate.ev p) *ᵥ (fun y => v (place g u y)))
      (pack (u g.1) (u g.2)) = step g v u := by
  rw [gate_row]
  simp [place,step,updated,pack,Pi.add_def]

private theorem pair_entry (b d : F2) (c t : Word) :
    bitKet b c * bitKet d (t+c) = bitKet b c * bitKet (d+b) t := by
  let p : Gate.ideal.circuit.Index := ⟨(onsite Gate.ideal.siteOp).index,()⟩
  have eq := gate_row p (basisPair (b,d)) c t
  rw [Gate.kraus_eq,Gate.matrix_ideal,cnot_basis] at eq
  exact eq.symm

theorem separate (g : Wire × Wire) (ne : g.1 ≠ g.2) (f : Wire → ℂ) :
    (∏ j, f j) = (∏ j ∈ (univ.erase g.2).erase g.1, f j) * (f g.1 * f g.2) := by
  rw [← prod_erase_mul univ f (mem_univ g.2),
    ← prod_erase_mul (univ.erase g.2) f (mem_erase.mpr ⟨ne,mem_univ _⟩),mul_assoc]

private theorem column_step (g : Wire × Wire) (ne : g.1 ≠ g.2) (u : Words) (x : Word) :
    inner (updated g u) x = inner u (xorTarget g x) := by
  change (∏ j, bitKet (x j) (updated g u j)) = ∏ j, bitKet (xorTarget g x j) (u j)
  rw [separate g ne,separate g ne]
  apply congrArg₂ (· * ·)
  · apply prod_congr rfl
    intro j hj
    have h := (mem_erase.mp (mem_erase.mp hj).2).1
    simp [updated,xorTarget,Function.update_of_ne h]
  · simpa [updated,xorTarget,Function.update_of_ne ne] using
      pair_entry (x g.1) (x g.2) (u g.1) (u g.2)

theorem encoded_step (g : Wire × Wire) (ne : g.1 ≠ g.2) (z : Ket) :
    step g (inner *ᵥ z) = inner *ᵥ (Clifford.cnot g.1 g.2 *ᵥ z) := by
  rw [mulVec_mulVec]
  funext u
  simp only [step,Matrix.mulVec,dotProduct]
  apply sum_congr rfl
  intro x _
  apply congrArg (· * z x)
  rw [column_step g ne,Matrix.mul_apply]
  change _ = ∑ y, inner u y * (if y = xorTarget g x then 1 else 0)
  simp [mul_ite]

def outer (v : Vector) : Vector := encoderGates.foldl (fun w g => step g w) v

theorem outer_encoder (z : Ket) : outer (inner *ᵥ z) = inner *ᵥ cnotLayer encoderGates z := by
  have fold (gs : List (Wire × Wire)) (hg : ∀ g ∈ gs, g.1 ≠ g.2) (k : Ket) :
      gs.foldl (fun w g => step g w) (inner *ᵥ k) =
        inner *ᵥ gs.foldl (fun w g => Clifford.cnot g.1 g.2 *ᵥ w) k := by
    induction gs generalizing k with
    | nil => rfl
    | cons g tail ih =>
      rw [List.foldl_cons,List.foldl_cons,encoded_step g (hg _ (List.mem_cons_self ..))]
      exact ih (fun i hi => hg _ (List.mem_cons_of_mem _ hi)) _
  exact (fold _ cnots_distinct z).trans (congrArg (inner *ᵥ ·) (physical_cnots _ cnots_distinct z))

def axis (j : Wire) : Axis := if j ∈ pivots then .phase else .bit

private theorem start : (fun u : Words => ∏ j, ideal (axis j) (u j)) =
    inner *ᵥ hadamards.col 0 := by
  rw [← col_mul_eq_mulVec_col]
  unfold inner hadamards
  rw [piKronecker_mul]
  funext u
  simp only [Matrix.col_apply,piKronecker_apply,Pi.zero_apply]
  apply prod_congr rfl
  intro j _
  have eq := ideal_encoded (axis j)
  rw [← BareRead.Nested.encoder_apply,basisKet,mulVec_single_one,← col_mul_eq_mulVec_col] at eq
  by_cases h : j ∈ pivots <;> simpa [axis,h,BareRead.basis] using congrFun eq (u j)

theorem twice_zero : outer (fun u : Words => ∏ j, ideal (axis j) (u j)) =
    BareRead.Nested.encodeTwice.col 0 := by
  rw [start,outer_encoder,encoder_ideal,BareRead.Nested.encodeTwice,col_mul_eq_mulVec_col]
  rfl

end Steane713.Ancilla.Preparation.Nested
