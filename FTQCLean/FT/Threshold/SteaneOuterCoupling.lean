/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneOuterEncoder

/-! # A physical 49-pair outer verification layer

Seven copies of the seven-pair QICLean CNOT execute simultaneously between
the fixed candidate and verifier banks. In each pair a single fault may
insert a Pauli on both endpoints. -/

open Matrix Finset QuantumCircuit Steane713.Syndrome Steane713.Syndrome.CNOT
open Steane713.Ancilla.QIC Steane713.Ancilla.Preparation.Nested

namespace Steane713.Ancilla.Preparation.Outer

abbrev JointWords := Words × Words
abbrev JointVector := JointWords → ℂ

def prodKet (a b : Vector) : JointVector := fun u => a u.1 * b u.2

def weave (u : JointWords) (j : Wire) := pack (u.1 j) (u.2 j)

noncomputable def pairRows (p : Wire → Gate.ideal.circuit.Index) : Matrix JointWords JointWords ℂ :=
  (piKronecker fun j => reindex (Gate.ideal.circuit.kraus KrausGate.ev (p j))).submatrix weave weave

theorem pair_rows (p : Wire → Gate.ideal.circuit.Index) (d : JointVector) (x y : Words) :
    (pairRows p *ᵥ d) (x,y) = d (x,y+x) := by
  classical
  have col (j : Wire) (u v : Word) :
      reindex (Gate.ideal.circuit.kraus KrausGate.ev (p j)) (pack (x j) (y j)) (pack u v) =
        if u = x j ∧ v = y j + x j then 1 else 0 := by
    have h := gate_row (p j) (Pi.single (pack u v) 1) (x j) (y j)
    rw [mulVec_single_one] at h
    have eq : pack (x j) (y j + x j) = pack u v ↔ u = x j ∧ v = y j + x j := by
      constructor
      · intro e
        exact ⟨funext fun i => (congrFun e (false,i)).symm,
          funext fun i => (congrFun e (true,i)).symm⟩
      · rintro ⟨rfl,rfl⟩; rfl
    simpa [Pi.single_apply,eq] using h
  have entry (w : JointWords) : pairRows p (x,y) w = if w = (x,y+x) then 1 else 0 := by
    simp only
        [pairRows,submatrix_apply,piKronecker_apply,weave,col,Fintype.prod_ite_zero,prod_const_one]
    have eq : (∀ j, w.1 j = x j ∧ w.2 j = y j+x j) ↔ w = (x,y+x) :=
      ⟨fun h => Prod.ext (funext fun j => (h j).1) (funext fun j => (h j).2),
        fun h j => ⟨congrFun (congrArg Prod.fst h) j,congrFun (congrArg Prod.snd h) j⟩⟩
    simp only [eq]
  simp [mulVec,dotProduct,entry,ite_mul]

def afterPair (E F : Frames) (b : Bool) : Frames := fun j =>
  WaitHistory.Gate.cnot.propagate (fun t => if t then F j else E j) b

theorem coupled_frames (p : Wire → Gate.ideal.circuit.Index) (E F : Frames) :
    pairRows p *ᵥ prodKet (applyFrames E zero) (applyFrames F zero) =
      prodKet (applyFrames (afterPair E F false) zero) (applyFrames (afterPair E F true) zero) := by
  funext ⟨x,y⟩
  rw [pair_rows]
  let c := afterPair E F false
  let t := afterPair E F true
  let u : Words := fun j => x j - (E j).x
  let v : Words := fun j => y j - (t j).x
  have shift : (fun j => (y+x) j - (F j).x) = v + u := by
    funext j
    change y j + x j - (F j).x = y j - ((F j).x + (E j).x) + (x j - (E j).x)
    abel_nf
    simp [two_mul,F2.vec_add_self]
  have coeff : (∏ j, Extraction.coefficient (E j) (x j)) *
      (∏ j, Extraction.coefficient (F j) ((y+x) j)) =
      (∏ j, Extraction.coefficient (c j) (x j)) * (∏ j, Extraction.coefficient (t j) (y j)) := by
    rw [← prod_mul_distrib,← prod_mul_distrib]
    exact prod_congr rfl fun j _ =>
      pair_phase (fun b => if b then F j else E j) (x j) (y j)
  dsimp only [prodKet,applyFrames]
  rw [shift,mul_mul_mul_comm,coeff,coupled_zero u v,mul_mul_mul_comm]
  rfl

end Steane713.Ancilla.Preparation.Outer
