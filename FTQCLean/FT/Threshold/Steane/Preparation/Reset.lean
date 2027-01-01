/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Factory.Consumed
import FTQCLean.FT.Threshold.Steane.BareExtraction.ReadCircuit

/-! # Overwrite live input wires at the native Steane factory

Each physical reset discards one old bit and prepares zero. The Kraus index
of a pair of simultaneous resets records the two discarded bits. A fault at
a preparation site is a signed Pauli after this reset, as in the existing
factory history. The old data can be entangled with unreset wires. -/

open Matrix Finset QuantumCircuit Steane713.Ancilla.QIC
open Steane713.Ancilla.FactoryHistory

namespace Steane713.Ancilla.Preparation

def resetPair : KrausFamily Cell Cell :=
  ⟨Cell, fun u => Matrix.of fun y x =>
    Matrix.single (0 : F2) u.1 (1 : ℂ) y.1 x.1 * Matrix.single (0 : F2) u.2 (1 : ℂ) y.2 x.2⟩

noncomputable def reset : PairLayer := Layer.ofOnsite fun _ => resetPair

def oldBits : reset.Index ≃ Joint where
  toFun p j := p.2 ⟨j,by simp [reset, Layer.ofOnsite]⟩
  invFun u := ⟨fun s => (notMem_empty _ s.property).elim,fun j => u j.val⟩
  right_inv _ := rfl
  left_inv _ := Prod.ext (funext fun s => (notMem_empty _ s.property).elim) rfl

private theorem reset_entry (u y x : Cell) : resetPair.op u y x =
    (if y = 0 then 1 else 0) * (if x = u then 1 else 0 : ℂ) := by
  have h (a b c : F2) : Matrix.single (0 : F2) a (1 : ℂ) b c =
      (if b = 0 then 1 else 0) * (if c = a then 1 else 0 : ℂ) := by
    simp only [Matrix.single_apply, @eq_comm _ (0 : F2), @eq_comm _ a, ite_and, ite_mul,
      one_mul, zero_mul]
  change Matrix.single (0 : F2) u.1 (1 : ℂ) y.1 x.1 * Matrix.single (0 : F2) u.2 (1 : ℂ) y.2 x.2 = _
  rw [h, h]
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, ite_and]
  split_ifs <;> simp

theorem reset_kraus (p : reset.Index) (d : JointKet) :
    reset.kraus KrausGate.ev p *ᵥ d = d (oldBits p) • product vacuum vacuum := by
  have column (i : init.Index) (y : Joint) :
      (if y = 0 then (1 : ℂ) else 0) = product vacuum vacuum y := by
    have val := congrFun (init_ket i) y
    unfold init at i val
    rw [Layer.kraus_ofOnsite] at val
    exact (Fintype.prod_ite_apply_eq y 0).symm.trans val
  unfold reset at p ⊢
  rw [Layer.kraus_ofOnsite]
  funext y
  change (∑ x, (∏ j, resetPair.op (oldBits p j) (y j) (x j)) * d x) = _
  have mat (x : Joint) : (∏ j, resetPair.op (oldBits p j) (y j) (x j)) =
      (if y = 0 then 1 else 0 : ℂ) * (if x = oldBits p then 1 else 0) := by
    simp only [reset_entry, prod_mul_distrib]
    exact congrArg₂ (· * ·) (Fintype.prod_ite_apply_eq y 0) (Fintype.prod_ite_apply_eq x
      (oldBits p))
  change _ = d (oldBits p) * product vacuum vacuum y
  rw [← column initIndex]
  simp_rw [mat]
  by_cases h : y = 0 <;> simp [h, ite_mul]

noncomputable def tail (h : History) :=
  (schedule (body h)).comp (Circuit.ofLayer measureLayer)

/-- The first layer directly overwrites the live candidate and verifier.
All preparation-site insertions remain at their original addresses in the body. -/
noncomputable def resetFactory (h : History) :
    Circuit geometry KrausGate PairSystem (fun _ => F2) :=
  .step reset fun _ => tail h

noncomputable def tailRecords (h : History) : (tail h).Index ≃ Word where
  toFun p := rawWith (body h) ⟨initIndex,p⟩
  invFun m := (pathWith (body h) m).2
  right_inv m := rawWith_pathWith _ m
  left_inv p := by
    have eq := (equivWith (body h)).left_inv ⟨initIndex,p⟩
    exact congrArg (fun i : (factoryWith (body h)).Index => i.2) eq

noncomputable def resetRecords (h : History) : (resetFactory h).Index ≃ Joint × Word :=
  (Equiv.sigmaEquivProd _ _).trans (oldBits.prodCongr (tailRecords h))

theorem reset_factory (h : History) (p : (resetFactory h).Index) (d : JointKet) :
    (resetFactory h).kraus KrausGate.ev p *ᵥ d =
      d ((resetRecords h p).1) • output h (resetRecords h p).2 := by
  obtain ⟨r,t⟩ := p
  change ((tail h).kraus KrausGate.ev t * reset.kraus KrausGate.ev r) *ᵥ d =
    d (oldBits r) • output h (tailRecords h t)
  rw [← mulVec_mulVec, reset_kraus, mulVec_smul]
  apply congrArg (d (oldBits r) • ·)
  have eq := FactoryHistory.kraus h ⟨initIndex,t⟩
  change ((tail h).kraus KrausGate.ev t * init.kraus KrausGate.ev initIndex).col _ = _ at eq
  rw [col_mul_eq_mulVec_col, init_ket] at eq
  exact eq.trans (output_eq h (tailRecords h t)).symm

end Steane713.Ancilla.Preparation
