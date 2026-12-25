/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneOuterInstrument

/-! # Native labelled two-wire gates at all 49 verification locations

Here each signed pair label is fused into its actual physical CNOT matrix.
The complete noisy Kraus layer agrees on arbitrary joint inputs with the
post-gate insertion used by the factory instrument. -/

open Matrix Finset QuantumCircuit Steane713.Syndrome Steane713.Syndrome.CNOT
open Steane713.Ancilla.QIC Steane713.Ancilla.Preparation.Nested
open scoped Kronecker

namespace Steane713.Ancilla.Preparation.Outer

noncomputable def pairClock (A B : BareRead.Bank) :=
  onsite fun i => (Bare.matrix (A i) ⊗ₖ Bare.matrix (B i)) * checkCX

abbrev CheckPath (A B : Labels) := ∀ j, (pairClock (A j) (B j)).layer.Index

noncomputable def checkRows (A B : Labels) (p : CheckPath A B) : Matrix JointWords JointWords ℂ :=
  (piKronecker fun j => reindex ((pairClock (A j) (B j)).layer.kraus KrausGate.ev (p j))).submatrix
    weave weave

private theorem gate_entry (A B : Matrix F2 F2 ℂ) (u v : Cell) :
    ((A ⊗ₖ B) * checkCX) u v = A u.1 v.1 * B u.2 (v.2+v.1) := by
  have eq (c : Cell) : v = cx c ↔ c = cx v := by
    constructor <;> rintro rfl <;> simp
  rw [Matrix.mul_apply,sum_eq_single (cx v)]
  · rw [checkCX_entry,cx_cx,ite_eq_left rfl,mul_one]
    rfl
  · intro c _ ne
    simp [checkCX_entry,eq,ne]
  · simp

theorem pair_clock_entry (A B : BareRead.Bank) (p : (pairClock A B).layer.Index)
    (c t x y : Word) : reindex ((pairClock A B).layer.kraus KrausGate.ev p)
      (pack c t) (pack x y) = piKronecker (fun i => Bare.matrix (A i)) c x *
        piKronecker (fun i => Bare.matrix (B i)) t (y+x) := by
  have col : (pairClock A B).layer.kraus KrausGate.ev p =
      piKronecker (fun i => (Bare.matrix (A i) ⊗ₖ Bare.matrix (B i)) * checkCX) := onsite_kraus _ _
  simp only [col,CNOT.reindex,submatrix_apply,piKronecker_apply,gate_entry,prod_mul_distrib]
  rfl

def xor (w : JointWords) : JointWords := (w.1,w.2+w.1)

theorem xor_invol (w : JointWords) : xor (xor w) = w := by
  obtain ⟨u,v⟩ := w
  refine Prod.ext rfl ?_
  funext j i
  change v j i + u j i + u j i = _
  rw [add_assoc,F2.add_self,add_zero]

private theorem native_entry (A B : Labels) (p : CheckPath A B) (u v : JointWords) :
    checkRows A B p u v = leaves A u.1 v.1 * leaves B u.2 (xor v).2 := by
  unfold checkRows
  simp only [submatrix_apply,piKronecker_apply,weave,pair_clock_entry,leaves,prod_mul_distrib]
  rfl

private theorem ideal_entry (p : Wire → Gate.ideal.circuit.Index) (u v : JointWords) :
    pairRows p u v = if u = xor v then 1 else 0 := by
  have h := pair_rows p (Pi.single v 1) u.1 u.2
  rw [mulVec_single_one] at h
  have eq : xor u = v ↔ u = xor v :=
    ⟨fun e => (xor_invol u).symm.trans (congrArg xor e),
      fun e => (congrArg xor e).trans (xor_invol v)⟩
  change pairRows p u v = (Pi.single v 1 : JointVector) (xor u) at h
  simpa only [Pi.single_apply,eq] using h

theorem native_check (A B : Labels) (p : CheckPath A B) (q : Wire → Gate.ideal.circuit.Index) :
    checkRows A B p = (leaves A ⊗ₖ leaves B) * pairRows q := by
  ext u v
  rw [native_entry,Matrix.mul_apply,sum_eq_single (xor v)]
  · simp [ideal_entry,kroneckerMap_apply,xor]
  · intro j _ ne
    simp [ideal_entry,ne]
  · simp

noncomputable def physical (h : History) (p : Paths h) (a : Axis)
    (q : CheckPath (h.check false) (h.check true)) (r : FinishPath a (h.last false))
    (m : Words) (d : Old × Old → ℂ) : Vector := fun x =>
  ((finalRows a (h.last false) r ⊗ₖ BareRead.Nested.readTwice .bit (h.last true)) *ᵥ
    (checkRows (h.check false) (h.check true) q *ᵥ (prepBanks h p *ᵥ d))) (x,m)

theorem physical_eq (h : History) (p : Paths h) (a : Axis)
    (q : CheckPath (h.check false) (h.check true))
    (r : FinishPath a (h.last false)) (m : Words) (d : Old × Old → ℂ) :
    physical h p a q r m d = (d (oldPair h p) * lowerWeight h p *
      applyFrames (detectorFrame h) zero m) • applyFrames (outputFrame h a) (target a) := by
  let idealPath (_ : Wire) : Gate.ideal.circuit.Index := ⟨(onsite Gate.ideal.siteOp).index,()⟩
  rw [← branch_eq h p a idealPath r m d]
  unfold physical branch
  rw [native_check _ _ q idealPath]
  simp only [← mulVec_mulVec]

end Steane713.Ancilla.Preparation.Outer
