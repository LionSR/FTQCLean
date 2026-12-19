/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MeasurementFree.CPModel

/-!
# Circuits without intermediate measurements under CP faults: deferred measurement

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.3.1 ("any
measurements can be safely delayed until the end of the computation").

A realization of the measurement-free form of a circuit `A : QSpec Q n Out`, with block-local
CP faults confined to the fault path `F`, has the outcome distribution of a realization of the
circuit with measurements and noiseless classical memory, with block-local CP faults seeing
the selected gate confined to the same fault path `F` (`QSpec.MFReal.exists_joint`). The fault of
a coherent measurement, an arbitrary CP map on the measured qubit, its environment and the
fresh cell, becomes a faulty instrument: its Kraus operators with the cell found in `b` report
the outcome `b`.

## Main definitions

* `QSpec.MFReal.vOp`, `vOutc`, `toView`: the realization with measurements.
* `QSpec.MFReal.cellBlock`: the block of a state at a configuration of the cells.

## Main statements

* `QSpec.MFReal.stateFrom_toView`: the classical-quantum state of the circuit with measurements
  at the memory `m` is the sum of the diagonal cell blocks of the measurement-free state over
  the cell configurations encoding `m`.
* `QSpec.MFReal.exists_joint`: the transfer of realizations.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

namespace QSpec

namespace MFReal

variable {A : QSpec Q n Out} {F : Finset (Fin (n + 2))}

/-- **The Kraus operators of the location with measurement**: the Kraus operator `k` of the
measurement-free location with the cell, initially in `|0⟩`, found in `b`. -/
def vOp (r : A.MFReal F) (j : Fin (n + 2))
    (g : (A.kind j).op.O → Matrix (Q → F2) (Q → F2) ℂ) (kb : r.I j × F2) :
    Matrix ((Q → F2) × (Q → r.Eb)) ((Q → F2) × (Q → r.Eb)) ℂ :=
  (r.op j g kb.1).submatrix (fun p => ((p.1, kb.2), p.2)) (fun p => ((p.1, 0), p.2))

/-- **The outcome reported by a Kraus operator of the location with measurement**: the bit
found in the cell for a measurement. -/
def vOutc (r : A.MFReal F) (j : Fin (n + 2))
    (g : (A.kind j).op.O → Matrix (Q → F2) (Q → F2) ℂ) (kb : r.I j × F2) :
    (A.kind j).op.O :=
  (A.kind j).outOf (r.lab j g kb.1) kb.2

-- SKEL unit=g15.mf_transfer size=S route=the (cell 0, cell 0) block of r.tp, entrywise
/-- The locations with measurement are trace preserving. -/
theorem vOp_tp (r : A.MFReal F) (j : Fin (n + 2)) (m : Q → F2) :
    ∑ kb, (r.vOp j (A.circuit.gate j m) kb)ᴴ * r.vOp j (A.circuit.gate j m) kb = 1 := by
  sorry

-- SKEL unit=g15.mf_transfer size=M route=r.ideal and cases on isMeas; env operator 0 at b ≠ 0
/-- Outside the fault path the locations with measurement are ideal. -/
theorem vOp_ideal (r : A.MFReal F) (j : Fin (n + 2)) (hj : j ∉ F) (m : Q → F2) :
    IdealCM (A.circuit.gateK j m) ⟨r.I j × F2, r.vOp j (A.circuit.gate j m)⟩
      (r.vOutc j (A.circuit.gate j m)) := by
  sorry

/-- The locations with measurement act on their qubits and the environments of these only. -/
theorem vOp_local (r : A.MFReal F) (j : Fin (n + 2)) (m : Q → F2) (kb : r.I j × F2) :
    IsBlockLocal (r.vOp j (A.circuit.gate j m) kb) (A.layout.blk j) :=
  r.loc_local j m kb.1 kb.2 0

/-- **The realization with measurements of a measurement-free realization**: block-local CP
faults seeing the selected gate, confined to the same fault path. The initial state of the
environment recorded in it is not used. -/
noncomputable def toView (r : A.MFReal F) :
    A.circuit.ViewLocalRealization A.layout.blk r.Eb F where
  env := vecMulVec (Pi.single (Classical.choice r.nonempty_env) 1)
    (star (Pi.single (Classical.choice r.nonempty_env) 1))
  env_psd := posSemidef_vecMulVec_self_star _
  env_trace := by simp [trace, vecMulVec_apply, Pi.single_apply]
  I j := r.I j × F2
  op := r.vOp
  outc := r.vOutc
  tp := r.vOp_tp
  ideal := r.vOp_ideal
  loc_local := r.vOp_local

/-- **The block of a state at the cell configuration `c`**: the unnormalized state of the qubits
and the environments when all cells are found in `c`. -/
def cellBlock (r : A.MFReal F) (ρ : Matrix r.Sp r.Sp ℂ) (c : Fin (n + 2) → F2) :
    Matrix ((Q → F2) × (Q → r.Eb)) ((Q → F2) × (Q → r.Eb)) ℂ :=
  ρ.submatrix (fun p => (p, c)) (fun p => (p, c))

-- SKEL unit=g15.mf_transfer size=S route=induction on t; kraus changes the cell t only
/-- **The cells of the locations not yet reached are in `|0⟩`.** -/
theorem state_eq_zero (r : A.MFReal F) (t : ℕ) (p p' : r.Sp) (i : Fin (n + 2))
    (hi : t ≤ i.val) (h : p.2 i ≠ 0 ∨ p'.2 i ≠ 0) : r.state t p p' = 0 := by
  sorry

-- SKEL unit=g15.mf_transfer size=M route=expand; state_eq_zero forces both cells t to 0; ph_norm
/-- **One location on the diagonal cell blocks**: the block at `c` after the location `t` is the
block at `c` with the cell `t` in `|0⟩`, acted on by the Kraus operators of the location with
measurement that find the cell in `c t`, for the instrument selected by the memory `c` encodes;
the phases cancel. -/
theorem cellBlock_state_succ (r : A.MFReal F) {t : ℕ} (ht : t < n + 2) (c : Fin (n + 2) → F2) :
    r.cellBlock (r.state (t + 1)) c =
      ∑ k, r.vOp ⟨t, ht⟩ (A.circuit.gate ⟨t, ht⟩ (A.cellMem t c)) (k, c ⟨t, ht⟩) *
        r.cellBlock (r.state t) (Function.update c ⟨t, ht⟩ 0) *
        (r.vOp ⟨t, ht⟩ (A.circuit.gate ⟨t, ht⟩ (A.cellMem t c)) (k, c ⟨t, ht⟩))ᴴ := by
  sorry

-- SKEL unit=g15.mf_transfer size=L route=induction on t; stateFrom_succ_of_lt, upd_outOf
/-- **Deferred measurement on states**: the classical-quantum state of the circuit with
measurements at the memory `m` is the sum of the diagonal cell blocks of the measurement-free
state over the cell configurations encoding `m`. -/
theorem stateFrom_toView (r : A.MFReal F) (t : ℕ) (m : Q → F2) :
    r.toView.toViewRealization.stateFrom r.init t m =
      ∑ c with A.cellMem t c = m, r.cellBlock (r.state t) c := by
  sorry

-- SKEL unit=g15.mf_transfer size=S route=stateFrom_toView at n + 2; sum over fibers of cellMem
/-- **Deferred measurement on outcome distributions.** -/
theorem outFrom_toView [DecidableEq Out] (r : A.MFReal F) :
    r.toView.toViewRealization.outFrom r.init = r.out := by
  sorry

/-- **Measurements can be delayed until the end under CP faults** (Section 15.3.1): a
realization of the measurement-free form of a circuit, with block-local CP faults confined to
`F`, has the outcome distribution of a realization of the circuit with measurements and
noiseless classical memory, with block-local CP faults seeing the selected gate confined to
`F`. -/
theorem exists_joint [DecidableEq Out] (r : A.MFReal F) :
    ∃ r' : A.circuit.JointRealization A.layout.blk F, r'.out = r.out := by
  refine ⟨⟨r.Eb, Unit, r.toView, r.init ⊗ₖ (1 : Matrix Unit Unit ℂ), ?_, ?_⟩, ?_⟩
  · exact r.init_psd.kronecker PosSemidef.one
  · rw [trace_kronecker, r.init_trace]
    simp
  · change r.toView.toViewRealization.outRef Unit _ = _
    rw [CMCircuit.ViewRealization.outRef_eq_outFrom, partialTraceRight_kronecker]
    simp only [trace_one, Fintype.card_unit, Nat.cast_one, one_smul]
    exact r.outFrom_toView

end MFReal

end QSpec

end MemTower

end HilbertMB
