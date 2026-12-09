/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.UnencodeSoundState
import FTQCLean.FT.Tower.UnencodeOutput

/-!
# The residual of a `Z`-type input error on the states of the records

Every qubit of a fragment starts in `|0⟩`, which a Pauli error `v` of `Z` type fixes. This file
states, on the (unnormalized) state left by a record of locations (`Frag.recState`), what the
frame semantics does with such an error: the Pauli operator of the final error `outFrame v 0`
maps the state of the record shifted by the flip `flipIn v 0` to the state of the record
(`Frag.conj_recState_add_flipIn`). With a tracking rule `corr` applied as a Pauli correction to
the state of every record (`Frag.corrState`), the Pauli operator `Frag.frameConj`, whose
symplectic vector is `corr s + outFrame v 0 + corr (s + flipIn v 0)`, maps the corrected state of
the shifted record to the corrected state of the record (`Frag.conj_corrState_add_flipIn`). For
a circuit with designated output qubits and a tracking rule on them, its restriction to the
outputs is the residual of the input error without faults `OutCirc.stabTerm`
(`OutCirc.comap_toSymp_stabPauli`, `OutCirc.conj_outState_add_flipIn`).

This is the state-level content of the stabilizer hypothesis of the soundness of unencoding
(Gottesman, `arXiv:1310.2984v3`, Section 6, lines 449–502; Aliferis–Gottesman–Preskill,
`quant-ph/0504218`, §5): when the corrected output does not depend on the record, the residual of
a `Z`-type input error stabilizes it.

## Main definitions

* `FTQCLean.Tower.Frag.recState`: the unnormalized state left by a record of locations.
* `FTQCLean.Tower.Frag.corrState`: the state of a record corrected by a tracking rule.
* `FTQCLean.Tower.Frag.frameConj`: the Pauli operator carrying the corrected state of the
  shifted record to that of the record.
* `FTQCLean.Tower.OutCirc.stabPauli`: the same for a tracking rule on the output qubits.

## Main statements

* `FTQCLean.Tower.Frag.conj_recState_add_flipIn`: the final error of a `Z`-type input error maps
  the state of the shifted record to the state of the record.
* `FTQCLean.Tower.Frag.conj_corrState_add_flipIn`: the same for corrected states.
* `FTQCLean.Tower.OutCirc.conj_outState_add_flipIn`: the Pauli operator whose restriction to the
  outputs is `stabTerm` maps the corrected state of the shifted record to that of the record.

**Scope restriction (unencoding semantics):** the statements are on the state of all qubits; the
reduction to the output qubits is `FT/Tower/UnencodeMarginal.lean`, where the independence of
the corrected output from the record is a hypothesis. The stabilizer hypothesis of unencoding
does not rest on it at the levels above `0` (`FT/Tower/UnencodeStab.lean`). Recorded in
`docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Matrix Finset FTQCLean.Semantics

namespace FTQCLean.Tower

namespace Frag

variable {Q : Type} [Fintype Q] [DecidableEq Q] (P : Frag Q)

/-- **The state left by a record of locations**: the sum of the unnormalized branch states of
the flat records that the record of locations coarse-grains. -/
noncomputable def recState (s : P.Loc → F2) : Matrix (Q → F2) (Q → F2) ℂ :=
  ∑ r with P.locRecord r = s,
    FlatCircuit.branchOp P.flat r * ρ₀ * (FlatCircuit.branchOp P.flat r)ᴴ

/-- The ideal law of a record is the trace of its state. -/
theorem recLaw_eq_re_trace_recState (s : P.Loc → F2) :
    P.recLaw s = (P.recState s).trace.re := by
  simp [recLaw, recState, law, Matrix.trace_sum, Complex.re_sum]

/-- The flip of the record by an input error, as the flip of the flat record. -/
theorem flipIn_zero_eq_locRecord (v : Symp Q F2) :
    P.flipIn v 0 = P.locRecord (P.flat.pauliFlipVec 0 (GenPauli.ofSymp v : Pauli Q)) := by
  rw [flipIn, FlatCircuit.recordShift_eq_sum_pauliFlipVec, add_zero]
  congr 1
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · refine FlatCircuit.pauliFlipVec_congr _ _ ?_
    simp [stepFaultIn]
  · intro t _
    refine (FlatCircuit.pauliFlipVec_congr _ _ ?_).trans (FlatCircuit.pauliFlipVec_one _ _)
    simp [stepFaultIn, Fin.succ_ne_zero]

/-- **The final error of a `Z`-type input error on the states of the records** (Gottesman,
`1310.2984v3`, Section 6, lines 449–502; Delfosse–Paetznick, `2304.05943`, Proposition 1): the
Pauli operator `cliffordAut E` of the input error, whose symplectic vector is `outFrame v 0`,
maps the state of the record `s + flipIn v 0` to the state of `s`. -/
theorem conj_recState_add_flipIn {v : Symp Q F2} (hv : Symp.x v = 0) (s : P.Loc → F2) :
    Pauli.toMatrix (P.flat.cliffordAut (GenPauli.ofSymp v : Pauli Q)) *
        P.recState (s + P.flipIn v 0) *
        (Pauli.toMatrix (P.flat.cliffordAut (GenPauli.ofSymp v : Pauli Q)))ᴴ =
      P.recState s := by
  rw [P.flipIn_zero_eq_locRecord, recState, recState, sum_filter, sum_filter, Finset.mul_sum,
    Finset.sum_mul]
  refine (Fintype.sum_equiv (Equiv.addRight (P.flat.pauliFlipVec 0 (GenPauli.ofSymp v)))
    (fun r => if P.locRecord r = s then
      Pauli.toMatrix (P.flat.cliffordAut (GenPauli.ofSymp v : Pauli Q)) *
        (FlatCircuit.branchOp P.flat (r + P.flat.pauliFlipVec 0 (GenPauli.ofSymp v)) * ρ₀ *
          (FlatCircuit.branchOp P.flat (r + P.flat.pauliFlipVec 0 (GenPauli.ofSymp v)))ᴴ) *
        (Pauli.toMatrix (P.flat.cliffordAut (GenPauli.ofSymp v : Pauli Q)))ᴴ else 0) _
    fun r => ?_).symm.trans ?_
  · simp only [Equiv.coe_addRight, P.locRecord_add, add_left_inj]
    split_ifs <;> simp
  · exact sum_congr rfl fun r _ => by
      split_ifs
      · exact P.toMatrix_cliffordAut_conj_branch hv r
      · rfl

/-- **The state of a record corrected by a tracking rule** `corr`: conjugated by the Pauli
operator of `corr s`. -/
noncomputable def corrState (corr : (P.Loc → F2) → Symp Q F2) (s : P.Loc → F2) :
    Matrix (Q → F2) (Q → F2) ℂ :=
  Pauli.toMatrix (GenPauli.ofSymp (corr s) : Pauli Q) * P.recState s *
    (Pauli.toMatrix (GenPauli.ofSymp (corr s) : Pauli Q))ᴴ

/-- **The Pauli operator of a `Z`-type input error relative to a tracking rule**: the correction
of `s`, after the final error of `v`, after undoing the correction of `s + flipIn v 0`. -/
noncomputable def frameConj (corr : (P.Loc → F2) → Symp Q F2) (v : Symp Q F2)
    (s : P.Loc → F2) : Pauli Q :=
  GenPauli.ofSymp (corr s) * P.flat.cliffordAut (GenPauli.ofSymp v : Pauli Q) *
    (GenPauli.ofSymp (corr (s + P.flipIn v 0)) : Pauli Q)⁻¹

/-- The symplectic vector of `frameConj`. -/
theorem toSymp_frameConj (corr : (P.Loc → F2) → Symp Q F2) (v : Symp Q F2) (s : P.Loc → F2) :
    (P.frameConj corr v s).toSymp = corr s + P.outFrame v 0 + corr (s + P.flipIn v 0) := by
  rw [frameConj, GenPauli.toSymp_mul, GenPauli.toSymp_mul, GenPauli.toSymp_inv,
    GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp, toSymp_cliffordAut_ofSymp,
    ZModModule.neg_eq_self]

/-- **The residual of a `Z`-type input error on the corrected states**: `frameConj` maps the
corrected state of the record `s + flipIn v 0` to the corrected state of `s`. -/
theorem conj_corrState_add_flipIn (corr : (P.Loc → F2) → Symp Q F2) {v : Symp Q F2}
    (hv : Symp.x v = 0) (s : P.Loc → F2) :
    Pauli.toMatrix (P.frameConj corr v s) * P.corrState corr (s + P.flipIn v 0) *
        (Pauli.toMatrix (P.frameConj corr v s))ᴴ = P.corrState corr s := by
  have hu : (Pauli.toMatrix (GenPauli.ofSymp (corr (s + P.flipIn v 0)) : Pauli Q))ᴴ *
      Pauli.toMatrix (GenPauli.ofSymp (corr (s + P.flipIn v 0)) : Pauli Q) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 (Pauli.toMatrix_mem_unitaryGroup _)
  have hu' : ∀ M : Matrix (Q → F2) (Q → F2) ℂ,
      (Pauli.toMatrix (GenPauli.ofSymp (corr (s + P.flipIn v 0)) : Pauli Q))ᴴ *
        (Pauli.toMatrix (GenPauli.ofSymp (corr (s + P.flipIn v 0)) : Pauli Q) * M) = M :=
    fun M => by rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
  have h := P.conj_recState_add_flipIn hv s
  rw [frameConj, map_mul, map_mul, ← Pauli.conjTranspose_toMatrix, corrState, corrState, ← h]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hu']

end Frag

namespace OutCirc

variable {Out O : Type} (X : OutCirc Out O)

/-- The extension by zero of a frame of the output qubits to all qubits. -/
noncomputable def extendOut (e : Symp O F2) : Symp X.circ.Q F2 :=
  Symp.mk (Function.extend X.out (Symp.x e) 0) (Function.extend X.out (Symp.z e) 0)

theorem comap_extendOut (e : Symp O F2) : Symp.comap X.out (X.extendOut e) = e := by
  funext i
  rcases i with o | o
  · exact X.out.injective.extend_apply _ _ o
  · exact X.out.injective.extend_apply _ _ o

/-- The state of a record corrected by a tracking rule on the output qubits. -/
noncomputable def outState (fr : (X.circ.Loc → F2) → Symp O F2) (s : X.circ.Loc → F2) :
    Matrix (X.circ.Q → F2) (X.circ.Q → F2) ℂ :=
  X.circ.frag.corrState (fun r => X.extendOut (fr r)) s

/-- **The Pauli operator of the residual of a `Z`-type input error**, relative to a tracking rule
on the output qubits. -/
noncomputable def stabPauli (fr : (X.circ.Loc → F2) → Symp O F2) (v : Symp X.circ.Q F2)
    (s : X.circ.Loc → F2) : Pauli X.circ.Q :=
  X.circ.frag.frameConj (fun r => X.extendOut (fr r)) v s

/-- On the output qubits, `stabPauli` is the residual of the input error without faults. -/
theorem comap_toSymp_stabPauli (fr : (X.circ.Loc → F2) → Symp O F2) (v : Symp X.circ.Q F2)
    (s : X.circ.Loc → F2) :
    Symp.comap X.out (X.stabPauli fr v s).toSymp = X.stabTerm fr v s := by
  rw [stabPauli, Frag.toSymp_frameConj, map_add, map_add, comap_extendOut, comap_extendOut,
    stabTerm]
  abel

/-- **The residual of a `Z`-type input error on the corrected states** (Gottesman `1310.2984v3`,
Section 6, lines 449–502): the Pauli operator `stabPauli`, which is `stabTerm fr v s` on the
output qubits, maps the state of the record `s + flipIn v 0` corrected by `fr` to the corrected
state of `s`. -/
theorem conj_outState_add_flipIn (fr : (X.circ.Loc → F2) → Symp O F2) {v : Symp X.circ.Q F2}
    (hv : Symp.x v = 0) (s : X.circ.Loc → F2) :
    Pauli.toMatrix (X.stabPauli fr v s) * X.outState fr (s + X.circ.frag.flipIn v 0) *
        (Pauli.toMatrix (X.stabPauli fr v s))ᴴ = X.outState fr s :=
  X.circ.frag.conj_corrState_add_flipIn _ hv s

end OutCirc

end FTQCLean.Tower
