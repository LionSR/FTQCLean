/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Unencode.Marginal

/-!
# The output state of a faulted circuit with designated output qubits

For a circuit with designated output qubits (such as a tower of preparation and unencoding,
`Gadgets.Unenc.levW`) and Pauli faults `F` at its locations, this file defines the unnormalized
state of the output qubits left by the branches of the noisy circuit whose measurement record is
`s'` (`OutCirc.towerOut`): the sum over these branches of the noisy branch states
(`OutCirc.branchState`), traced onto the output qubits. Its trace is the probability of the noisy
record `s'`.

Every operation is Clifford and every fault a Pauli operator, so the noisy Kraus operator of a
branch is the final Pauli error times the ideal branch operator at the record shifted by the flip
of the faults (Delfosse–Paetznick, `arXiv:2304.05943`, Proposition 1;
`FlatCircuit.toFaultedQICCircuit_kraus_eq`). On the output qubits this gives
(`OutCirc.towerOut_eq`): the faulted output at the noisy record `s'` is the Pauli operator of the
final error at the output qubits, `outFrame 0 F`, conjugating the ideal output at the record
`s' + flip F`.

The tracking rule `fr` *prepares* the state `ρ` (`OutCirc.Prepares`) when, at every record `s`,
the ideal output corrected by the frame `fr s` is the probability of `s` times `ρ`. Then, after
the classical frame `fr s'` read from the noisy record, the faulted output is the probability of
the ideal record `s' + flip F` times `ρ` conjugated by the Pauli operator of the residual error
`OutCirc.residual fr F (s' + flip F)` (`OutCirc.towerOut_of_prepares`). This is the state-level
form of the output of preparation and unencoding with faults (Gottesman, `arXiv:1310.2984v3`,
Section 6, lines 449–502 and Theorem 1; Fawzi–Grospellier–Leverrier, `arXiv:1808.03821`,
Lemma 5): conditional on the noisy record, the output is the prepared state with the residual
error, and the law of the residual is a mixture over the ideal records.

## Main definitions

* `FTQCLean.Tower.OutCirc.branchState`, `FTQCLean.Tower.OutCirc.towerOut`: the unnormalized
  state of the faulted circuit at a noisy record, on all its qubits and on the output qubits.
* `FTQCLean.Tower.OutCirc.Prepares`: the corrected ideal output at every record is its
  probability times a fixed state.

## Main statements

* `FTQCLean.Tower.OutCirc.branchState_eq`: the faulted state is the ideal state at the shifted
  record, conjugated by the final error.
* `FTQCLean.Tower.OutCirc.towerOut_eq`: the faulted output is the ideal output at the shifted
  record, conjugated by the final error at the output qubits.
* `FTQCLean.Tower.OutCirc.towerOut_of_prepares`: for a tracking rule preparing `ρ`, the faulted
  output corrected by the frame of the noisy record is `ρ` with the residual error, weighted by
  the probability of the ideal record.
-/

open Matrix Finset FTQCLean.Semantics

namespace FTQCLean.Tower

section PauliConj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Conjugation by a Pauli operator depends only on its symplectic vector, not on its phase. -/
theorem pauli_conj_eq_of_toSymp_eq {P P' : Pauli ι} (h : P.toSymp = P'.toSymp)
    (A : Matrix (ι → F2) (ι → F2) ℂ) :
    Pauli.toMatrix P * A * (Pauli.toMatrix P)ᴴ =
      Pauli.toMatrix P' * A * (Pauli.toMatrix P')ᴴ := by
  have hx : P.x = P'.x := congrArg Symp.x h
  have hz : P.z = P'.z := congrArg Symp.z h
  ext t s
  rw [pauli_toMatrix_conj_apply, pauli_toMatrix_conj_apply, hx, hz]

/-- Two successive Pauli conjugations are the conjugation by the product. -/
theorem pauli_conj_conj (P P' : Pauli ι) (A : Matrix (ι → F2) (ι → F2) ℂ) :
    Pauli.toMatrix P * (Pauli.toMatrix P' * A * (Pauli.toMatrix P')ᴴ) * (Pauli.toMatrix P)ᴴ =
      Pauli.toMatrix (P * P') * A * (Pauli.toMatrix (P * P'))ᴴ := by
  rw [map_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end PauliConj

namespace OutCirc

variable {Out O : Type} [Fintype O] [DecidableEq O] (X : OutCirc Out O)

omit [Fintype O] [DecidableEq O] in
/-- **The state of the faulted circuit at a noisy record**, on all its qubits: with faults `F` at
the locations, the sum of the unnormalized states `K ρ₀ K†` of the branches of the noisy circuit
whose measurement record, recorded per location, is `s'`. -/
noncomputable def branchState (F : X.circ.Loc → Symp X.circ.Q F2) (s' : X.circ.Loc → F2) :
    Matrix (X.circ.Q → F2) (X.circ.Q → F2) ℂ :=
  ∑ p with X.circ.frag.locRecord
      (FlatCircuit.rawFaultedReadout X.circ.frag.flat (X.circ.frag.stepFault F) p) = s',
    (FlatCircuit.toFaultedQICCircuit X.circ.frag.flat (X.circ.frag.stepFault F)).kraus
        StabGate.ev p * (Matrix.pureProj (Pi.single 0 1)) *
      ((FlatCircuit.toFaultedQICCircuit X.circ.frag.flat (X.circ.frag.stepFault F)).kraus
        StabGate.ev p)ᴴ

/-- **The output state of the faulted circuit at a noisy record**: the state of the faulted
circuit at the noisy record `s'` (`OutCirc.branchState`), traced onto the output qubits. -/
noncomputable def towerOut (F : X.circ.Loc → Symp X.circ.Q F2) (s' : X.circ.Loc → F2) :
    Matrix (O → F2) (O → F2) ℂ :=
  outTrace X.out (X.branchState F s')

omit [Fintype O] [DecidableEq O] in
/-- **The state of the faulted circuit is the ideal state conjugated by the final error**
(Delfosse–Paetznick, `arXiv:2304.05943`, Proposition 1, through
`FlatCircuit.toFaultedQICCircuit_kraus_eq`): with faults `F`, the state of the circuit at the
noisy record `s'` is the ideal state at the record `s' + flip F`, conjugated by the Pauli
operator of the final error. -/
theorem branchState_eq (F : X.circ.Loc → Symp X.circ.Q F2) (s' : X.circ.Loc → F2) :
    X.branchState F s' =
      Pauli.toMatrix (X.circ.frag.flat.cumErr (X.circ.frag.stepFault F) (Fin.last _)) *
        X.circ.frag.recState (s' + X.circ.frag.flip F) *
        (Pauli.toMatrix (X.circ.frag.flat.cumErr (X.circ.frag.stepFault F) (Fin.last _)))ᴴ := by
  set P := X.circ.frag
  set E := P.flat.cumErr (P.stepFault F) (Fin.last _)
  set sh := P.flat.recordShift (P.stepFault F) 0
  let g : (Fin P.flat.numMeas → F2) → Matrix (X.circ.Q → F2) (X.circ.Q → F2) ℂ := fun r =>
    if P.locRecord r = s' then
      Pauli.toMatrix E * FlatCircuit.branchOp P.flat (r + sh) * (Matrix.pureProj (Pi.single 0 1)) *
        (Pauli.toMatrix E * FlatCircuit.branchOp P.flat (r + sh))ᴴ else 0
  rw [branchState, sum_filter]
  calc _ = ∑ p, g (FlatCircuit.rawFaultedReadout P.flat (P.stepFault F) p) :=
        sum_congr rfl fun p _ => by rw [FlatCircuit.toFaultedQICCircuit_kraus_eq]
    _ = ∑ r, g r := (FlatCircuit.rawFaultedReadout_bijective _ _).sum_comp g
    _ = ∑ r, if P.locRecord r = s' + P.flip F then
          Pauli.toMatrix E * (FlatCircuit.branchOp P.flat r * (Matrix.pureProj (Pi.single 0 1)) *
            (FlatCircuit.branchOp P.flat r)ᴴ) * (Pauli.toMatrix E)ᴴ else 0 := by
        refine Fintype.sum_equiv (Equiv.addRight sh) _ _ fun r => ?_
        have hrec : P.locRecord (r + sh) = P.locRecord r + P.flip F := by
          rw [P.locRecord_add]; rfl
        simp only [g, Equiv.coe_addRight, hrec, add_left_inj, Matrix.conjTranspose_mul,
          Matrix.mul_assoc]
    _ = _ := by
        rw [Frag.recState, sum_filter, Finset.mul_sum, Finset.sum_mul]
        exact sum_congr rfl fun r _ => by split_ifs <;> first | rfl | simp

/-- **The faulted output is the ideal output conjugated by the final error** (Delfosse–Paetznick,
`arXiv:2304.05943`, Proposition 1, through `FlatCircuit.toFaultedQICCircuit_kraus_eq`): with
faults `F`, the output state at the noisy record `s'` is the ideal output state at the record
`s' + flip F`, conjugated by the Pauli operator of the final error `outFrame 0 F` restricted to
the output qubits. -/
theorem towerOut_eq (F : X.circ.Loc → Symp X.circ.Q F2) (s' : X.circ.Loc → F2) :
    X.towerOut F s' =
      Pauli.toMatrix (GenPauli.ofSymp (Symp.comap X.out (X.circ.frag.outFrame 0 F)) : Pauli O) *
        outTrace X.out (X.circ.frag.recState (s' + X.circ.frag.flip F)) *
        (Pauli.toMatrix
          (GenPauli.ofSymp (Symp.comap X.out (X.circ.frag.outFrame 0 F)) : Pauli O))ᴴ := by
  have hE : (X.circ.frag.flat.cumErr (X.circ.frag.stepFault F) (Fin.last _)).toSymp =
      X.circ.frag.outFrame 0 F := by
    rw [Frag.outFrame, Frag.stepFaultIn_zero]
  rw [towerOut, branchState_eq, outTrace_conj, hE]

/-- **A tracking rule prepares a state** `ρ` (Gottesman, `arXiv:1310.2984v3`, Section 6,
lines 449–502; Fawzi–Grospellier–Leverrier, `arXiv:1808.03821`, Lemma 5): at every record `s`
of the ideal circuit, the state left by `s` corrected by the frame `fr s` of the output qubits,
traced onto the output qubits, is the probability of `s` times `ρ`. At a record of probability
zero both sides vanish. -/
def Prepares (fr : (X.circ.Loc → F2) → Symp O F2) (ρ : Matrix (O → F2) (O → F2) ℂ) : Prop :=
  ∀ s, outTrace X.out (X.outState fr s) = (X.circ.frag.recLaw s : ℂ) • ρ

/-- **The output of a faulted circuit whose tracking rule prepares `ρ`** (Gottesman,
`arXiv:1310.2984v3`, Section 6, lines 449–502; Fawzi–Grospellier–Leverrier, `arXiv:1808.03821`,
Lemma 5): with faults `F`, the output state at the noisy record `s'`, corrected by the frame
`fr s'` read from it, is the probability of the ideal record `s' + flip F` times `ρ` conjugated by
the Pauli operator of the residual error `residual fr F (s' + flip F)`. -/
theorem towerOut_of_prepares {fr : (X.circ.Loc → F2) → Symp O F2}
    {ρ : Matrix (O → F2) (O → F2) ℂ} (h : X.Prepares fr ρ) (F : X.circ.Loc → Symp X.circ.Q F2)
    (s' : X.circ.Loc → F2) :
    Pauli.toMatrix (GenPauli.ofSymp (fr s') : Pauli O) * X.towerOut F s' *
        (Pauli.toMatrix (GenPauli.ofSymp (fr s') : Pauli O))ᴴ =
      (X.circ.frag.recLaw (s' + X.circ.frag.flip F) : ℂ) •
        (Pauli.toMatrix
            (GenPauli.ofSymp (X.residual fr F (s' + X.circ.frag.flip F)) : Pauli O) * ρ *
          (Pauli.toMatrix
            (GenPauli.ofSymp (X.residual fr F (s' + X.circ.frag.flip F)) : Pauli O))ᴴ) := by
  have hs' : s' + X.circ.frag.flip F + X.circ.frag.flip F = s' := by
    rw [add_assoc, F2.vec_add_self, add_zero]
  have hp := h (s' + X.circ.frag.flip F)
  rw [outState, Frag.corrState, outTrace_conj, GenPauli.toSymp_ofSymp, comap_extendOut] at hp
  have hT : outTrace X.out (X.circ.frag.recState (s' + X.circ.frag.flip F)) =
      Pauli.toMatrix (GenPauli.ofSymp (fr (s' + X.circ.frag.flip F)) : Pauli O)⁻¹ *
        ((X.circ.frag.recLaw (s' + X.circ.frag.flip F) : ℂ) • ρ) *
        (Pauli.toMatrix (GenPauli.ofSymp (fr (s' + X.circ.frag.flip F)) : Pauli O)⁻¹)ᴴ := by
    rw [← hp, pauli_conj_conj, inv_mul_cancel, map_one]
    simp
  have hsymp : ((GenPauli.ofSymp (fr s') : Pauli O) *
      (GenPauli.ofSymp (Symp.comap X.out (X.circ.frag.outFrame 0 F)) : Pauli O) *
        (GenPauli.ofSymp (fr (s' + X.circ.frag.flip F)) : Pauli O)⁻¹).toSymp =
      (GenPauli.ofSymp (X.residual fr F (s' + X.circ.frag.flip F)) : Pauli O).toSymp := by
    simp only [GenPauli.toSymp_mul, GenPauli.toSymp_inv, GenPauli.toSymp_ofSymp,
      ZModModule.neg_eq_self, residual, hs']
    abel
  rw [towerOut_eq, hT, pauli_conj_conj, pauli_conj_conj, Matrix.mul_smul, Matrix.smul_mul,
    pauli_conj_eq_of_toSymp_eq hsymp ρ]

end OutCirc

end FTQCLean.Tower
