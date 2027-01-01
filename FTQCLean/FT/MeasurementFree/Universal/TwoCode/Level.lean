/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.TwoCode.Refine
import FTQCLean.FT.ExRec.Hilbert.CompiledECLevel
/-!
# One level of measurement-free fault tolerance under arbitrary block-local CP faults

Gottesman's Section 15.3.1: the measurements and the classical processing of the gadgets are
replaced by circuits without measurement acting on classical data kept in a repetition code, and
there is still a threshold. This file states the first level for the Steane code. The compiled
circuit `GSpec.compileMF` of a circuit of idles and `CNOT`s of any depth has, on every link, the
measurement-free Steane EC gadget of `FTQCLean.FT.MeasurementFree.Universal.Gadgets.SteaneEC` (`671`
locations): every record is written by `CNOT`s into seven bits (the repetition code of the record),
the syndrome is decoded and the correction applied by Pauli gates controlled bitwise by the copies,
and the verification of the ancillas is decided in the same way. No location is a measurement
(`MFSteane.mfGate_prim`); the only measurement is the final readout.

The faults are arbitrary: every faulty location, a reset or a gate on record bits included, is an
arbitrary trace-preserving CP map on its qubits and their environments.

## Main statements

* `ECGad.mf`: the measurement-free gadget as an EC gadget of the Steane code.
* `GSpec.levelReduces_compileMF`, `GSpec.statDist_le_compileMF` (**Section 15.3.1, one level,
  arbitrary block-local CP faults**): rate `q` on the measurement-free `FT(C)` is simulated by
  rate `C(1342 m + 7, 2) q²` on `C`; the outcome is within `(n + 2) C(1342 m + 7, 2) q²` of the
  ideal one.
* `statDist_le_cxIdleCx_mf`: a concrete instance.

## Restrictions

* One level. The compiled circuit has resets of single bits, `CNOT`s onto bits and Pauli gates
  controlled by fourteen bits, which are not locations of a circuit of idles and `CNOT`s: the
  tower needs the level reduction for circuits with classical wires in the repetition code.
* The preparations of the encoded ancilla blocks inside the verifications are single
  seven-qubit locations, as in `FTQCLean.FT.ExRec.Hilbert.Steane.VerifiedPrep`.
* Gates: idles and `CNOT`s on any input state; `t = 1`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5), Theorems 10.4, 12.5, 14.6.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace CompiledEC

open HilbertStrip Steane713 Hamming743 PauliFrame.TInjection PauliFrame.ECCircuit BlockCode Stab
  EnvSlice EnvCode DepthOne SteaneCh MFSteane

/-- **The measurement-free Steane EC gadget** (Section 15.3.1, Figure 15.5) as an EC gadget of
the Steane code: `671` locations, none a measurement. -/
noncomputable def ECGad.mf : ECGad where
  N := mfN
  gate := mfGate
  supp := mfSupp
  proj _ hl := isProj_mfGate hl
  loc _ hl k := mfGate_local hl k
  isECb e₀ f a0 F hloc hid p := isECb_mfChain e₀ f a0 F hloc hid p

theorem ECGad.mf_N : ECGad.mf.N = 671 := mfN_eq

namespace GSpec

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type} (D : GSpec B n Out)

/-- **The measurement-free compiled circuit `FT(C)`** (Section 15.3.1): every location of the
circuit of idles and `CNOT`s becomes the `7` locations of its transversal gadget, followed, for
every link leaving it, by the `671` locations of the measurement-free Steane EC gadget on the
qubits of the block of the link. The only measurement is the final readout. -/
noncomputable abbrev compileMF : ChCircuit (D.n1G ECGad.mf) (B × ECQ2 → F2) Out :=
  D.compileG ECGad.mf

/-- The qubits of each location of the measurement-free compiled circuit. -/
noncomputable abbrev blk1MF (p : Fin (D.n1G ECGad.mf + 2)) : Finset (B × ECQ2) :=
  D.blk1G ECGad.mf p

variable [Fintype Out] [DecidableEq Out]

/-- **One level of measurement-free fault tolerance under arbitrary block-local CP faults**
(Gottesman, Section 15.3.1 with Theorems 10.4, 14.6): noise of rate `q` on the measurement-free
compiled circuit is simulated by noise of rate `C(1342 m + 7, 2) q²` on the circuit, if every
location acts on at most `m` blocks. -/
theorem levelReduces_compileMF [Nonempty B] {m : ℕ} (hm : ∀ j, (D.blk j).card ≤ m)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (D.compileMF.noisyLocalAny D.blk1MF)
      (D.circuit.toCh.noisyLocalAny D.lay.blk) q ((1342 * m + 7).choose 2 * q ^ 2) := by
  have h := D.levelReduces_compileG ECGad.mf hm I hq
  rw [ECGad.mf_N, show 2 * m * 671 + 7 = 1342 * m + 7 by ring] at h
  exact h

/-- **The accuracy of the measurement-free compiled circuit** (Gottesman, Section 15.3.1, one
level): for every circuit of idles and `CNOT`s of any depth on blocks acted on at most `m` at a
time, any input state and any classical post-processing of the final readout, and every
adversarial block-local CP noise of rate at most `q` on the measurement-free `FT(C)` (transversal
gadgets; on every link the Steane EC gadget with verified ancillas in which every record is
copied coherently into seven bits and the corrections are controlled bitwise by the copies), the
outcome distribution is within `(n + 2) C(1342 m + 7, 2) q²` of the ideal one. -/
theorem statDist_le_compileMF [Nonempty B] {m : ℕ} (hm : ∀ j, (D.blk j).card ≤ m) {I : Type*}
    [Fintype I] (ν : AdvNoise (D.compileMF.noisyLocalAny D.blk1MF) I) {q : ℝ} (hq : 0 ≤ q)
    (hν : ∀ L, ν.rate L ≤ q) :
    statDist ν.out D.circuit.ideal ≤ (n + 2) * ((1342 * m + 7).choose 2 * q ^ 2) := by
  have h := D.statDist_le_compileG ECGad.mf hm ν hq hν
  rw [ECGad.mf_N, show 2 * m * 671 + 7 = 1342 * m + 7 by ring] at h
  exact h

end GSpec

/-- **A concrete instance of one level of measurement-free fault tolerance**: for the
measurement-free compilation of `cxIdleCx` (two `CNOT`s separated by an idle on two blocks, four
measurement-free EC gadgets of `671` locations), every adversarial block-local CP noise of rate
at most `q` gives an outcome distribution within `3 · C(2691, 2) · q²` of the ideal one. -/
theorem statDist_le_cxIdleCx_mf {I : Type*} [Fintype I]
    (ν : AdvNoise (cxIdleCx.compileMF.noisyLocalAny cxIdleCx.blk1MF) I) {q : ℝ} (hq : 0 ≤ q)
    (hν : ∀ L, ν.rate L ≤ q) :
    statDist ν.out cxIdleCx.circuit.ideal ≤ 3 * (Nat.choose 2691 2 * q ^ 2) := by
  have h := cxIdleCx.statDist_le_compileMF cxIdleCx_blk_card ν hq hν
  rw [show 1342 * 2 + 7 = 2691 from rfl, Nat.cast_one, show (1 : ℝ) + 2 = 3 by norm_num] at h
  exact h

end CompiledEC

end HilbertMB
