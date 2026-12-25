/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.CrFinal
import FTQCLean.FT.Universal.ParBook
import FTQCLean.FT.MeasurementFree.CPTransfer

/-!
# The threshold theorem without intermediate measurements, with CP faults

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.3.1 with
Theorem 10.4: a universal fault-tolerant protocol in which the only measurements are at the end
of the computation, under adversarial noise with block-local CP faults.

The protocol is the measurement-free form (`QSpec.MFReal`) of the fault-tolerant circuits of
`FProg.threshold_gateSet_wait` and `CRec.threshold_adaptive`: the concatenated Steane code with
distilled magic states, every measurement of error correction, of state preparation, of
distillation and of magic-state injection replaced by a unitary writing the outcome into a
fresh qubit, and every classically controlled correction replaced by a coherently controlled
gate. The threshold rate and the size are unchanged; the locations are the same.

The classical processing is flawless, as in Definition 10.1, item 5 (L8079–8083), and it is done
coherently on noiseless qubits, as in Definition 15.2 (L15539–15540). The record qubits carry no
wait location and are not disturbed by the gates they control, apart from arbitrary phase errors;
the decoding of a syndrome and the choice of a correction are one coherently controlled gate on
arbitrarily many record qubits, whose fault acts on its target and sees the gate selected. The
fault-tolerant classical circuits of Section 15.3.1 on repetition-encoded bits (Figures 15.4,
15.5), with faults at every gate and wait, are in `MFKit.threshold_gateSet` and
`MFKit.threshold_adaptive`.

## Main definitions

* `QSpec.mfNoisy`: the measurement-free form of a circuit as a noisy circuit.
* `FProg.mfNoisyW`, `CRec.mfNoisyC`: the measurement-free fault-tolerant circuits.

## Main statements

* `QSpec.mfNoisy_realizedIn_noisyJoint`, `QSpec.exists_advNoise_of_mf`: adversarial noise on the
  measurement-free form is adversarial noise with the same rates on the circuit with
  measurements.
* `FProg.threshold_gateSet_wait_mf`: the threshold theorem without intermediate measurements
  for circuits over a finite gate set.
* `CRec.threshold_adaptive_mf`: the same for ideal adaptive circuits.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip CSSTower MTower MInj DistillTower MagicRealize CDist

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [Fintype Out]
  [DecidableEq Out]

/-- **The measurement-free form of a circuit under noise**: no measurement before the end,
block-local CP faults at every location (`QSpec.MFReal`), the qubits and their environments
starting in an arbitrary joint state and the record qubits in `|0⟩`. -/
noncomputable def QSpec.mfNoisy (A : QSpec Q n Out) (h : A.ResetFirst) :
    NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out where
  Real F := A.MFReal F
  out r := r.out
  ideal := A.circuit.ideal
  isProbDist_out r := r.isProbDist_out
  isProbDist_ideal := A.circuit.isProbDist_ideal
  out_empty r := by
    obtain ⟨r', hr'⟩ := r.exists_joint
    rw [← hr']
    exact (A.noisyJoint h).out_empty r'

/-- **The noise of the measurement-free form is noise from joint initial states** of the circuit
with measurements, with the same fault path (Section 15.3.1). -/
theorem QSpec.mfNoisy_realizedIn_noisyJoint {A : QSpec Q n Out} (h : A.ResetFirst) :
    (A.mfNoisy h).RealizedIn (A.noisyJoint h) :=
  fun _ r => QSpec.MFReal.exists_joint r

/-- **Adversarial noise on the measurement-free form is adversarial noise on the circuit with
measurements**, with the same fault paths, the same rates and the same outcome distribution
(Section 15.3.1). -/
theorem QSpec.exists_advNoise_of_mf {A : QSpec Q n Out} (h : A.ResetFirst) {I : Type}
    [Fintype I] (ν : AdvNoise (A.mfNoisy h) I) :
    ∃ ν' : AdvNoise (A.noisyJoint h) I, ν'.out = ν.out ∧ ν'.rate = ν.rate :=
  (QSpec.mfNoisy_realizedIn_noisyJoint h).exists_advNoise ν

namespace FProg

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The measurement-free fault-tolerant circuit of a word under noise**: the fault-tolerant
circuit with wait locations `ftW gl r l` with every measurement replaced by a unitary onto a
fresh record qubit and every classically controlled gate by a coherently controlled one. -/
noncomputable def mfNoisyW (gl : List (RGate ι)) (r l : ℕ) :
    NoisyCircuit.{0, 0, 1} (Fin ((ftW gl r l).n + 2)) (ι → F2) :=
  (ftW gl r l).spec.mfNoisy (resetFirst_ftW gl r l)

/-- **The threshold theorem without intermediate measurements, with CP faults** (Section 15.3.1
with Theorem 10.4 and Section 15.1.1). For a finite family of gates there is a constant `K`
such that for every rate `p` below `wThreshold`, every circuit `c` of gates of the family
applied to `|0…0⟩` and followed by the measurement of every qubit, and every `ε > 0`, there are
a Clifford + `T` word `gl` and numbers `r`, `l` such that the measurement-free form of the
fault-tolerant circuit `ftW gl r l` (no measurement before the end, coherently controlled
corrections in error correction, state preparation, distillation and magic-state injection),
under every adversarial noise of rate at most `p` at every location with block-local CP faults,
gives a distribution of the final measurement within `ε` of the outcome law of `c`; the circuit
is in time steps, no qubit other than a record qubit is idle, and it has at most
`K T ^ 2 log (2 + T / ε) ^ 36` locations, `T = n + 2 m`.

**Scope restriction:** as `threshold_gateSet_wait`.

As in Definitions 10.1, item 5 (L8079–8083), and 15.2 (L15539–15540), the classical processing
is flawless and done coherently on noiseless qubits: record qubits carry no wait location and are
not disturbed by the gates they control (phase errors aside); a correction is one gate controlled
coherently by arbitrarily many record qubits, whose fault acts on its target. The fault-tolerant
classical circuits of Section 15.3.1 (repetition code, Figures 15.4, 15.5) are in
`MFKit.threshold_gateSet`. -/
theorem threshold_gateSet_wait_mf {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)]
    [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ K : ℝ, ∀ {p : ℝ}, 0 ≤ p → p < wThreshold →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (c : List (Σ g, κ g ↪ ι))
        {ε : ℝ}, 0 < ε → ∃ (gl : List (RGate ι)) (r l : ℕ),
          (ftW gl r l).spec.IsSched (ftW gl r l).time ∧
          (ftW gl r l).spec.IsFull (ftW gl r l).time ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (mfNoisyW gl r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε) ∧
          (ftSizeW gl r l : ℝ) ≤ wBound K 36 (c.length + 2 * Fintype.card ι) ε := by
  obtain ⟨K, hK⟩ := threshold_gateSet_wait U
  refine ⟨K, fun {p} hp0 hp ι _ _ _ c ε hε => ?_⟩
  obtain ⟨gl, r, l, hS, hF, herr, hsize⟩ := hK hp0 hp c hε
  exact ⟨gl, r, l, hS, hF,
    (QSpec.mfNoisy_realizedIn_noisyJoint (resetFirst_ftW gl r l)).statDist_le herr, hsize⟩

end FProg

end MemTower

end HilbertMB

namespace CRec

open HilbertMB HilbertMB.MemTower HilbertMB.MemTower.FProg HilbertStrip CSSTower MTower MInj
  DistillTower MagicRealize CDist

variable {K : Type} [Fintype K] [DecidableEq K] {κ A : K → Type} [∀ k, Fintype (κ k)]
  [∀ k, DecidableEq (κ k)] [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
  [∀ k, Nonempty (κ k)]

/-- **The measurement-free fault-tolerant circuit of an ideal adaptive circuit under noise**:
the circuit `ftC c w r l` with every measurement replaced by a unitary onto a fresh record
qubit and every classically controlled gate by a coherently controlled one. -/
noncomputable def mfNoisyC {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R]
    [DecidableEq R] (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k))) (r l : ℕ) :
    NoisyCircuit.{0, 0, 1} (Fin ((ftC c w r l).n + 2)) (ι ⊕ R → F2) :=
  (ftC c w r l).spec.mfNoisy (resetFirst_ftA _ _ _ r l)

/-- **The threshold theorem without intermediate measurements for ideal adaptive circuits, with
CP faults** (Section 15.3.1 with Theorem 10.4). As `threshold_adaptive`, with the same family of
protocols `F_l(c) = ftC c (w l) l l`: below the threshold rate, for every ideal adaptive circuit
(measurements at any time, the next gate an arbitrary function of the earlier outcomes) and every
`ε > 0` there is an `l₀` such that for every `l ≥ l₀` the measurement-free form of `F_l(c)`, under
every adversarial noise of rate at most `p` at every location with block-local CP faults, gives at
its final measurement the outcomes and records of the circuit within `ε`, and `F_(l₀)(c)` has at
most `K T log (2 + T / ε) ^ 28` locations.

**Scope restriction:** as `threshold_adaptive`.

As in Definitions 10.1, item 5 (L8079–8083), and 15.2 (L15539–15540), the record qubits are a
noiseless classical register in quantum form, and the controller of the adaptive circuit is one
coherently controlled gate per decision. The fault-tolerant classical processing of
Section 15.3.1 is in `MFKit.threshold_adaptive`. -/
theorem threshold_adaptive_mf (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∃ (w : ℕ → ∀ k, List (RGate (κ k ⊕ A k))) (Kc : ℝ), ∀ {p : ℝ}, 0 ≤ p → p < wThreshold →
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : ACircuit κ A ι R) {ε : ℝ}, 0 < ε → ∃ l₀ : ℕ,
          (∀ l, l₀ ≤ l → (ftC c (w l) l l).spec.IsSched (ftC c (w l) l l).time ∧
            (ftC c (w l) l l).spec.IsFull (ftC c (w l) l l).time ∧
            ∀ {I : Type} [Fintype I] (ν : AdvNoise (mfNoisyC c (w l) l l) I),
              (∀ L, ν.rate L ≤ p) → statDist ν.out (aLaw V c) ≤ ε) ∧
          (ftSizeC c (w l₀) l₀ l₀ : ℝ) ≤ polyBound Kc 28 c.size ε := by
  obtain ⟨w, Kc, hK⟩ := threshold_adaptive V
  refine ⟨w, Kc, fun {p} hp0 hp ι R _ _ _ _ _ c ε hε => ?_⟩
  obtain ⟨l₀, h, hsize⟩ := hK hp0 hp c hε
  refine ⟨l₀, fun l hl => ?_, hsize⟩
  obtain ⟨hS, hF, herr⟩ := h l hl
  exact ⟨hS, hF,
    (QSpec.mfNoisy_realizedIn_noisyJoint (resetFirst_ftA _ _ _ l l)).statDist_le herr⟩

end CRec
