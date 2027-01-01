/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Measurement.GHZDoubleCheckTri7

/-!
# The double check with faults at every step, the final readout included

`GHZDoubleCheckTri7` proves that every single fault of the double check of Gidney–Shutty–Jones
(arXiv:2409.17595, §3 and the figure `cat-check-d3`) is detected or harmless, for faults before
the output readout. This file extends the fault model to **every** step of the circuit,
including the ideal output readout and the flip of the final outcome `Ȳ`
(`GHZDoubleCheck.MechFull`, `GHZDoubleCheck.ΛFull`), and computes the exact set of single faults
that flip the observable without flipping a detector.

The statement "detected or harmless" does not survive the extension, and the exceptions are
exactly the faults of the final readout (`GHZDoubleCheck.undetected_harmful_iff`):

* the flip of the final outcome `Ȳ` (`ro 26`);
* the 37 single-qubit faults `one t q τ` with `66 ≤ t ≤ 71` listed in `readoutFaults`, all on the
  data qubits, during the output readout: each is an `X` or `Z` on a data qubit (so it
  anticommutes with `Ȳ`) that commutes with every output face check still to be measured; right
  before the measurement of `Ȳ` these are all fourteen `X` and `Z` on the seven data qubits.

No fault before the output readout is among them (`GHZDoubleCheck.readoutStart_lt_of_exceptional`):
the check itself loses nothing, and the undetected logical errors are those of measuring the
output, which any readout of `Ȳ` without repetition has.

The circuit is the Clifford form of the figure (`S` in place of `T`); see the scope restriction of
`GHZDoubleCheckTri7` and `docs/paper-gaps/gsj24_transversal_hxy.tex`.

Source: C. Gidney, N. Shutty, C. Jones, *Magic state cultivation: growing T states as cheap as
CNOT gates*, arXiv:2409.17595, §3 and the figure `cat-check-d3`.
-/

open Matrix FTQCLean.Cert MaskFlip

namespace GHZDoubleCheck

/-- **The faults at every step** of the double check (Gidney–Shutty–Jones, arXiv:2409.17595, the
circuit noise of §4 restricted to one fault): any single-qubit Pauli before any of the `73`
steps, the two-qubit Paulis after the controlled-NOT gates, and the flip of any of the `27`
recorded outcomes. -/
inductive MechFull where
  /-- A single-qubit Pauli `τ` on qubit `q` before step `t ≤ 72`. -/
  | one (t : Fin 73) (q : Fin 13) (τ : SinglePauliType) : MechFull
  /-- The two-qubit Pauli `a ⊗ b` on the control and target of the `k`-th controlled-NOT gate,
  right after it. -/
  | two (k : Fin 24) (a b : Option SinglePauliType) : MechFull
  /-- The flip of the recorded outcome `m`. -/
  | ro (m : Fin 27) : MechFull
  deriving DecidableEq, Fintype

/-- The step of a fault, as a natural number. -/
def MechFull.stepN : MechFull → ℕ
  | .one t _ _ => t.val
  | .two k _ _ => cxPos k + 1
  | .ro _ => 0

theorem MechFull.stepN_lt (μ : MechFull) : μ.stepN < c.length + 1 := by
  rw [length_c]
  cases μ with
  | one t _ _ => exact t.isLt
  | two k _ _ => simp only [stepN, cxPos]; split_ifs <;> omega
  | ro _ => simp [stepN]

/-- The Pauli operator of a fault. -/
def MechFull.pauli : MechFull → Pauli (Fin 13)
  | .one _ q τ => τ.toPauli q
  | .two k a b => optPauli (cxPair k).1 a * optPauli (cxPair k).2 b
  | .ro _ => 1

/-- The masks of the Pauli operator of a fault. -/
def MechFull.masks : MechFull → ℕ × ℕ
  | .one _ q τ => spMask q τ
  | .two k a b => Nat.xorPair (optMask (cxPair k).1 a) (optMask (cxPair k).2 b)
  | .ro _ => (0, 0)

/-- The readout mask of a fault. -/
def MechFull.roMask : MechFull → ℕ
  | .ro m => 2 ^ m.val
  | _ => 0

theorem MechFull.toSymp_pauli (μ : MechFull) : μ.pauli.toSymp = sympOf 13 μ.masks := by
  cases μ with
  | one t q τ => exact toSymp_toPauli q τ
  | two k a b =>
    simp only [pauli, masks, GenPauli.toSymp_mul, toSymp_optPauli, Nat.xorPair, sympOf_xor]
  | ro m => simp [pauli, masks, sympOf]

/-- **The fault model at every step** of the double check. -/
abbrev ΛFull : FaultModel c where
  Mech := MechFull
  step μ := ⟨μ.stepN, μ.stepN_lt⟩
  pauli := MechFull.pauli
  roFlip μ := fun m => F2.ofNatBit μ.roMask m.val

/-- The flip mask of a fault on the record. -/
def MechFull.flipMask (μ : MechFull) : ℕ := flips circuit μ.stepN μ.masks ^^^ μ.roMask

theorem flipVec_full_eq (μ : ΛFull.Mech) :
    ΛFull.flipVec μ = fun m => F2.ofNatBit (MechFull.flipMask μ) m.val := by
  funext m
  change c.pauliFlipVec ⟨MechFull.stepN μ, MechFull.stepN_lt μ⟩ (MechFull.pauli μ) m +
    F2.ofNatBit (MechFull.roMask μ) m.val = _
  rw [pauliFlipVec_eq_bitAt circuit _ _ (MechFull.masks μ) (MechFull.toSymp_pauli μ)]
  simp only [MechFull.flipMask, F2.ofNatBit_xor]

/-- The single-qubit faults of the output readout that flip `Ȳ` and no detector, as
`(step, qubit, Pauli)`; found by the enumeration of `undetected_harmful_check`. -/
def readoutFaults : List (ℕ × ℕ × SinglePauliType) :=
  [(66, 11, .X), (67, 11, .X), (67, 11, .Z), (68, 7, .X), (68, 10, .X), (68, 11, .X),
    (68, 11, .Z), (69, 7, .X), (69, 7, .Z), (69, 10, .X), (69, 10, .Z), (69, 11, .X),
    (69, 11, .Z), (70, 0, .X), (70, 3, .X), (70, 5, .X), (70, 7, .X), (70, 7, .Z), (70, 8, .X),
    (70, 10, .X), (70, 10, .Z), (70, 11, .X), (70, 11, .Z), (71, 0, .X), (71, 0, .Z),
    (71, 3, .X), (71, 3, .Z), (71, 5, .X), (71, 5, .Z), (71, 7, .X), (71, 7, .Z), (71, 8, .X),
    (71, 8, .Z), (71, 10, .X), (71, 10, .Z), (71, 11, .X), (71, 11, .Z)]

/-- The faults that flip the observable and no detector: the flip of the final outcome `Ȳ` and
the single-qubit faults of `readoutFaults`. -/
def MechFull.IsExceptional : MechFull → Prop
  | .one t q τ => (t.val, q.val, τ) ∈ readoutFaults
  | .two _ _ _ => False
  | .ro m => m.val = 26

instance : DecidablePred MechFull.IsExceptional := fun μ => by
  cases μ <;> unfold MechFull.IsExceptional <;> infer_instance

/-- A fault that `flipMask_check` covers is not both undetected and harmful. -/
theorem not_undetected_harmful_of_check {f : ℕ}
    (h : (∀ d, dotNat c.numMeas (detMask d) f = false) →
      ∀ o, dotNat c.numMeas (obsMask o) f = false) :
    ¬((∀ d, dotNat c.numMeas (detMask d) f = false) ∧
      ∃ o, dotNat c.numMeas (obsMask o) f = true) := by
  rintro ⟨hd, o, ho⟩
  rw [h hd o] at ho
  exact Bool.false_ne_true ho

/-- The finite enumeration over the faults of the output readout (steps `66` to `72`). -/
theorem undetected_harmful_check_readout : ∀ (s : Fin 7) (q : Fin 13) (τ : SinglePauliType),
    ((∀ d, dotNat c.numMeas (detMask d) (flips circuit (66 + s.val) (spMask q τ) ^^^ 0) = false) ∧
      ∃ o, dotNat c.numMeas (obsMask o) (flips circuit (66 + s.val) (spMask q τ) ^^^ 0) = true)
      ↔ (66 + s.val, q.val, τ) ∈ readoutFaults := by
  decide +kernel

/-- The flip of the final outcome `Ȳ` flips the observable and no detector. -/
theorem undetected_harmful_check_ro_last :
    (∀ d, dotNat c.numMeas (detMask d) (flips circuit 0 (0, 0) ^^^ 2 ^ 26) = false) ∧
      ∃ o, dotNat c.numMeas (obsMask o) (flips circuit 0 (0, 0) ^^^ 2 ^ 26) = true := by
  decide +kernel

/-- The finite enumeration: a fault flips no detector and flips the observable exactly when it
is exceptional. Faults before the output readout, after the controlled-NOT gates, and the flips
of the other outcomes are those of `Λ` and are covered by `flipMask_check`. -/
theorem undetected_harmful_check (μ : MechFull) :
    ((∀ d, dotNat c.numMeas (detMask d) μ.flipMask = false) ∧
      ∃ o, dotNat c.numMeas (obsMask o) μ.flipMask = true) ↔ μ.IsExceptional := by
  cases μ with
  | one t q τ =>
    by_cases ht : t.val < 66
    · have hx : ¬(MechFull.one t q τ).IsExceptional := by
        change (t.val, q.val, τ) ∉ readoutFaults
        intro hm
        have key : ∀ x ∈ readoutFaults, 66 ≤ x.1 := by decide
        exact absurd (key _ hm) (by simpa using ht)
      simp only [hx, iff_false]
      exact not_undetected_harmful_of_check (flipMask_check (Mech.one ⟨t.val, ht⟩ q τ))
    · obtain ⟨s, hs⟩ : ∃ s : Fin 7, t.val = 66 + s.val :=
        ⟨⟨t.val - 66, by omega⟩, by simp only; omega⟩
      have h := undetected_harmful_check_readout s q τ
      rw [← hs] at h
      exact h
  | two k a b =>
    have hx : ¬(MechFull.two k a b).IsExceptional := id
    simp only [hx, iff_false]
    exact not_undetected_harmful_of_check (flipMask_check (Mech.two k a b))
  | ro m =>
    by_cases hm : m.val < 26
    · have hx : ¬(MechFull.ro m).IsExceptional := fun h => by
        change m.val = 26 at h; omega
      simp only [hx, iff_false]
      exact not_undetected_harmful_of_check (flipMask_check (Mech.ro ⟨m.val, hm⟩))
    · have h26 : m.val = 26 := by omega
      have hx : (MechFull.ro m).IsExceptional := h26
      simp only [hx, iff_true]
      have e : (MechFull.ro m).flipMask = flips circuit 0 (0, 0) ^^^ 2 ^ 26 := by
        simp only [MechFull.flipMask, MechFull.stepN, MechFull.masks, MechFull.roMask, h26]
      rw [e]
      exact undetected_harmful_check_ro_last

/-- **The exact undetected logical faults of the double check** (Gidney–Shutty–Jones,
arXiv:2409.17595, §3 and figure `cat-check-d3`, Clifford form, faults at every step): a single
fault `μ` flips no detector and flips the observable (output `Ȳ` against input `Ȳ`) if and only
if it is the flip of the final outcome `Ȳ` or one of the single-qubit faults of the output
readout listed in `readoutFaults`. -/
theorem undetected_harmful_iff (μ : ΛFull.Mech) :
    (δ.det *ᵥ ΛFull.flipVec μ = 0 ∧ δ.obs *ᵥ ΛFull.flipVec μ ≠ 0) ↔ μ.IsExceptional := by
  rw [flipVec_full_eq, ← undetected_harmful_check μ]
  change (maskMatrix c.numMeas detMask *ᵥ _ = 0 ∧ maskMatrix c.numMeas obsMask *ᵥ _ ≠ 0) ↔ _
  rw [maskMatrix_mulVec_eq_zero_iff, ne_eq, maskMatrix_mulVec_eq_zero_iff]
  simp

/-- **Every exceptional fault belongs to the output readout**: it acts after step
`readoutStart`, or it is the flip of the final outcome. -/
theorem readoutStart_lt_of_exceptional (μ : MechFull) (h : μ.IsExceptional) :
    readoutStart < μ.stepN ∨ μ = .ro 26 := by
  cases μ with
  | one t q τ =>
    left
    have key : ∀ (t : Fin 73) (q : Fin 13) (τ : SinglePauliType),
        (MechFull.one t q τ).IsExceptional → 65 < t.val := by decide
    exact key t q τ h
  | two k a b => exact h.elim
  | ro m =>
    right
    have hm : m.val = 26 := h
    exact congrArg MechFull.ro (Fin.ext hm)

/-- **Every single fault outside the final readout is detected or harmless**: the statement of
`single_fault_detected_or_harmless` for the full fault model, for faults at or before step
`readoutStart` and for the flips of every outcome but the final `Ȳ`. -/
theorem single_fault_detected_or_harmless_full (μ : ΛFull.Mech)
    (hμ : μ.stepN ≤ readoutStart) (hro : μ ≠ .ro 26) :
    δ.det *ᵥ ΛFull.flipVec μ ≠ 0 ∨ δ.obs *ᵥ ΛFull.flipVec μ = 0 := by
  by_contra h
  simp only [not_or, ne_eq, not_not] at h
  rcases readoutStart_lt_of_exceptional μ ((undetected_harmful_iff μ).1 h) with h' | h'
  · exact absurd hμ (not_le.2 h')
  · exact hro h'

/-- **The extended statement is sharp**: the flip of the final outcome `Ȳ` and an `X` on a data
qubit right before the measurement of `Ȳ` flip the observable and no detector. -/
theorem exceptional_examples :
    MechFull.IsExceptional (.ro 26) ∧ MechFull.IsExceptional (.one 71 5 .X) := by
  decide

end GHZDoubleCheck
