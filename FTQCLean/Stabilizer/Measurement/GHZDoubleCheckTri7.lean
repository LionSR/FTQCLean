/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Cert.FastDecide
import FTQCLean.Circuit.MaskFlip
import FTQCLean.Stabilizer.Measurement.GHZCheckTri7

/-!
# The double check of the Steane code: every single fault is detected or harmless

Gidney–Shutty–Jones (*Magic state cultivation*, arXiv:2409.17595, §3, "check" step and the
figure `cat-check-d3`) check the logical value of the `d = 3` color code twice, the second check
being the time reverse of the first. This file formalizes the circuit of that figure as a flat
stabilizer circuit with a circuit-level fault model and detectors, and proves by a finite
enumeration that **every single fault either flips a detector or leaves the logical observable
unflipped** (`GHZDoubleCheck.single_fault_detected_or_harmless`).

## The circuit

Thirteen qubits on the grid of the figure; the data qubits are `0, 3, 5, 7, 8, 10, 11`, placed as
the qubits `0, …, 6` of `ColorCode2D.tri7` by `GHZDoubleCheck.dataQubit`
(`GHZDoubleCheck.faceMask_eq`), and the partners of the data qubits are `12, 9, 4, 2, 6, 1`. In
time order (`GHZDoubleCheck.circuit`):

1. `inputReadout`: the logical operator `Ȳ = Y^{⊗7}` and the six face checks `X(f)`, `Z(f)` of the
   input, measured ideally; they record the input values against which the output is compared.
2. `partnerPrep`: the partners prepared in `|+⟩` (modelled by a measurement of `X` on each
   partner, whose record is the reference value of the later flag).
3. `firstCheck`: `S†` on every data qubit (written `S · Z`), then the twelve controlled-NOT gates
   `foldGates` (partner to data, then the spanning tree folding the `X` parity into the root
   qubit `5`), then the measurement of `X` on the root: the outcome of the first check.
4. `secondCheck`: the same controlled-NOT gates in **reverse order** (`foldGates.reverse`),
   `S` on every data qubit, and the measurement of `X` on every partner (the flags).
5. `outputReadout`: the six face checks and `Ȳ` of the output, measured ideally.

The reset of the root after its measurement in the figure is absorbed into the Pauli frame (the
root is left in the eigenstate of `X` that was measured).

## Detectors, observable and fault model

* Detectors (`GHZDoubleCheck.Det`): the first-check outcome against the input value of `Ȳ` and the
  four partner preparations it involves (`root`), each partner flag against its preparation
  (`flag k`), and each output face check against the same input face check (`face j`). All are
  deterministic for every input state (`GHZDoubleCheck.isDeterministic`).
* Observable: the output value of `Ȳ` against its input value (`GHZDoubleCheck.δ`, deterministic:
  `GHZDoubleCheck.obs_deterministic`). Its flip is a logical error of the check.
* Faults (`GHZDoubleCheck.Mech`, `GHZDoubleCheck.Λ`): any single-qubit Pauli `X`, `Y`, `Z` on any
  of the thirteen qubits before any step of the check, i.e. before steps `0, …, 65` (`one`); any
  nonidentity two-qubit Pauli on the two qubits of any of the twenty-four controlled-NOT gates,
  right after the gate (`two`); and the flip of any recorded outcome except the final `Ȳ` (`ro`).
  The faults during the final ideal readout (steps `66` to `72` and the outcome of `Ȳ`) are not
  faults of the check.

**Detected** means that some detector flips: `δ.det *ᵥ Λ.flipVec μ ≠ 0`. The **acceptance
event** is that no detector flips. For an accepted single fault the output face checks agree with
the input ones and the output `Ȳ` agrees with the input `Ȳ`: the output lies in the code space
with the intended logical value, up to a stabilizer.

**Scope restriction (Clifford proxy):** the figure checks `S|+⟩` with `S` gates; the `T` state is
checked by replacing `S` with `T`, which is not a Clifford gate, so Pauli faults then do not
propagate as Pauli operators. As in the figure, the enumeration is over the Clifford circuit
(`docs/paper-gaps/gsj24_transversal_hxy.tex`).

Source: C. Gidney, N. Shutty, C. Jones, *Magic state cultivation: growing T states as cheap as
CNOT gates*, arXiv:2409.17595, §3 (the double check) and the figure `cat-check-d3` with its
Crumble circuit.
-/

open Matrix FTQCLean.Cert MaskFlip ColorCode2D

namespace GHZDoubleCheck

/-- The data qubit of the grid carrying the qubit `i` of `tri7` (the grid of the figure
`cat-check-d3` of Gidney–Shutty–Jones, arXiv:2409.17595). -/
def dataQubit : Fin 7 → Fin 13 := ![5, 3, 8, 0, 10, 7, 11]

/-- The data qubits of the grid. -/
def dataList : List (Fin 13) := [0, 3, 5, 7, 8, 10, 11]

/-- The partners of the data qubits (Gidney–Shutty–Jones, arXiv:2409.17595, §3). -/
def partners : List (Fin 13) := [12, 9, 4, 2, 6, 1]

/-- The mask of a list of positions. -/
def bits (l : List ℕ) : ℕ := l.foldr (fun k a => 2 ^ k + a) 0

/-- The mask of the data qubits: the support of `Ȳ = Y^{⊗7}`. -/
def dataMask : ℕ := bits [0, 3, 5, 7, 8, 10, 11]

/-- The masks of the three faces of the color code on the grid. -/
def faceMask : Fin 3 → ℕ := ![bits [0, 3, 5, 8], bits [3, 5, 7, 10], bits [5, 8, 10, 11]]

/-- The faces of the grid are the faces of `tri7` placed by `dataQubit`. -/
theorem faceMask_eq (f : Fin 3) :
    faceMask f = ∑ i ∈ tri7.face f, 2 ^ (dataQubit i).val := by
  revert f; decide

/-- The data mask is the image of all seven qubits of `tri7`. -/
theorem dataMask_eq : dataMask = ∑ i : Fin 7, 2 ^ (dataQubit i).val := by decide

/-- The controlled-NOT with control `c` and target `t` (the identity if `c = t`). -/
def cx (c t : Fin 13) : MaskFlip.MInstr 13 :=
  if h : c = t then .gate (.pauli 1) else .gate (.CNOT c t h)

/-- The controlled-NOT gates of one check, in time order: each partner onto its data qubit, then
the spanning tree folding the `X` parity into the root `5` (Gidney–Shutty–Jones,
arXiv:2409.17595, §3). -/
def foldPairs : List (Fin 13 × Fin 13) :=
  [(1, 0), (9, 8), (6, 7), (4, 5), (2, 3), (12, 11), (3, 1), (5, 6), (9, 12), (5, 3), (9, 10),
    (5, 9)]

/-- The gates of `foldPairs`. -/
def foldGates : List (MaskFlip.MInstr 13) := foldPairs.map fun p => cx p.1 p.2

/-- The ideal input readout: `Ȳ`, then `X(f)` and `Z(f)` for each face. -/
def inputReadout : List (MaskFlip.MInstr 13) :=
  [.mpp dataMask dataMask, .mpp (faceMask 0) 0, .mpp 0 (faceMask 0), .mpp (faceMask 1) 0,
    .mpp 0 (faceMask 1), .mpp (faceMask 2) 0, .mpp 0 (faceMask 2)]

/-- The preparation of the partners in `|+⟩`, as measurements of `X`. -/
def partnerPrep : List (MaskFlip.MInstr 13) := partners.map fun q => .mpp (2 ^ q.val) 0

/-- `S† = S Z` on every data qubit. -/
def sDagLayer : List (MaskFlip.MInstr 13) :=
  dataList.flatMap fun q => [.gate (.pauli (Pauli.Z q)), .gate (.S q)]

/-- `S` on every data qubit. -/
def sLayer : List (MaskFlip.MInstr 13) := dataList.map fun q => .gate (.S q)

/-- **The first check**: `S†` on the data, the folding gates, and the measurement of `X` on the
root (Gidney–Shutty–Jones, arXiv:2409.17595, §3). -/
def firstCheck : List (MaskFlip.MInstr 13) := sDagLayer ++ foldGates ++ [.mpp (2 ^ 5) 0]

/-- **The second, time-reversed check**: the folding gates in reverse order, `S` on the data, and
the measurement of `X` on every partner (Gidney–Shutty–Jones, arXiv:2409.17595, §3). -/
def secondCheck : List (MaskFlip.MInstr 13) :=
  foldGates.reverse ++ sLayer ++ partners.map fun q => .mpp (2 ^ q.val) 0

/-- The ideal output readout: `Z(f)` and `X(f)` for the faces in reverse order, then `Ȳ`. -/
def outputReadout : List (MaskFlip.MInstr 13) :=
  [.mpp 0 (faceMask 2), .mpp (faceMask 2) 0, .mpp 0 (faceMask 1), .mpp (faceMask 1) 0,
    .mpp 0 (faceMask 0), .mpp (faceMask 0) 0, .mpp dataMask dataMask]

/-- **The double-check circuit** of the figure `cat-check-d3` (Gidney–Shutty–Jones,
arXiv:2409.17595), in its Clifford form. -/
def circuit : List (MaskFlip.MInstr 13) :=
  inputReadout ++ partnerPrep ++ firstCheck ++ secondCheck ++ outputReadout

/-- The flat circuit. -/
abbrev c : FlatCircuit (Fin 13) := toFlat circuit

theorem length_c : c.length = 72 := by decide

theorem numMeas_c : c.numMeas = 27 := by decide

/-- The step at which the output readout starts. -/
def readoutStart : ℕ := 65

/-- The output readout starts at step `readoutStart`. -/
theorem length_before_readout :
    (inputReadout ++ partnerPrep ++ firstCheck ++ secondCheck).length = readoutStart := by decide

/-- The position in `circuit` of the `k`-th controlled-NOT gate (the first check, then the
second). -/
def cxPos (k : Fin 24) : ℕ := if k.val < 12 then 27 + k.val else 28 + k.val

/-- The control and target of the `k`-th controlled-NOT gate. -/
def cxPair (k : Fin 24) : Fin 13 × Fin 13 := (foldPairs ++ foldPairs.reverse).getD k.val (0, 0)

/-- The control and target of a controlled-NOT instruction. -/
def cnotPair? : MaskFlip.MInstr 13 → Option (Fin 13 × Fin 13)
  | .gate (.CNOT c t _) => some (c, t)
  | _ => none

/-- `cxPos` and `cxPair` locate the controlled-NOT gates of the circuit. -/
theorem cnotPair_cxPos (k : Fin 24) : (circuit[cxPos k]?).bind cnotPair? = some (cxPair k) := by
  revert k; decide

/-- The detectors (Gidney–Shutty–Jones, arXiv:2409.17595, figure `cat-check-d3`). -/
inductive Det where
  /-- The first-check outcome against the input `Ȳ` and the preparations of the partners
  `12, 9, 6, 1`. -/
  | root : Det
  /-- The flag of the `k`-th partner against its preparation. -/
  | flag (k : Fin 6) : Det
  /-- The `j`-th output face check against the same input face check. -/
  | face (j : Fin 6) : Det
  deriving DecidableEq, Fintype

/-- The mask of a detector on the record (positions `0`: input `Ȳ`; `1–6`: input face checks;
`7–12`: partner preparations; `13`: first check; `14–19`: flags; `20–25`: output face checks;
`26`: output `Ȳ`). -/
def detMask : Det → ℕ
  | .root => bits [0, 7, 8, 11, 12, 13]
  | .flag k => bits [7 + k.val, 14 + k.val]
  | .face j => bits [6 - j.val, 20 + j.val]

/-- The mask of the observable: output `Ȳ` against input `Ȳ`. -/
def obsMask : Unit → ℕ := fun _ => bits [0, 26]

/-- **The detectors and the observable** of the double check. -/
def δ : DetectorData c Det Unit where
  det := maskMatrix c.numMeas detMask
  obs := maskMatrix c.numMeas obsMask

/-- **The faults** of the double check (Gidney–Shutty–Jones, arXiv:2409.17595, the circuit noise
of §4 restricted to one fault). -/
inductive Mech where
  /-- A single-qubit Pauli `τ` on qubit `q` before step `t ≤ 65`. -/
  | one (t : Fin 66) (q : Fin 13) (τ : SinglePauliType) : Mech
  /-- The two-qubit Pauli `a ⊗ b` on the control and target of the `k`-th controlled-NOT gate,
  right after it. -/
  | two (k : Fin 24) (a b : Option SinglePauliType) : Mech
  /-- The flip of the recorded outcome `m`, for every outcome but the final `Ȳ`. -/
  | ro (m : Fin 26) : Mech
  deriving DecidableEq, Fintype

/-- The step of a fault, as a natural number. -/
def Mech.stepN : Mech → ℕ
  | .one t _ _ => t.val
  | .two k _ _ => cxPos k + 1
  | .ro _ => 0

theorem Mech.stepN_lt (μ : Mech) : μ.stepN < c.length + 1 := by
  rw [length_c]
  cases μ with
  | one t _ _ => exact lt_trans t.isLt (by norm_num)
  | two k _ _ => simp only [stepN, cxPos]; split_ifs <;> omega
  | ro _ => simp [stepN]

/-- The Pauli operator of a fault. -/
def Mech.pauli : Mech → Pauli (Fin 13)
  | .one _ q τ => τ.toPauli q
  | .two k a b => optPauli (cxPair k).1 a * optPauli (cxPair k).2 b
  | .ro _ => 1

/-- The masks of the Pauli operator of a fault. -/
def Mech.masks : Mech → ℕ × ℕ
  | .one _ q τ => spMask q τ
  | .two k a b => Nat.xorPair (optMask (cxPair k).1 a) (optMask (cxPair k).2 b)
  | .ro _ => (0, 0)

/-- The readout mask of a fault. -/
def Mech.roMask : Mech → ℕ
  | .ro m => 2 ^ m.val
  | _ => 0

theorem Mech.toSymp_pauli (μ : Mech) : μ.pauli.toSymp = sympOf 13 μ.masks := by
  cases μ with
  | one t q τ => exact toSymp_toPauli q τ
  | two k a b =>
    simp only [pauli, masks, GenPauli.toSymp_mul, toSymp_optPauli, Nat.xorPair, sympOf_xor]
  | ro m => simp [pauli, masks, sympOf]

/-- **The fault model** of the double check. -/
abbrev Λ : FaultModel c where
  Mech := Mech
  step μ := ⟨μ.stepN, μ.stepN_lt⟩
  pauli := Mech.pauli
  roFlip μ := fun m => F2.ofNatBit μ.roMask m.val

/-- The flip mask of a fault on the record. -/
def Mech.flipMask (μ : Mech) : ℕ := flips circuit μ.stepN μ.masks ^^^ μ.roMask

theorem flipVec_eq (μ : Λ.Mech) : Λ.flipVec μ = fun m => F2.ofNatBit (Mech.flipMask μ) m.val := by
  funext m
  change c.pauliFlipVec ⟨Mech.stepN μ, Mech.stepN_lt μ⟩ (Mech.pauli μ) m +
    F2.ofNatBit (Mech.roMask μ) m.val = _
  rw [pauliFlipVec_eq_bitAt circuit _ _ (Mech.masks μ) (Mech.toSymp_pauli μ)]
  simp only [Mech.flipMask, F2.ofNatBit_xor]

/-- Some detector flips under the flip mask `f`. -/
def detOr (f : ℕ) : Bool :=
  dotNat c.numMeas (detMask .root) f ||
    (List.range 6).any fun k => if h : k < 6 then
      dotNat c.numMeas (detMask (.flag ⟨k, h⟩)) f || dotNat c.numMeas (detMask (.face ⟨k, h⟩)) f
    else false

/-- The Boolean test of one fault: it flips a detector, or it flips no observable. -/
def mechOK (μ : Mech) : Bool :=
  detOr μ.flipMask || !dotNat c.numMeas (obsMask ()) μ.flipMask

theorem mechOK_sound (μ : Mech) (h : mechOK μ = true) :
    (∀ d, dotNat c.numMeas (detMask d) μ.flipMask = false) →
      ∀ o, dotNat c.numMeas (obsMask o) μ.flipMask = false := by
  intro hd o
  have h0 : detOr μ.flipMask = false := by
    rw [detOr, hd .root, Bool.false_or, List.any_eq_false]
    intro k _
    split_ifs <;> simp [hd]
  simpa [mechOK, h0] using h

/- The enumeration, in three parts: the single-qubit faults, the faults after the
controlled-NOT gates, and the readout flips. -/

open scoped FastDecide in
theorem mechOK_one_0 : ∀ i : Fin 6, ∀ q : Fin 13, ∀ τ : SinglePauliType,
    mechOK (.one ⟨6 * 0 + i.val, by omega⟩ q τ) = true := by
  decide +kernel

open scoped FastDecide in
theorem mechOK_one_1 : ∀ i : Fin 6, ∀ q : Fin 13, ∀ τ : SinglePauliType,
    mechOK (.one ⟨6 * 1 + i.val, by omega⟩ q τ) = true := by
  decide +kernel

open scoped FastDecide in
theorem mechOK_one_2 : ∀ i : Fin 6, ∀ q : Fin 13, ∀ τ : SinglePauliType,
    mechOK (.one ⟨6 * 2 + i.val, by omega⟩ q τ) = true := by
  decide +kernel

open scoped FastDecide in
theorem mechOK_one_3 : ∀ i : Fin 6, ∀ q : Fin 13, ∀ τ : SinglePauliType,
    mechOK (.one ⟨6 * 3 + i.val, by omega⟩ q τ) = true := by
  decide +kernel

open scoped FastDecide in
theorem mechOK_one_4 : ∀ i : Fin 6, ∀ q : Fin 13, ∀ τ : SinglePauliType,
    mechOK (.one ⟨6 * 4 + i.val, by omega⟩ q τ) = true := by
  decide +kernel

open scoped FastDecide in
theorem mechOK_one_5 : ∀ i : Fin 6, ∀ q : Fin 13, ∀ τ : SinglePauliType,
    mechOK (.one ⟨6 * 5 + i.val, by omega⟩ q τ) = true := by
  decide +kernel

open scoped FastDecide in
theorem mechOK_one_6 : ∀ i : Fin 6, ∀ q : Fin 13, ∀ τ : SinglePauliType,
    mechOK (.one ⟨6 * 6 + i.val, by omega⟩ q τ) = true := by
  decide +kernel

open scoped FastDecide in
theorem mechOK_one_7 : ∀ i : Fin 6, ∀ q : Fin 13, ∀ τ : SinglePauliType,
    mechOK (.one ⟨6 * 7 + i.val, by omega⟩ q τ) = true := by
  decide +kernel

open scoped FastDecide in
theorem mechOK_one_8 : ∀ i : Fin 6, ∀ q : Fin 13, ∀ τ : SinglePauliType,
    mechOK (.one ⟨6 * 8 + i.val, by omega⟩ q τ) = true := by
  decide +kernel

open scoped FastDecide in
theorem mechOK_one_9 : ∀ i : Fin 6, ∀ q : Fin 13, ∀ τ : SinglePauliType,
    mechOK (.one ⟨6 * 9 + i.val, by omega⟩ q τ) = true := by
  decide +kernel

open scoped FastDecide in
theorem mechOK_one_10 : ∀ i : Fin 6, ∀ q : Fin 13, ∀ τ : SinglePauliType,
    mechOK (.one ⟨6 * 10 + i.val, by omega⟩ q τ) = true := by
  decide +kernel

theorem mechOK_one (t : Fin 66) (q : Fin 13) (τ : SinglePauliType) :
    mechOK (.one t q τ) = true := by
  have hall : ∀ k (hk : k < 11) (i : Fin 6),
      mechOK (.one ⟨6 * k + i.val, by omega⟩ q τ) = true := by
    intro k hk i
    interval_cases k
    exacts [mechOK_one_0 i q τ, mechOK_one_1 i q τ, mechOK_one_2 i q τ, mechOK_one_3 i q τ,
      mechOK_one_4 i q τ, mechOK_one_5 i q τ, mechOK_one_6 i q τ, mechOK_one_7 i q τ,
      mechOK_one_8 i q τ, mechOK_one_9 i q τ, mechOK_one_10 i q τ]
  have h := hall (t.val / 6) (by omega) ⟨t.val % 6, Nat.mod_lt _ (by omega)⟩
  rwa [show t = ⟨6 * (t.val / 6) + t.val % 6, by omega⟩ from Fin.ext (by simp; omega)]

open scoped FastDecide in
theorem mechOK_two : ∀ k : Fin 24, ∀ a b : Option SinglePauliType, mechOK (.two k a b) = true := by
  decide +kernel

open scoped FastDecide in
theorem mechOK_ro : ∀ m : Fin 26, mechOK (.ro m) = true := by
  decide +kernel

theorem mechOK_all (μ : Mech) : mechOK μ = true := by
  cases μ with
  | one t q τ => exact mechOK_one t q τ
  | two k a b => exact mechOK_two k a b
  | ro m => exact mechOK_ro m

/-- The finite enumeration: every fault that flips no detector flips no observable. -/
theorem flipMask_check : ∀ μ : Mech, (∀ d, dotNat c.numMeas (detMask d) μ.flipMask = false) →
    ∀ o, dotNat c.numMeas (obsMask o) μ.flipMask = false :=
  fun μ => mechOK_sound μ (mechOK_all μ)

/-- **Every single fault of the double check is detected or harmless** (Gidney–Shutty–Jones,
arXiv:2409.17595, §3 and figure `cat-check-d3`, Clifford form): for every fault `μ` of `Λ`, either
some detector flips, or the observable (output `Ȳ` against input `Ȳ`) does not flip. -/
theorem single_fault_detected_or_harmless (μ : Λ.Mech) :
    δ.det *ᵥ Λ.flipVec μ ≠ 0 ∨ δ.obs *ᵥ Λ.flipVec μ = 0 := by
  rw [flipVec_eq]
  by_cases h : δ.det *ᵥ (fun m => F2.ofNatBit (Mech.flipMask μ) m.val) = 0
  · right
    exact (maskMatrix_mulVec_eq_zero_iff _ _ _).2
      (flipMask_check μ ((maskMatrix_mulVec_eq_zero_iff _ _ _).1 h))
  · exact Or.inl h

/-- The input faults `X_q` and `Z_q` at step `0` flip no detector and not the observable. -/
theorem input_check : ∀ q : Fin 13,
    (∀ d, dotNat c.numMeas (detMask d) (flips circuit 0 (2 ^ q.val, 0)) = false ∧
      dotNat c.numMeas (detMask d) (flips circuit 0 (0, 2 ^ q.val)) = false) ∧
    (∀ o, dotNat c.numMeas (obsMask o) (flips circuit 0 (2 ^ q.val, 0)) = false ∧
      dotNat c.numMeas (obsMask o) (flips circuit 0 (0, 2 ^ q.val)) = false) := by
  decide +kernel

theorem backPropSymp_row_eq_zero {k : Type*} (rows : k → ℕ)
    (h : ∀ q : Fin 13, ∀ d, dotNat c.numMeas (rows d) (flips circuit 0 (2 ^ q.val, 0)) = false ∧
      dotNat c.numMeas (rows d) (flips circuit 0 (0, 2 ^ q.val)) = false) (d : k) :
    c.backPropSymp ((maskMatrix c.numMeas rows).row d) = 0 := by
  refine backPropSymp_eq_zero_of_forall c _ fun q => ?_
  have hX := pauliFlipVec_eq_bitAt circuit 0 _ _ (toSymp_X q)
  have hZ := pauliFlipVec_eq_bitAt circuit 0 _ _ (toSymp_Z q)
  have e : ∀ f : ℕ, (maskMatrix c.numMeas rows).row d ⬝ᵥ (fun m : Fin c.numMeas => F2.ofNatBit f
    m.val)
      = if dotNat c.numMeas (rows d) f then 1 else 0 := fun f =>
    maskMatrix_mulVec_apply c.numMeas rows f d
  constructor
  · rw [show c.pauliFlipVec 0 (Pauli.X q) = fun m => F2.ofNatBit (flips circuit 0 (2 ^ q.val, 0))
      m.val
      from funext hX, e, (h q d).1]
    rfl
  · rw [show c.pauliFlipVec 0 (Pauli.Z q) = fun m => F2.ofNatBit (flips circuit 0 (0, 2 ^ q.val))
      m.val
      from funext hZ, e, (h q d).2]
    rfl

/-- **The detectors are deterministic** for every input stabilizer code `S`: each detector row
back-propagates to `0`. -/
theorem isDeterministic (S : StabCode (Fin 13)) : δ.IsDeterministic S := fun d =>
  deterministicCheck_of_backPropSymp_eq_zero
    (backPropSymp_row_eq_zero detMask (fun q d => (input_check q).1 d) d) S

/-- **The observable is deterministic**: in the absence of faults the output `Ȳ` equals the input
`Ȳ` for every input state. -/
theorem obs_deterministic (S : StabCode (Fin 13)) (o : Unit) :
    DeterministicCheck c S (δ.obs.row o) :=
  deterministicCheck_of_backPropSymp_eq_zero
    (backPropSymp_row_eq_zero obsMask (fun q o => (input_check q).2 o) o) S

/-- **The check is not vacuous**: an `X` error on a data qubit right after the input `Ȳ` is
recorded flips the observable, and the first check detects it. -/
theorem input_error_flips_obs_and_is_detected :
    δ.obs *ᵥ Λ.flipVec (Mech.one 1 0 .X) ≠ 0 ∧ δ.det *ᵥ Λ.flipVec (Mech.one 1 0 .X) ≠ 0 := by
  rw [flipVec_eq]
  change maskMatrix c.numMeas obsMask *ᵥ _ ≠ 0 ∧ maskMatrix c.numMeas detMask *ᵥ _ ≠ 0
  rw [ne_eq, ne_eq, maskMatrix_mulVec_eq_zero_iff, maskMatrix_mulVec_eq_zero_iff]
  decide +kernel

end GHZDoubleCheck
