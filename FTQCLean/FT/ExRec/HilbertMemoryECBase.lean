/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertClassicalMemory
import FTQCLean.FT.ExRec.HilbertSteaneFTECProj

/-!
# Gadgets with a noiseless classical memory: locations, record slices, the Steane encoder

`FTQCLean.FT.ExRec.HilbertClassicalMemory` models circuits whose measurement outcomes go to a
noiseless classical memory and whose locations may be controlled by arbitrary functions of it
(Gottesman, Definition 10.1, item 5). The Steane EC gadget and the verified preparation of
`|0̄⟩` of `FTQCLean.FT.ExRec.HilbertSteaneVerifiedPrep` and `FTQCLean.FT.ExRec.HilbertSteaneFTEC`
are written instead with their records in dephased qubits of the register, read by multi-qubit
controlled corrections, and with every encoded ancilla prepared by one seven-qubit location. This
file provides what is needed to transfer their fault analysis to gadgets **made of one- and
two-qubit locations, with the records in the classical memory and faults that may depend on the
whole memory**.

## The locations

`QOp Q R`: the locations of a gadget on the qubits `Q` whose relevant classical memory is `R`:

* `prep q`: the preparation of `|0⟩` (Kraus operators `|0⟩⟨x|`, `ket0bra`);
* `had q`: the Hadamard gate; `cx q q'`: the `CNOT` (`cxQ`);
* `meas q w`, `measX q w`: the `Z` and `X` measurements (Kraus operators `|o⟩⟨o|` and `|o⟩⟨o| H`),
  the outcome written noiselessly into the memory by `w`;
* `pauli q f`: the Pauli `X^a Z^b` with `(a, b) = f r` an arbitrary (nonlinear) function of the
  memory `r` (`pauliM`);
* `u1 q u`: the one-qubit gate `u r` chosen by the memory; `ccx q q' c`: the `CNOT` applied if
  `c r` (gate locations controlled by classical computations, Gottesman, Definition 10.1,
  items 2 and 5);
* `prepS q ψ`: the preparation of the one-qubit state `ψ` (Kraus operators `|ψ⟩⟨x|`, `rawBra`),
  for instance a magic state.

`QOp.gate`, `QOp.upd`, `QOp.supp`: the ideal Kraus operator of an outcome given the memory, the
noiseless update of the memory, the qubits. `QOp.map` places a location along a map of qubits, and
`QOp.liftI_gate` shows that `liftI` commutes with it.

## Realizations of a gadget

* `GadReal op N Mr Eb F`: a realization of the gadget `op` (locations `0 … N - 1`) in the model
  with a noiseless classical memory: memory-controlled instruments on the qubits and an
  environment per qubit, controlled by any realization memory `Mr` (read by the gadget through
  `rd`), every Kraus operator reporting an outcome from which the memory is updated noiselessly,
  block-local, ideal outside the fault path `F`. **Faulty locations may depend on the whole
  memory.** `GadRealE`: the same with any environment `E`, only the environment slices being
  required to act on the qubits of the location.
* `PlacedReal`: a gadget placed (along an injective map `ι`) on part of the qubits of a larger
  circuit, the gadget's memory read from the larger memory; `PlacedReal.toE` makes it a
  `GadRealE` with the rest of the register and all environments as environment (`regE`,
  `PlacedReal.toE_gad`).
* `GadReal.ideal`, `PlacedReal.ideal`: fault-free realizations (non-vacuity), with any fault
  path.

## Main results

* `csl`, `csl_mul`, `csl_liftI_inl`, `csl_liftI_inr`, `csl_prodUpTo`: the slices of an operator
  on the qubits `β = α ⊕ γ` between configurations of the qubits `γ` (for instance classical
  records), and **record trajectories**: if every factor, read from the current configuration of
  the records, moves it to the next one and acts as `X l` on the rest, the slice of the product
  between the first and the last configuration is the product of the `X l`.
* `esl_cmChain_mem` (**the environment slices of a chain of memory-controlled instruments**): for
  every memory and every Kraus operator of the chain, a combination of products of one operator
  per location, from sets depending on the classical memory before and after the location (the
  memory being updated along the path). `GadRealE.esl_mem`: for realizations of a gadget.
* `convPath`, `traj_set`: a path of a gadget placed on part of the qubits and of the memory (a
  lens `get`, `set`) is the placement of a path of the gadget; the rest of the memory is untouched.
* `exists_liftI_of_isSupportedOn`, `csl_isSupportedOn`, `liftI_liftI`, `QOp.liftI_gate`:
  operators supported on the image of an injective map are placed along it.
* `prodUpTo_mem_span`: products of combinations are combinations of products.
* `encOp`, `encGad_eq` (**the Steane encoder**): the `19` locations preparing a block in `|0⟩`,
  applying Hadamards to the qubits `3, 5, 6` and nine `CNOT`s give, for the outcomes `x` of the
  preparations, the operator `|0̄⟩⟨x|` up to a nonzero factor.

The verified preparation of `|0̄⟩` and the Steane EC gadget built from these locations are in
`FTQCLean.FT.ExRec.HilbertMemoryVerifiedPrep` (`cmVer_mem`) and
`FTQCLean.FT.ExRec.HilbertMemoryFTEC` (`cmFtGad_isECb`).

## What remains for the multi-level threshold with EC in the memory model

* A compiler of the family of `QOp` circuits on blocks (preparation, Hadamard, `CNOT`, `Z` and
  `X` measurements into the memory, memory-controlled gates) into the Steane code with the
  verified preparation (`vOp`) as the preparation gadget and the EC gadget (`ecOp`) on every
  link: the compiled circuit is again such a circuit (the block `b` becoming the qubits
  `(b, q)`, `q : MQ`, the memory the raw records, the controls composed with the Hamming
  decoders of the records). Its EC and preparation stretches are `PlacedReal`s, to which
  `cmFtGad_isECb_placed` and `cmVer_mem_placed` apply.
* The level reduction (`HilbertMB.CMLevel.sim`) for this compiler: Lemma 14.5 in the memory
  model with leading and trailing EC (the decoded rectangles, the \*-decoder argument path by
  path, the simulated realization memory being the raw records), the analogue of
  `HilbertMB.BlockCode.mbSimCh` with memory-controlled gadgets. Then `toleratesRate_cmTower`
  gives the multi-level threshold.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1 (item 5), Definitions 10.2, 10.3, Section 12.3.1, Section 13.1.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace MemEC

open HilbertStrip SteaneCh BlockCode EnvSlice PauliFrame.ECCircuit PauliFrame.TInjection

/-! ### Single-qubit and two-qubit operators -/

/-- `|0⟩⟨x|`: the Kraus operator of the preparation of `|0⟩` on a qubit found in `|x⟩`. -/
def ket0bra (x : F2) : Matrix F2 F2 ℂ :=
  Matrix.of fun a b => if a = 0 ∧ b = x then 1 else 0

/-- The Pauli `X^x Z^z` on a qubit: `|s + x⟩⟨s|` with the sign `(-1)^(z s)`. -/
noncomputable def pauliM (x z : F2) : Matrix F2 F2 ℂ :=
  Matrix.of fun t s => if t = s + x then (-1) ^ (z * s).val else 0

/-- `|ψ⟩⟨x|`: the Kraus operator of the preparation of the state `ψ` on a qubit found in
`|x⟩`. -/
def rawBra (ψ : F2 → ℂ) (x : F2) : Matrix F2 F2 ℂ :=
  Matrix.of fun a b => if b = x then ψ a else 0

section Qubits

variable {Q : Type} [DecidableEq Q]

/-- The basis map of the `CNOT` from `q` to `q'`. -/
def cxMap (q q' : Q) (σ : Q → F2) : Q → F2 :=
  Function.update σ q' (σ q' + σ q)

variable [Fintype Q]

/-- **The `CNOT` from the qubit `q` to the qubit `q'`.** -/
noncomputable def cxQ (q q' : Q) : Matrix (Q → F2) (Q → F2) ℂ :=
  DepthOne.permM (cxMap q q')

end Qubits

/-! ### The locations -/

/-- **The locations of a gadget with a noiseless classical memory** on the qubits `Q`, the memory
being read through `R`: preparation of `|0⟩`, Hadamard, `CNOT`, `Z` or `X` measurement into the
memory (the outcome written by `w`), a Pauli, a one-qubit gate or a `CNOT` chosen by an arbitrary
function of the memory, and the preparation of an arbitrary one-qubit state. -/
inductive QOp (Q R : Type)
  /-- The preparation of `|0⟩`. -/
  | prep (q : Q)
  /-- The Hadamard gate. -/
  | had (q : Q)
  /-- The `CNOT` from `q` to `q'`. -/
  | cx (q q' : Q)
  /-- The `Z` measurement, its outcome written into the memory by `w`. -/
  | meas (q : Q) (w : R → F2 → R)
  /-- The `X` measurement (the qubit left in `|o⟩`), its outcome written into the memory by
  `w`. -/
  | measX (q : Q) (w : R → F2 → R)
  /-- The Pauli `X^a Z^b`, `(a, b) = f r` for the memory `r`. -/
  | pauli (q : Q) (f : R → F2 × F2)
  /-- The one-qubit gate `u r` chosen by the memory `r` (a gate location controlled by a classical
  computation, Gottesman, Definition 10.1, items 2 and 5). -/
  | u1 (q : Q) (u : R → Matrix F2 F2 ℂ)
  /-- The `CNOT` from `q` to `q'` if `c r` holds for the memory `r`, nothing otherwise. -/
  | ccx (q q' : Q) (c : R → Bool)
  /-- The preparation of the one-qubit state `ψ` (normalised when the location is valid), for
  instance a magic state, the outcome being the bit found on the qubit. -/
  | prepS (q : Q) (ψ : F2 → ℂ)

namespace QOp

variable {Q R : Type}

/-- The outcomes of a location: the bit found by a preparation, the measured bit, nothing for a
unitary location. -/
def O : QOp Q R → Type
  | prep _ => F2
  | had _ => Unit
  | cx _ _ => Unit
  | meas _ _ => F2
  | measX _ _ => F2
  | pauli _ _ => Unit
  | u1 _ _ => Unit
  | ccx _ _ _ => Unit
  | prepS _ _ => F2

instance instFintypeO : ∀ a : QOp Q R, Fintype a.O
  | prep _ => inferInstanceAs (Fintype F2)
  | had _ => inferInstanceAs (Fintype Unit)
  | cx _ _ => inferInstanceAs (Fintype Unit)
  | meas _ _ => inferInstanceAs (Fintype F2)
  | measX _ _ => inferInstanceAs (Fintype F2)
  | pauli _ _ => inferInstanceAs (Fintype Unit)
  | u1 _ _ => inferInstanceAs (Fintype Unit)
  | ccx _ _ _ => inferInstanceAs (Fintype Unit)
  | prepS _ _ => inferInstanceAs (Fintype F2)

instance instDecEqO : ∀ a : QOp Q R, DecidableEq a.O
  | prep _ => inferInstanceAs (DecidableEq F2)
  | had _ => inferInstanceAs (DecidableEq Unit)
  | cx _ _ => inferInstanceAs (DecidableEq Unit)
  | meas _ _ => inferInstanceAs (DecidableEq F2)
  | measX _ _ => inferInstanceAs (DecidableEq F2)
  | pauli _ _ => inferInstanceAs (DecidableEq Unit)
  | u1 _ _ => inferInstanceAs (DecidableEq Unit)
  | ccx _ _ _ => inferInstanceAs (DecidableEq Unit)
  | prepS _ _ => inferInstanceAs (DecidableEq F2)

/-- The noiseless update of the memory. -/
def upd : (a : QOp Q R) → R → a.O → R
  | prep _, r, _ => r
  | had _, r, _ => r
  | cx _ _, r, _ => r
  | meas _ w, r, o => w r o
  | measX _ w, r, o => w r o
  | pauli _ _, r, _ => r
  | u1 _ _, r, _ => r
  | ccx _ _ _, r, _ => r
  | prepS _ _, r, _ => r

/-- The placement of a location along a map of the qubits. -/
def map {Q' : Type} (j : Q → Q') : QOp Q R → QOp Q' R
  | prep q => prep (j q)
  | had q => had (j q)
  | cx q q' => cx (j q) (j q')
  | meas q w => meas (j q) w
  | measX q w => measX (j q) w
  | pauli q f => pauli (j q) f
  | u1 q u => u1 (j q) u
  | ccx q q' c => ccx (j q) (j q') c
  | prepS q ψ => prepS (j q) ψ

/-- The outcomes of a location are those of the placed location. -/
def mapO {Q' : Type} (j : Q → Q') : (a : QOp Q R) → a.O → (a.map j).O
  | prep _, x => x
  | had _, x => x
  | cx _ _, x => x
  | meas _ _, x => x
  | measX _ _, x => x
  | pauli _ _, x => x
  | u1 _ _, x => x
  | ccx _ _ _, x => x
  | prepS _ _, x => x

/-- A location which is not a measurement. -/
def NoMeas : QOp Q R → Prop
  | meas _ _ => False
  | measX _ _ => False
  | _ => True

theorem upd_of_noMeas : ∀ (a : QOp Q R), a.NoMeas → ∀ (r : R) (o : a.O), a.upd r o = r
  | prep _, _, _, _ => rfl
  | had _, _, _, _ => rfl
  | cx _ _, _, _, _ => rfl
  | meas _ _, h, _, _ => absurd h id
  | measX _ _, h, _, _ => absurd h id
  | pauli _ _, _, _, _ => rfl
  | u1 _ _, _, _, _ => rfl
  | ccx _ _ _, _, _, _ => rfl
  | prepS _ _, _, _, _ => rfl

theorem noMeas_map {Q' : Type} (j : Q → Q') : ∀ (a : QOp Q R), a.NoMeas → (a.map j).NoMeas
  | prep _, _ => trivial
  | had _, _ => trivial
  | cx _ _, _ => trivial
  | meas _ _, h => h
  | measX _ _, h => h
  | pauli _ _, _ => trivial
  | u1 _ _, _ => trivial
  | ccx _ _ _, _ => trivial
  | prepS _ _, _ => trivial

/-- **Reading and writing the memory through a lens** (`get`, `set`): a location of a gadget whose
memory is a part of a larger memory. -/
def mapMem {R' : Type} (get : R' → R) (set : R' → R → R') : QOp Q R → QOp Q R'
  | prep q => prep q
  | had q => had q
  | cx q q' => cx q q'
  | meas q w => meas q fun r o => set r (w (get r) o)
  | measX q w => measX q fun r o => set r (w (get r) o)
  | pauli q f => pauli q fun r => f (get r)
  | u1 q u => u1 q fun r => u (get r)
  | ccx q q' c => ccx q q' fun r => c (get r)
  | prepS q ψ => prepS q ψ

/-- **The memory updates of a location read through a lawful lens.** -/
theorem mapMem_upd {R' : Type} {get : R' → R} {set : R' → R → R'} (hs : ∀ r, set r (get r) = r) :
    ∀ (a : QOp Q R) (r : R') (o : (a.mapMem get set).O), ∃ o' : a.O,
      (a.mapMem get set).upd r o = set r (a.upd (get r) o')
  | prep _, r, o => ⟨o, (hs r).symm⟩
  | had _, r, o => ⟨o, (hs r).symm⟩
  | cx _ _, r, o => ⟨o, (hs r).symm⟩
  | meas _ _, _, o => ⟨o, rfl⟩
  | measX _ _, _, o => ⟨o, rfl⟩
  | pauli _ _, r, o => ⟨o, (hs r).symm⟩
  | u1 _ _, r, o => ⟨o, (hs r).symm⟩
  | ccx _ _ _, r, o => ⟨o, (hs r).symm⟩
  | prepS _ _, r, o => ⟨o, (hs r).symm⟩

variable [DecidableEq Q]

/-- The qubits of a location. -/
def supp : QOp Q R → Finset Q
  | prep q => {q}
  | had q => {q}
  | cx q q' => {q, q'}
  | meas q _ => {q}
  | measX q _ => {q}
  | pauli q _ => {q}
  | u1 q _ => {q}
  | ccx q q' _ => {q, q'}
  | prepS q _ => {q}

variable [Fintype Q]

/-- **The ideal Kraus operator of the outcome `o`, the memory being `r`.** -/
noncomputable def gate : (a : QOp Q R) → R → a.O → Matrix (Q → F2) (Q → F2) ℂ
  | prep q, _, x => place1 q (ket0bra x)
  | had q, _, _ => place1 q hadM
  | cx q q', _, _ => cxQ q q'
  | meas q _, _, o => place1 q (hZ o)
  | measX q _, _, o => place1 q (hX o)
  | pauli q f, r, _ => place1 q (pauliM (f r).1 (f r).2)
  | u1 q u, r, _ => place1 q (u r)
  | ccx q q' c, r, _ => if c r then cxQ q q' else 1
  | prepS q ψ, _, x => place1 q (rawBra ψ x)

/-- The ideal instrument of a location, the memory being `r`. -/
noncomputable def gateK (a : QOp Q R) (r : R) : KFam (Q → F2) :=
  ⟨a.O, a.gate r⟩

omit [Fintype Q] in
theorem mapMem_supp {R' : Type} (get : R' → R) (set : R' → R → R') :
    ∀ a : QOp Q R, (a.mapMem get set).supp = a.supp
  | prep _ => rfl
  | had _ => rfl
  | cx _ _ => rfl
  | meas _ _ => rfl
  | measX _ _ => rfl
  | pauli _ _ => rfl
  | u1 _ _ => rfl
  | ccx _ _ _ => rfl
  | prepS _ _ => rfl

theorem mapMem_gate {R' : Type} {get : R' → R}
    {set : R' → R → R'} (hs : ∀ r, set r (get r) = r) :
    ∀ (a : QOp Q R) (r : R') (o : (a.mapMem get set).O), ∃ o' : a.O,
      (a.mapMem get set).upd r o = set r (a.upd (get r) o') ∧
        (a.mapMem get set).gate r o = a.gate (get r) o'
  | prep _, r, o => ⟨o, (hs r).symm, rfl⟩
  | had _, r, o => ⟨o, (hs r).symm, rfl⟩
  | cx _ _, r, o => ⟨o, (hs r).symm, rfl⟩
  | meas _ _, _, o => ⟨o, rfl, rfl⟩
  | measX _ _, _, o => ⟨o, rfl, rfl⟩
  | pauli _ _, r, o => ⟨o, (hs r).symm, rfl⟩
  | u1 _ _, r, o => ⟨o, (hs r).symm, rfl⟩
  | ccx _ _ _, r, o => ⟨o, (hs r).symm, rfl⟩
  | prepS _ _, r, o => ⟨o, (hs r).symm, rfl⟩

end QOp

/-! ### Placing operators along injective maps of the qubits -/

section LiftI

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]

omit [Fintype α] [Fintype β] [DecidableEq β] in
theorem offImg_comp {ι : α → β} {α' : Type} {ι' : α' → α} (hι : Function.Injective ι)
    {σ τ : β → F2} : OffImg (ι ∘ ι') σ τ ↔ OffImg ι σ τ ∧ OffImg ι' (σ ∘ ι) (τ ∘ ι) := by
  constructor
  · intro h
    refine ⟨fun b hb => h b fun a' ha' => hb (ι' a') ha', fun a ha => ?_⟩
    exact h (ι a) fun a' ha' => ha a' (hι ha')
  · rintro ⟨h1, h2⟩ b hb
    by_cases hb' : ∃ a, ι a = b
    · obtain ⟨a, rfl⟩ := hb'
      exact h2 a fun a' ha' => hb a' (by rw [Function.comp_apply, ha'])
    · exact h1 b fun a ha => hb' ⟨a, ha⟩

/-- **Placing along a composite map.** -/
theorem liftI_liftI [DecidableEq α] {α' : Type} [Fintype α'] {ι : α → β} {ι' : α' → α}
    (hι : Function.Injective ι)
    (M : Matrix (α' → F2) (α' → F2) ℂ) : liftI ι (liftI ι' M) = liftI (ι ∘ ι') M := by
  ext σ τ
  simp only [liftI, Matrix.of_apply]
  by_cases h1 : OffImg ι σ τ
  · rw [ite_eq_left h1]
    by_cases h2 : OffImg ι' (σ ∘ ι) (τ ∘ ι)
    · rw [ite_eq_left h2, ite_eq_left ((offImg_comp hι).2 ⟨h1, h2⟩)]
      rfl
    · rw [ite_eq_right h2, ite_eq_right fun h => h2 ((offImg_comp hι).1 h).2]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 ((offImg_comp hι).1 h).1]

/-- **A single-qubit operator placed along an injective map.** -/
theorem liftI_place1 [DecidableEq α] {ι : α → β} (hι : Function.Injective ι) (a : α)
    (u : Matrix F2 F2 ℂ) :
    liftI ι (place1 a u) = place1 (ι a) u := by
  rw [place1, liftI_piKron hι, place1]
  congr 1
  funext b
  by_cases h : ∃ a', ι a' = b
  · obtain ⟨a', rfl⟩ := h
    rw [dite_choose hι]
    by_cases ha : a' = a
    · subst ha
      simp
    · rw [Function.update_of_ne ha, Function.update_of_ne fun h => ha (hι h)]
  · rw [dite_eq_right h, Function.update_of_ne fun h' => h ⟨a, h'.symm⟩]

/-- **A `CNOT` placed along an injective map.** -/
theorem liftI_cxQ [DecidableEq α] {ι : α → β} (hι : Function.Injective ι) (q q' : α) :
    liftI ι (cxQ q q') = cxQ (ι q) (ι q') := by
  ext σ τ
  simp only [liftI, cxQ, DepthOne.permM_apply, Matrix.of_apply]
  have key : σ = cxMap (ι q) (ι q') τ ↔ OffImg ι σ τ ∧ σ ∘ ι = cxMap q q' (τ ∘ ι) := by
    constructor
    · rintro rfl
      refine ⟨fun b hb => ?_, funext fun a => ?_⟩
      · rw [cxMap, Function.update_of_ne fun h => hb q' h.symm]
      · simp only [cxMap, Function.comp_apply, Function.update_apply, hι.eq_iff]
    · rintro ⟨h1, h2⟩
      funext b
      by_cases hb : ∃ a, ι a = b
      · obtain ⟨a, rfl⟩ := hb
        have := congrFun h2 a
        simp only [cxMap, Function.comp_apply, Function.update_apply, hι.eq_iff] at this ⊢
        exact this
      · rw [cxMap, Function.update_of_ne fun h => hb ⟨q', h.symm⟩]
        exact h1 b fun a ha => hb ⟨a, ha⟩
  by_cases h : σ = cxMap (ι q) (ι q') τ
  · obtain ⟨h1, h2⟩ := key.1 h
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h]
  · rw [ite_eq_right h]
    by_cases h1 : OffImg ι σ τ
    · rw [ite_eq_left h1, ite_eq_right fun h2 => h (key.2 ⟨h1, h2⟩)]
    · rw [ite_eq_right h1]

/-- **A `CNOT` applied or not, placed along an injective map.** -/
theorem liftI_ite_cxQ [DecidableEq α] {ι : α → β} (hι : Function.Injective ι) (q q' : α)
    (b : Bool) :
    liftI ι (if b then cxQ q q' else 1) = if b then cxQ (ι q) (ι q') else 1 := by
  cases b
  · exact liftI_one ι
  · exact liftI_cxQ hι q q'

/-- **The ideal Kraus operators of a location placed along an injective map.** -/
theorem QOp.liftI_gate [DecidableEq α] {R : Type} {ι : α → β} (hι : Function.Injective ι) :
    ∀ (a : QOp α R) (r : R) (o : a.O), liftI ι (a.gate r o) = (a.map ι).gate r (a.mapO ι o)
  | QOp.prep q, _, _ => liftI_place1 hι q _
  | QOp.had q, _, _ => liftI_place1 hι q _
  | QOp.cx q q', _, _ => liftI_cxQ hι q q'
  | QOp.meas q _, _, _ => liftI_place1 hι q _
  | QOp.measX q _, _, _ => liftI_place1 hι q _
  | QOp.pauli q _, _, _ => liftI_place1 hι q _
  | QOp.u1 q _, _, _ => liftI_place1 hι q _
  | QOp.ccx q q' c, r, _ => liftI_ite_cxQ hι q q' (c r)
  | QOp.prepS q _, _, _ => liftI_place1 hι q _

omit [Fintype α] [Fintype β] in
theorem QOp.map_supp [DecidableEq α] {R : Type} {ι : α → β} (hι : Function.Injective ι) :
    ∀ a : QOp α R, (a.map ι).supp = a.supp.map ⟨ι, hι⟩
  | QOp.prep q => by simp [QOp.map, QOp.supp]
  | QOp.had q => by simp [QOp.map, QOp.supp]
  | QOp.cx q q' => by simp [QOp.map, QOp.supp]
  | QOp.meas q _ => by simp [QOp.map, QOp.supp]
  | QOp.measX q _ => by simp [QOp.map, QOp.supp]
  | QOp.pauli q _ => by simp [QOp.map, QOp.supp]
  | QOp.u1 q _ => by simp [QOp.map, QOp.supp]
  | QOp.ccx q q' _ => by simp [QOp.map, QOp.supp]
  | QOp.prepS q _ => by simp [QOp.map, QOp.supp]

theorem prodUpTo_liftI' [DecidableEq α] {ι : α → β} (hι : Function.Injective ι)
    (Z : ℕ → Matrix (α → F2) (α → F2) ℂ) :
    ∀ n, prodUpTo (fun t => liftI ι (Z t)) n = liftI ι (prodUpTo Z n)
  | 0 => (liftI_one ι).symm
  | n + 1 => by rw [prodUpTo_succ, prodUpTo_liftI' hι Z n, ← liftI_mul hι]; rfl

/-- **The Kraus operators of a placed location are placed Kraus operators.** -/
theorem QOp.exists_liftI_gate [DecidableEq α] {R : Type} {ι : α → β} (hι : Function.Injective ι) :
    ∀ (a : QOp α R) (r : R) (o : (a.map ι).O), ∃ o' : a.O,
      (a.map ι).gate r o = liftI ι (a.gate r o')
  | QOp.prep q, _, o => ⟨o, (liftI_place1 hι q _).symm⟩
  | QOp.had q, _, o => ⟨o, (liftI_place1 hι q _).symm⟩
  | QOp.cx q q', _, o => ⟨o, (liftI_cxQ hι q q').symm⟩
  | QOp.meas q _, _, o => ⟨o, (liftI_place1 hι q _).symm⟩
  | QOp.measX q _, _, o => ⟨o, (liftI_place1 hι q _).symm⟩
  | QOp.pauli q _, _, o => ⟨o, (liftI_place1 hι q _).symm⟩
  | QOp.u1 q _, _, o => ⟨o, (liftI_place1 hι q _).symm⟩
  | QOp.ccx q q' c, r, o => ⟨o, (liftI_ite_cxQ hι q q' (c r)).symm⟩
  | QOp.prepS q _, _, o => ⟨o, (liftI_place1 hι q _).symm⟩

/-- **A placed location: its Kraus operators are placed Kraus operators, with the same memory
update.** -/
theorem QOp.exists_liftI_gate_upd [DecidableEq α] {R : Type} {ι : α → β}
    (hι : Function.Injective ι) :
    ∀ (a : QOp α R) (r : R) (o : (a.map ι).O), ∃ o' : a.O,
      (a.map ι).gate r o = liftI ι (a.gate r o') ∧ ∀ r', (a.map ι).upd r' o = a.upd r' o'
  | QOp.prep q, _, o => ⟨o, (liftI_place1 hι q _).symm, fun _ => rfl⟩
  | QOp.had q, _, o => ⟨o, (liftI_place1 hι q _).symm, fun _ => rfl⟩
  | QOp.cx q q', _, o => ⟨o, (liftI_cxQ hι q q').symm, fun _ => rfl⟩
  | QOp.meas q _, _, o => ⟨o, (liftI_place1 hι q _).symm, fun _ => rfl⟩
  | QOp.measX q _, _, o => ⟨o, (liftI_place1 hι q _).symm, fun _ => rfl⟩
  | QOp.pauli q _, _, o => ⟨o, (liftI_place1 hι q _).symm, fun _ => rfl⟩
  | QOp.u1 q _, _, o => ⟨o, (liftI_place1 hι q _).symm, fun _ => rfl⟩
  | QOp.ccx q q' c, r, o => ⟨o, (liftI_ite_cxQ hι q q' (c r)).symm, fun _ => rfl⟩
  | QOp.prepS q _, _, o => ⟨o, (liftI_place1 hι q _).symm, fun _ => rfl⟩

/-- **An operator supported on the image of an injective map is placed along it.** -/
theorem exists_liftI_of_isSupportedOn {ι : α → β} (hι : Function.Injective ι)
    {M : Matrix (β → F2) (β → F2) ℂ} {S : Finset α} (hM : ManyBody.IsSupportedOn M (S.map ⟨ι, hι⟩))
        :
    ∃ N : Matrix (α → F2) (α → F2) ℂ, M = liftI ι N ∧ ManyBody.IsSupportedOn N S := by
  have hval : ∀ (u : α → F2) (a : α), glueI ι u 0 (ι a) = u a := fun u a =>
    congrFun (glueI_comp hι u 0) a
  have hoff : ∀ (u : α → F2) (b : β), (∀ a, ι a ≠ b) → glueI ι u 0 b = 0 := fun u b hb =>
    offImg_glueI ι u 0 b hb
  have hmem : ∀ a, ι a ∈ S.map ⟨ι, hι⟩ ↔ a ∈ S := fun a => Finset.mem_map' ⟨ι, hι⟩
  refine ⟨Matrix.of fun u u' => M (glueI ι u 0) (glueI ι u' 0), ?_, ?_, ?_⟩
  · ext σ τ
    simp only [liftI, Matrix.of_apply]
    by_cases ho : OffImg ι σ τ
    · rw [ite_eq_left ho]
      refine hM.apply_eq (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_)
      · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hv
        simp only [Function.Embedding.coeFn_mk, hval, Function.comp_apply]
      · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hv
        simp only [Function.Embedding.coeFn_mk, hval, Function.comp_apply]
      · by_cases hb : ∃ a, ι a = v
        · obtain ⟨a, rfl⟩ := hb
          rw [hval, hval]
          rfl
        · push Not at hb
          rw [hoff _ v hb, hoff _ v hb]
          exact ⟨fun _ => rfl, fun _ => ho v hb⟩
    · rw [ite_eq_right ho]
      simp only [OffImg, not_forall] at ho
      obtain ⟨v, hv, hne⟩ := ho
      exact hM.apply_eq_zero (fun h => by
        obtain ⟨a, -, ha⟩ := Finset.mem_map.1 h
        exact hv a ha) hne
  · rintro u u' ⟨a, ha, hne⟩
    simp only [Matrix.of_apply]
    exact hM.apply_eq_zero (v := ι a) (fun h => ha ((hmem a).1 h)) (by rw [hval, hval]; exact hne)
  · intro u u' w w' h1 h2 h3 h4
    simp only [Matrix.of_apply]
    refine hM.apply_eq (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hv
      simp only [Function.Embedding.coeFn_mk, hval]
      exact h1 a ha
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hv
      simp only [Function.Embedding.coeFn_mk, hval]
      exact h2 a ha
    · by_cases hb : ∃ a, ι a = v
      · obtain ⟨a, rfl⟩ := hb
        have ha : a ∉ S := fun h => hv ((hmem a).2 h)
        rw [hval, hval, hval, hval, h3 a ha, h4 a ha]
        exact ⟨fun _ => rfl, fun _ => rfl⟩
      · push Not at hb
        rw [hoff _ v hb, hoff _ v hb, hoff _ v hb, hoff _ v hb]

end LiftI

theorem cxMap_of_notMem {Q : Type} [DecidableEq Q] {q q' v : Q}
    (hv : v ∉ ({q, q'} : Finset Q)) (τ : Q → F2) : cxMap q q' τ v = τ v := by
  have hv' : v ≠ q' := fun h => hv (by simp [h])
  simp only [cxMap, Function.update_of_ne hv']

theorem cxMap_congr {Q : Type} [DecidableEq Q] {q q' v : Q} {τ τ' : Q → F2}
    (h : ∀ v ∈ ({q, q'} : Finset Q), τ v = τ' v) (hv : v ∈ ({q, q'} : Finset Q)) :
    cxMap q q' τ v = cxMap q q' τ' v := by
  simp only [cxMap, Function.update_apply]
  split_ifs
  · rw [h q' (by simp), h q (by simp)]
  · exact h v hv

theorem isSupportedOn_cxQ {Q : Type} [Fintype Q] [DecidableEq Q] (q q' : Q) :
    ManyBody.IsSupportedOn (cxQ q q') ({q, q'} : Finset Q) := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · simp only [cxQ, DepthOne.permM_apply]
    rw [ite_eq_right]
    rintro rfl
    exact hne (cxMap_of_notMem hv τ)
  · simp only [cxQ, DepthOne.permM_apply]
    have hiff : σ = cxMap q q' τ ↔ σ' = cxMap q q' τ' := by
      constructor
      · intro h
        funext v
        by_cases hv : v ∈ ({q, q'} : Finset Q)
        · rw [← h1 v hv, h, cxMap_congr h2 hv]
        · rw [cxMap_of_notMem hv]
          exact h4 v hv
      · intro h
        funext v
        by_cases hv : v ∈ ({q, q'} : Finset Q)
        · rw [h1 v hv, h, cxMap_congr h2 hv]
        · rw [cxMap_of_notMem hv]
          exact h3 v hv
    by_cases h : σ = cxMap q q' τ
    · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (hiff.2 h')]

theorem QOp.isSupportedOn_gate {Q R : Type} [Fintype Q] [DecidableEq Q] :
    ∀ (a : QOp Q R) (r : R) (o : a.O), ManyBody.IsSupportedOn (a.gate r o) a.supp
  | QOp.prep q, _, _ => isSupportedOn_place1 q _
  | QOp.had q, _, _ => isSupportedOn_place1 q _
  | QOp.cx q q', _, _ => isSupportedOn_cxQ q q'
  | QOp.meas q _, _, _ => isSupportedOn_place1 q _
  | QOp.measX q _, _, _ => isSupportedOn_place1 q _
  | QOp.pauli q _, _, _ => isSupportedOn_place1 q _
  | QOp.u1 q _, _, _ => isSupportedOn_place1 q _
  | QOp.ccx q q' c, r, _ => by
    by_cases h : c r
    · simp only [QOp.gate, h, ite_true]
      exact isSupportedOn_cxQ q q'
    · simp only [QOp.gate, h, Bool.false_eq_true, ite_false]
      exact ManyBody.isSupportedOn_one _
  | QOp.prepS q _, _, _ => isSupportedOn_place1 q _

/-! ### Slices between configurations of part of the qubits -/

section Slice

variable {α γ β : Type} (e : α ⊕ γ ≃ β)

/-- The configuration `σ` on the qubits `e (inl ·)` and `c` on the qubits `e (inr ·)`. -/
def glueE (σ : α → F2) (c : γ → F2) : β → F2 :=
  fun b => Sum.elim σ c (e.symm b)

theorem glueE_inl (σ : α → F2) (c : γ → F2) (a : α) : glueE e σ c (e (Sum.inl a)) = σ a := by
  simp [glueE]

theorem glueE_inr (σ : α → F2) (c : γ → F2) (g : γ) : glueE e σ c (e (Sum.inr g)) = c g := by
  simp [glueE]

/-- The splitting of the configurations. -/
def splitE : (β → F2) ≃ (α → F2) × (γ → F2) where
  toFun ρ := (fun a => ρ (e (Sum.inl a)), fun g => ρ (e (Sum.inr g)))
  invFun p := glueE e p.1 p.2
  left_inv ρ := by
    funext b
    simp only [glueE]
    obtain ⟨x, rfl⟩ := e.surjective b
    rcases x with a | g <;> simp
  right_inv p := by
    obtain ⟨σ, c⟩ := p
    simp [glueE]

theorem sum_glueE [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] [Fintype β]
    [DecidableEq β]
    (f : (β → F2) → ℂ) : ∑ ρ, f ρ = ∑ c, ∑ σ, f (glueE e σ c) := by
  rw [Fintype.sum_equiv (splitE e) f (fun p => f (glueE e p.1 p.2))
    (fun ρ => congrArg f ((splitE e).left_inv ρ).symm), Fintype.sum_prod_type, Finset.sum_comm]

/-- **The slice of an operator between the configurations `c`, `c'` of the qubits `γ`**: an
operator on the qubits `α`. -/
def csl (c c' : γ → F2) (M : Matrix (β → F2) (β → F2) ℂ) : Matrix (α → F2) (α → F2) ℂ :=
  Matrix.of fun σ τ => M (glueE e σ c) (glueE e τ c')

theorem csl_apply (c c' : γ → F2) (M : Matrix (β → F2) (β → F2) ℂ) (σ τ : α → F2) :
    csl e c c' M σ τ = M (glueE e σ c) (glueE e τ c') :=
  rfl

theorem csl_add (c c' : γ → F2) (M N : Matrix (β → F2) (β → F2) ℂ) :
    csl e c c' (M + N) = csl e c c' M + csl e c c' N := by
  ext
  rfl

theorem csl_smul (c c' : γ → F2) (k : ℂ) (M : Matrix (β → F2) (β → F2) ℂ) :
    csl e c c' (k • M) = k • csl e c c' M := by
  ext
  rfl

theorem csl_zero (c c' : γ → F2) : csl e c c' (0 : Matrix (β → F2) (β → F2) ℂ) = 0 := by
  ext
  rfl

/-- **Slices of a product**: a sum over the intermediate configurations. -/
theorem csl_mul [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] [Fintype β] [DecidableEq β]
    (c c'' : γ → F2) (M N : Matrix (β → F2) (β → F2) ℂ) :
    csl e c c'' (M * N) = ∑ c', csl e c c' M * csl e c' c'' N := by
  ext σ τ
  rw [csl_apply, Matrix.mul_apply, sum_glueE e, Matrix.sum_apply]
  rfl

theorem offImg_glueE_inl (σ τ : α → F2) (c c' : γ → F2) :
    OffImg (e ∘ Sum.inl) (glueE e σ c) (glueE e τ c') ↔ c = c' := by
  constructor
  · intro h
    funext g
    have := h (e (Sum.inr g)) fun a ha => by simpa using e.injective ha
    rwa [glueE_inr, glueE_inr] at this
  · rintro rfl b hb
    obtain ⟨x, rfl⟩ := e.surjective b
    rcases x with a | g
    · exact absurd rfl (hb a)
    · rw [glueE_inr, glueE_inr]

theorem offImg_glueE_inr (σ τ : α → F2) (c c' : γ → F2) :
    OffImg (e ∘ Sum.inr) (glueE e σ c) (glueE e τ c') ↔ σ = τ := by
  constructor
  · intro h
    funext a
    have := h (e (Sum.inl a)) fun g hg => by simpa using e.injective hg
    rwa [glueE_inl, glueE_inl] at this
  · rintro rfl b hb
    obtain ⟨x, rfl⟩ := e.surjective b
    rcases x with a | g
    · rw [glueE_inl, glueE_inl]
    · exact absurd rfl (hb g)

theorem glueE_comp_inl (σ : α → F2) (c : γ → F2) : glueE e σ c ∘ (e ∘ Sum.inl) = σ := by
  funext a
  exact glueE_inl e σ c a

theorem glueE_comp_inr (σ : α → F2) (c : γ → F2) : glueE e σ c ∘ (e ∘ Sum.inr) = c := by
  funext g
  exact glueE_inr e σ c g

/-- **An operator on the qubits `α`, read between two configurations of `γ`.** -/
theorem csl_liftI_inl [Fintype α] [Fintype β] [DecidableEq β] [Fintype γ]
    (c c' : γ → F2) (A : Matrix (α → F2) (α → F2) ℂ) :
    csl e c c' (liftI (e ∘ Sum.inl) A) = if c = c' then A else 0 := by
  ext σ τ
  rw [csl_apply, liftI, Matrix.of_apply, glueE_comp_inl, glueE_comp_inl]
  by_cases h : c = c'
  · rw [ite_eq_left ((offImg_glueE_inl e σ τ c c').2 h), ite_eq_left h]
  · rw [ite_eq_right fun h' => h ((offImg_glueE_inl e σ τ c c').1 h'), ite_eq_right h,
      Matrix.zero_apply]

/-- **An operator on the qubits `γ`, read between two of their configurations.** -/
theorem csl_liftI_inr [Fintype α] [Fintype β] [DecidableEq β] [Fintype γ]
    (c c' : γ → F2) (B : Matrix (γ → F2) (γ → F2) ℂ) :
    csl e c c' (liftI (e ∘ Sum.inr) B) = B c c' • (1 : Matrix (α → F2) (α → F2) ℂ) := by
  ext σ τ
  rw [csl_apply, liftI, Matrix.of_apply, glueE_comp_inr, glueE_comp_inr, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases h : σ = τ
  · rw [ite_eq_left ((offImg_glueE_inr e σ τ c c').2 h), ite_eq_left h, mul_one]
  · rw [ite_eq_right fun h' => h ((offImg_glueE_inr e σ τ c c').1 h'), ite_eq_right h,
      mul_zero]

theorem csl_one [Fintype α] [Fintype γ] [Fintype β] (c c' : γ → F2) :
    csl e c c' (1 : Matrix (β → F2) (β → F2) ℂ) = if c = c' then 1 else 0 := by
  classical
  rw [← liftI_one (e ∘ Sum.inl), csl_liftI_inl]

/-- **An operator on `α` times an operator on `γ`, read between two configurations of `γ`.** -/
theorem csl_liftI_mul [Fintype α] [Fintype γ] [Fintype β] [DecidableEq β]
    (c c' : γ → F2) (A : Matrix (α → F2) (α → F2) ℂ)
    (B : Matrix (γ → F2) (γ → F2) ℂ) :
    csl e c c' (liftI (e ∘ Sum.inl) A * liftI (e ∘ Sum.inr) B) = B c c' • A := by
  classical
  rw [csl_mul, Finset.sum_eq_single c (fun c'' _ h => by
    rw [csl_liftI_inl, ite_eq_right (Ne.symm h), Matrix.zero_mul]) (fun h => absurd (mem_univ _) h),
    csl_liftI_inl, ite_eq_left rfl, csl_liftI_inr, Matrix.mul_smul, Matrix.mul_one]

/-- **Record trajectories**: if every factor `Y l`, read from the configuration `cs l` of the
qubits `γ`, moves it to `cs (l + 1)` and acts as `X l` on the qubits `α`, the product read from
`cs 0` lands on `cs n` and acts as the product of the `X l`. -/
theorem csl_prodUpTo [Fintype α] [DecidableEq α] [Fintype γ] [Fintype β] [DecidableEq β]
    (Y : ℕ → Matrix (β → F2) (β → F2) ℂ) (X : ℕ → Matrix (α → F2) (α → F2) ℂ)
    (cs : ℕ → γ → F2) :
    ∀ n, (∀ l < n, ∀ c, csl e c (cs l) (Y l) = if c = cs (l + 1) then X l else 0) →
      ∀ c, csl e c (cs 0) (prodUpTo Y n) = if c = cs n then prodUpTo X n else 0
  | 0, _, c => by rw [prodUpTo_zero, prodUpTo_zero, csl_one]
  | n + 1, h, c => by
    classical
    rw [prodUpTo_succ, csl_mul, Finset.sum_eq_single (cs n) (fun c' _ hc' => by
      rw [csl_prodUpTo Y X cs n (fun l hl => h l (by omega)) c', ite_eq_right hc',
        Matrix.mul_zero]) (fun h' => absurd (mem_univ _) h'),
      csl_prodUpTo Y X cs n (fun l hl => h l (by omega)) (cs n), ite_eq_left rfl,
      h n (by omega) c, prodUpTo_succ]
    split_ifs <;> simp

/-- **The slices of an operator supported on qubits of `α` are supported on them.** -/
theorem csl_isSupportedOn {M : Matrix (β → F2) (β → F2) ℂ} {S : Finset α}
    (hM : ManyBody.IsSupportedOn M (S.map ⟨e ∘ Sum.inl, e.injective.comp Sum.inl_injective⟩))
    (c c' : γ → F2) : ManyBody.IsSupportedOn (csl e c c' M) S := by
  have hmem : ∀ a, e (Sum.inl a) ∈ S.map ⟨e ∘ Sum.inl, e.injective.comp Sum.inl_injective⟩ ↔
      a ∈ S := fun a => Finset.mem_map' ⟨e ∘ Sum.inl, e.injective.comp Sum.inl_injective⟩
  refine ⟨fun σ τ ⟨a, ha, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · rw [csl_apply]
    exact hM.apply_eq_zero (v := e (Sum.inl a)) (fun h => ha ((hmem a).1 h))
      (by rw [glueE_inl, glueE_inl]; exact hne)
  · rw [csl_apply, csl_apply]
    refine hM.apply_eq (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hv
      simp only [Function.Embedding.coeFn_mk, Function.comp_apply, glueE_inl]
      exact h1 a ha
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hv
      simp only [Function.Embedding.coeFn_mk, Function.comp_apply, glueE_inl]
      exact h2 a ha
    · obtain ⟨x, rfl⟩ := e.surjective v
      rcases x with a | g
      · have ha : a ∉ S := fun h => hv ((hmem a).2 h)
        rw [glueE_inl, glueE_inl, glueE_inl, glueE_inl]
        exact ⟨fun _ => h4 a ha, fun _ => h3 a ha⟩
      · rw [glueE_inr, glueE_inr, glueE_inr, glueE_inr]

end Slice

/-! ### Environment slices of chains of memory-controlled instruments -/

section Chain

variable {L E Mr R : Type} [Fintype L] [DecidableEq L] [Fintype E] [DecidableEq E]

/-- The products, in time order, of one operator of `S l r r'` for each of the first `m` steps,
along a trajectory of the memory from `r` to `r'` (`S l r r'`: the operators of the step `l`
when the memory goes from `r` to `r'`). -/
def pathSet (S : ℕ → R → R → Set (Matrix L L ℂ)) (m : ℕ) (r r' : R) : Set (Matrix L L ℂ) :=
  {M | ∃ (rs : ℕ → R) (Y : ℕ → Matrix L L ℂ), rs 0 = r ∧ rs m = r' ∧
    (∀ l < m, Y l ∈ S l (rs l) (rs (l + 1))) ∧ M = prodUpTo Y m}

/-- **The environment slices of a chain of memory-controlled instruments** are combinations of
products of one operator per location, from sets depending on the memory read (through `rd`)
before and after the location, along the path of the memory. -/
theorem esl_cmChain_mem (f : ℕ → CKFam (L × E) Mr) (rd : Mr → R) (a0 : ℕ)
    (S : ℕ → R → R → Set (Matrix L L ℂ)) (N : ℕ)
    (hf : ∀ l < N, ∀ mr k (e e' : E), esl e e' (((f (a0 + l)).fam mr).op k) ∈
      Submodule.span ℂ (S l (rd mr) (rd ((f (a0 + l)).nxt mr k)))) :
    ∀ m ≤ N, ∀ mr p (e e' : E), esl e e' (((CKFam.chain f a0 m).fam mr).op p) ∈
      Submodule.span ℂ (pathSet S m (rd mr) (rd ((CKFam.chain f a0 m).nxt mr p)))
  | 0, _, mr, p, e, e' => by
    change esl e e' 1 ∈ Submodule.span ℂ (pathSet S 0 (rd mr) (rd mr))
    rw [esl_one]
    have h1 : (1 : Matrix L L ℂ) ∈ pathSet S 0 (rd mr) (rd mr) :=
      ⟨fun _ => rd mr, fun _ => 1, rfl, rfl, fun l hl => absurd hl (Nat.not_lt_zero _), rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span h1)
  | m + 1, hm, mr, ⟨p, k⟩, e, e' => by
    change esl e e' (((f (a0 + m)).fam ((CKFam.chain f a0 m).nxt mr p)).op k *
      ((CKFam.chain f a0 m).fam mr).op p) ∈ Submodule.span ℂ (pathSet S (m + 1) (rd mr)
        (rd ((f (a0 + m)).nxt ((CKFam.chain f a0 m).nxt mr p) k)))
    rw [esl_mul]
    refine Submodule.sum_mem _ fun e'' _ => ?_
    have h := Submodule.mul_mem_mul (hf m (by omega) ((CKFam.chain f a0 m).nxt mr p) k e e'')
      (esl_cmChain_mem f rd a0 S N hf m (by omega) mr p e'' e')
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨X, hX, _, ⟨rs, Y, h0, hm', hY, rfl⟩, rfl⟩
    refine ⟨fun l => if l = m + 1 then rd ((f (a0 + m)).nxt ((CKFam.chain f a0 m).nxt mr p) k)
      else rs l, Function.update Y m X, by simpa using h0, by simp, fun l hl => ?_, ?_⟩
    · dsimp only
      by_cases h : l = m
      · subst h
        rw [Function.update_self, ite_eq_right (by omega), ite_eq_left rfl, hm']
        exact hX
      · rw [Function.update_of_ne h, ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hY l (by omega)
    · rw [prodUpTo_succ, Function.update_self]
      congr 1
      exact prodUpTo_congr fun t ht => (Function.update_of_ne (Nat.ne_of_lt ht) _ _).symm

end Chain

/-! ### Products of combinations -/

/-- **A product of combinations is a combination of products.** -/
theorem prodUpTo_mem_span {X : Type} [Fintype X] [DecidableEq X]
    (S : ℕ → Set (Matrix X X ℂ)) :
    ∀ (n : ℕ) (Y : ℕ → Matrix X X ℂ), (∀ l < n, Y l ∈ Submodule.span ℂ (S l)) →
      prodUpTo Y n ∈ Submodule.span ℂ (prodSet S n)
  | 0, Y, _ => Submodule.subset_span ⟨Y, fun l hl => absurd hl (Nat.not_lt_zero _), rfl⟩
  | n + 1, Y, hY => by
    rw [prodUpTo_succ]
    have h := Submodule.mul_mem_mul (hY n (by omega))
      (prodUpTo_mem_span S n Y fun l hl => hY l (by omega))
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨A, hA, _, ⟨Z, hZ, rfl⟩, rfl⟩
    refine ⟨Function.update Z n A, fun l hl => ?_, ?_⟩
    · by_cases h : l = n
      · subst h
        simpa using hA
      · rw [Function.update_of_ne h]
        exact hZ l (by omega)
    · rw [prodUpTo_succ, Function.update_self]
      congr 1
      exact prodUpTo_congr fun t ht => (Function.update_of_ne (Nat.ne_of_lt ht) _ _).symm

/-! ### Realizations of a gadget with memory-dependent block-local faults -/

section Real

variable {Q R : Type} [Fintype Q] [DecidableEq Q]

/-- **The environment slices of the location `m`, the memory going from `r` to `r'`**: on the fault
path, any operator on the qubits of the location, the memory updated noiselessly from some
reported outcome; otherwise the ideal Kraus operator of an outcome updating the memory to `r'`. -/
def mLocSet (op : ℕ → QOp Q R) (F : Finset ℕ) (m : ℕ) (r r' : R) :
    Set (Matrix (Q → F2) (Q → F2) ℂ) :=
  if m ∈ F then {Y | ManyBody.IsSupportedOn Y (op m).supp ∧ ∃ o, r' = (op m).upd r o}
  else {Y | ∃ o, r' = (op m).upd r o ∧ Y = (op m).gate r o}

theorem mLocSet_supp {op : ℕ → QOp Q R} {F : Finset ℕ} {m : ℕ} {r r' : R}
    {Y : Matrix (Q → F2) (Q → F2) ℂ} (h : Y ∈ mLocSet op F m r r') :
    ManyBody.IsSupportedOn Y (op m).supp := by
  unfold mLocSet at h
  split_ifs at h
  · exact h.1
  · obtain ⟨o, -, rfl⟩ := h
    exact QOp.isSupportedOn_gate _ r o

theorem mLocSet_upd {op : ℕ → QOp Q R} {F : Finset ℕ} {m : ℕ} {r r' : R}
    {Y : Matrix (Q → F2) (Q → F2) ℂ} (h : Y ∈ mLocSet op F m r r') :
    ∃ o, r' = (op m).upd r o := by
  unfold mLocSet at h
  split_ifs at h
  · exact h.2
  · obtain ⟨o, ho, -⟩ := h
    exact ⟨o, ho⟩

theorem mLocSet_good {op : ℕ → QOp Q R} {F : Finset ℕ} {m : ℕ} {r r' : R}
    {Y : Matrix (Q → F2) (Q → F2) ℂ} (h : Y ∈ mLocSet op F m r r') (hm : m ∉ F) :
    ∃ o, r' = (op m).upd r o ∧ Y = (op m).gate r o := by
  rw [mLocSet, ite_eq_right hm] at h
  exact h

theorem mLocSet_eq' {op : ℕ → QOp Q R} {F : Finset ℕ} {m : ℕ} {a : QOp Q R} (h : op m = a)
    (r r' : R) :
    mLocSet op F m r r' = if m ∈ F then {Y | ManyBody.IsSupportedOn Y a.supp ∧ ∃ o, r' = a.upd r o}
      else {Y | ∃ o, r' = a.upd r o ∧ Y = a.gate r o} := by
  unfold mLocSet
  rw [h]

/-- **A realization of the gadget `op` (locations `0 … N - 1`) with block-local faults confined to
`F`, in the model with a noiseless classical memory** (Definitions 10.1 item 5, 10.2, 10.3): the
location `l` is the memory-controlled instrument `f (a0 + l)` on the qubits and their environments
`Eb`, controlled by a realization memory `Mr` (any classical side information, read by the gadget
through `rd`). Every Kraus operator reports an outcome, from which the memory is updated
noiselessly (`rd_nxt`), acts on the qubits of its location and their environments only
(`loc_local`), and outside `F` the location is ideal for the memory read (`loc_ideal`). The faulty
locations are arbitrary, and may depend on the whole realization memory. -/
structure GadReal (op : ℕ → QOp Q R) (N : ℕ) (Mr Eb : Type) [Fintype Eb] [DecidableEq Eb]
    (F : Finset ℕ) where
  /-- The memory read by the gadget. -/
  rd : Mr → R
  /-- The locations. -/
  f : ℕ → CKFam ((Q → F2) × (Q → Eb)) Mr
  /-- The first location. -/
  a0 : ℕ
  /-- The outcome reported by each Kraus operator. -/
  outc : ∀ l mr, ((f (a0 + l)).fam mr).idx → (op l).O
  /-- The noiseless update of the memory. -/
  rd_nxt : ∀ l < N, ∀ mr k, rd ((f (a0 + l)).nxt mr k) = (op l).upd (rd mr) (outc l mr k)
  /-- Every location acts on its qubits and their environments. -/
  loc_local : ∀ l < N, ∀ mr k, IsBlockLocal (((f (a0 + l)).fam mr).op k) (op l).supp
  /-- Outside the fault path the locations are ideal. -/
  loc_ideal : ∀ l < N, l ∉ F → ∀ mr,
    IdealCM ((op l).gateK (rd mr)) ((f (a0 + l)).fam mr) (outc l mr)


/-- **A realization of a gadget with an arbitrary environment** `E` (for instance the rest of a
larger register with all its environments): as `GadReal`, every environment slice of every Kraus
operator acting on the qubits of its location only. -/
structure GadRealE (op : ℕ → QOp Q R) (N : ℕ) (Mr E : Type) [Fintype E] [DecidableEq E]
    (F : Finset ℕ) where
  /-- The memory read by the gadget. -/
  rd : Mr → R
  /-- The locations. -/
  f : ℕ → CKFam ((Q → F2) × E) Mr
  /-- The first location. -/
  a0 : ℕ
  /-- The outcome reported by each Kraus operator. -/
  outc : ∀ l mr, ((f (a0 + l)).fam mr).idx → (op l).O
  /-- The noiseless update of the memory. -/
  rd_nxt : ∀ l < N, ∀ mr k, rd ((f (a0 + l)).nxt mr k) = (op l).upd (rd mr) (outc l mr k)
  /-- Every environment slice of every location acts on its qubits. -/
  loc_local : ∀ l < N, ∀ mr k (e e' : E),
    ManyBody.IsSupportedOn (esl e e' (((f (a0 + l)).fam mr).op k)) (op l).supp
  /-- Outside the fault path the locations are ideal. -/
  loc_ideal : ∀ l < N, l ∉ F → ∀ mr,
    IdealCM ((op l).gateK (rd mr)) ((f (a0 + l)).fam mr) (outc l mr)

namespace GadRealE

variable {op : ℕ → QOp Q R} {N : ℕ} {Mr E : Type} [Fintype E] [DecidableEq E] {F : Finset ℕ}

/-- The gadget: the composition of its `N` locations. -/
def gad (G : GadRealE op N Mr E F) : CKFam ((Q → F2) × E) Mr :=
  CKFam.chain G.f G.a0 N

/-- **The environment slices of every Kraus operator of a realization of a gadget**, any
environment. -/
theorem esl_mem (G : GadRealE op N Mr E F) (mr : Mr) (p : (G.gad.fam mr).idx) (e e' : E) :
    esl e e' ((G.gad.fam mr).op p) ∈
      Submodule.span ℂ (pathSet (mLocSet op F) N (G.rd mr) (G.rd (G.gad.nxt mr p))) := by
  refine esl_cmChain_mem G.f G.rd G.a0 _ N (fun l hl mr k e e' => ?_) N le_rfl mr p e e'
  by_cases hF : l ∈ F
  · refine Submodule.subset_span ?_
    rw [mLocSet, ite_eq_left hF]
    exact ⟨G.loc_local l hl mr k e e', _, G.rd_nxt l hl mr k⟩
  · obtain ⟨A, hA, -⟩ := G.loc_ideal l hl hF mr
    rw [hA k, esl_kron]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [mLocSet, ite_eq_right hF]
    exact ⟨_, G.rd_nxt l hl mr k, rfl⟩

end GadRealE

/-- A realization with an environment per qubit is a realization with their product as
environment. -/
def GadReal.toE {op : ℕ → QOp Q R} {N : ℕ} {Mr Eb : Type} [Fintype Eb] [DecidableEq Eb]
    {F : Finset ℕ} (G : GadReal op N Mr Eb F) : GadRealE op N Mr (Q → Eb) F where
  rd := G.rd
  f := G.f
  a0 := G.a0
  outc := G.outc
  rd_nxt := G.rd_nxt
  loc_local l hl mr k e e' := DepthOne.isSupportedOn_esl (G.loc_local l hl mr k) e e'
  loc_ideal := G.loc_ideal

namespace GadReal

variable {op : ℕ → QOp Q R} {N : ℕ} {Mr Eb : Type} [Fintype Eb] [DecidableEq Eb]
  {F : Finset ℕ}

/-- **The gadget**: the composition of its `N` locations, a memory-controlled instrument. -/
def gad (G : GadReal op N Mr Eb F) : CKFam ((Q → F2) × (Q → Eb)) Mr :=
  G.toE.gad

/-- **The environment slices of every Kraus operator of a realization of a gadget** are
combinations of products of one operator per location along a path of the memory: ideal Kraus
operators outside the fault path, arbitrary operators on the qubits of the faulty locations. -/
theorem esl_mem (G : GadReal op N Mr Eb F) (mr : Mr) (p : (G.gad.fam mr).idx)
    (e e' : Q → Eb) :
    esl e e' ((G.gad.fam mr).op p) ∈
      Submodule.span ℂ (pathSet (mLocSet op F) N (G.rd mr) (G.rd (G.gad.nxt mr p))) :=
  G.toE.esl_mem mr p e e'

end GadReal

/-- **Fault-free realizations exist**: every location its ideal memory-controlled instrument, the
environments untouched, the memory being the gadget's own; it is a realization with faults
confined to any `F`. -/
noncomputable def GadReal.ideal (op : ℕ → QOp Q R) (N : ℕ) (Eb : Type) [Fintype Eb]
    [DecidableEq Eb] (F : Finset ℕ) : GadReal op N R Eb F where
  rd := id
  f n := ⟨fun r => KFam.extOne (R := Q → Eb) ((op n).gateK r), fun r o => (op n).upd r o⟩
  a0 := 0
  outc l _ o := cast (congrArg (fun n => (op n).O) (Nat.zero_add l)) o
  rd_nxt l _ r k := by
    change (op (0 + l)).upd r k = (op l).upd r (cast _ k)
    generalize_proofs h
    revert h k
    rw [Nat.zero_add]
    intro h k
    rfl
  loc_local l _ r k := by
    change IsBlockLocal ((op (0 + l)).gate r k ⊗ₖ (1 : Matrix (Q → Eb) (Q → Eb) ℂ)) (op l).supp
    revert k
    rw [Nat.zero_add]
    exact fun k => isBlockLocal_kronecker (QOp.isSupportedOn_gate _ r k)
      (ManyBody.isSupportedOn_one _)
  loc_ideal l _ _ r := by
    change IdealCM ((op l).gateK r) (KFam.extOne ((op (0 + l)).gateK r))
      (fun k => cast (congrArg (fun n => (op n).O) (Nat.zero_add l)) k)
    generalize_proofs h
    revert h
    rw [Nat.zero_add]
    intro h
    exact idealCM_extOne _

end Real

/-! ### Gadgets placed on part of the qubits and of the memory -/

section Place

variable {Q Q' R R' : Type} [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']

theorem mem_shift_iff (F : Finset ℕ) (off m : ℕ) :
    m ∈ (F.filter (off ≤ ·)).image (· - off) ↔ off + m ∈ F := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
    have := (Finset.mem_filter.1 hx).2
    rw [show off + (x - off) = x by omega]
    exact (Finset.mem_filter.1 hx).1
  · intro h
    exact Finset.mem_image.2 ⟨off + m, Finset.mem_filter.2 ⟨h, by omega⟩, by omega⟩

/-- **A path of a gadget placed on part of the qubits (along `j`) and of the memory (the lens
`get`, `set`) is the placement of a path of the gadget**, the rest of the memory untouched. -/
theorem convPath {opV : ℕ → QOp Q R} {opM : ℕ → QOp Q' R'} {j : Q → Q'}
    (hj : Function.Injective j) {get : R' → R} {set : R' → R → R'}
    (hs1 : ∀ r, set r (get r) = r) (hs2 : ∀ r s, get (set r s) = s) {off N : ℕ}
    (hop : ∀ m < N, opM (off + m) = ((opV m).map j).mapMem get set) {F : Finset ℕ}
    {rs : ℕ → R'} {Y : ℕ → Matrix (Q' → F2) (Q' → F2) ℂ}
    (hY : ∀ m < N, Y (off + m) ∈ mLocSet opM F (off + m) (rs (off + m)) (rs (off + m + 1))) :
    ∃ YV : ℕ → Matrix (Q → F2) (Q → F2) ℂ, (∀ m < N, Y (off + m) = liftI j (YV m)) ∧
      (∀ m < N, YV m ∈ mLocSet opV ((F.filter (off ≤ ·)).image (· - off)) m
        (get (rs (off + m))) (get (rs (off + m + 1)))) ∧
      (∀ m < N, rs (off + m + 1) = set (rs (off + m)) (get (rs (off + m + 1)))) := by
  have key : ∀ m < N, ∃ W, Y (off + m) = liftI j W ∧
      W ∈ mLocSet opV ((F.filter (off ≤ ·)).image (· - off)) m (get (rs (off + m)))
        (get (rs (off + m + 1))) ∧
      rs (off + m + 1) = set (rs (off + m)) (get (rs (off + m + 1))) := by
    intro m hm
    have h := hY m hm
    rw [mLocSet_eq' (hop m hm)] at h
    by_cases hF : off + m ∈ F
    · rw [ite_eq_left hF] at h
      obtain ⟨hs, o, ho⟩ := h
      rw [QOp.mapMem_supp, QOp.map_supp hj] at hs
      obtain ⟨W, hW, hWs⟩ := exists_liftI_of_isSupportedOn hj hs
      obtain ⟨o1, ho1⟩ := QOp.mapMem_upd hs1 _ (rs (off + m)) o
      obtain ⟨o2, -, ho2⟩ := QOp.exists_liftI_gate_upd hj (opV m) (get (rs (off + m))) o1
      rw [ho1, ho2] at ho
      refine ⟨W, hW, ?_, by rw [ho, hs2]⟩
      rw [mLocSet, ite_eq_left ((mem_shift_iff F off m).2 hF)]
      exact ⟨hWs, o2, by rw [ho, hs2]⟩
    · rw [ite_eq_right hF] at h
      obtain ⟨o, ho, hYo⟩ := h
      obtain ⟨o1, hu1, hg1⟩ := QOp.mapMem_gate hs1 _ (rs (off + m)) o
      obtain ⟨o2, hg2, hu2⟩ := QOp.exists_liftI_gate_upd hj (opV m) (get (rs (off + m))) o1
      rw [hu1, hu2] at ho
      refine ⟨(opV m).gate (get (rs (off + m))) o2, by rw [hYo, hg1, hg2], ?_,
        by rw [ho, hs2]⟩
      rw [mLocSet, ite_eq_right fun h' => hF ((mem_shift_iff F off m).1 h')]
      exact ⟨o2, by rw [ho, hs2], rfl⟩
  choose! YV h1 h2 h3 using key
  exact ⟨YV, h1, h2, h3⟩

/-- **The memory outside the lens is untouched along a stretch.** -/
theorem traj_set {get : R' → R} {set : R' → R → R'} (hs1 : ∀ r, set r (get r) = r)
    (hs3 : ∀ r s s', set (set r s) s' = set r s') (rs : ℕ → R') (a : ℕ) :
    ∀ n, (∀ m < n, rs (a + m + 1) = set (rs (a + m)) (get (rs (a + m + 1)))) →
      rs (a + n) = set (rs a) (get (rs (a + n)))
  | 0, _ => (hs1 _).symm
  | n + 1, h => (h n (by omega)).trans ((congrArg (fun x => set x (get (rs (a + n + 1))))
      (traj_set hs1 hs3 rs a n fun m hm => h m (by omega))).trans (hs3 _ _ _))

end Place

/-! ### A gadget inside a larger register -/

section Placed

/-- A memory-controlled instrument reindexed along an equivalence of the registers. -/
def _root_.HilbertStrip.CKFam.reindex {X Y M : Type} (e : X ≃ Y) (K : CKFam Y M) : CKFam X M where
  fam m := ⟨(K.fam m).idx, fun k => ((K.fam m).op k).submatrix e e⟩
  nxt := K.nxt

theorem _root_.HilbertStrip.CKFam.comp_reindex {X Y M : Type} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (G F : CKFam Y M) : (G.reindex e).comp (F.reindex e) = (G.comp F).reindex e := by
  simp only [CKFam.comp, CKFam.reindex]
  congr
  funext m
  congr
  funext p
  exact submatrix_mul_equiv _ _ _ _ _

theorem _root_.HilbertStrip.CKFam.chain_reindex {X Y M : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y) (f : ℕ → CKFam Y M) (a : ℕ) :
    ∀ m, CKFam.chain (fun l => (f l).reindex e) a m = (CKFam.chain f a m).reindex e := by
  intro m
  induction m with
  | zero =>
    change (CKFam.one : CKFam X M) = CKFam.one.reindex e
    simp only [CKFam.one, CKFam.reindex, KFam.one]
    congr
    funext m
    congr
    funext k
    exact (submatrix_one_equiv e).symm
  | succ m ih =>
    change ((f (a + m)).reindex e).comp (CKFam.chain (fun l => (f l).reindex e) a m) =
      ((f (a + m)).comp (CKFam.chain f a m)).reindex e
    rw [ih, CKFam.comp_reindex]

variable {Q R : Type} [Fintype Q] [DecidableEq Q] {Q' : Type} [Fintype Q'] [DecidableEq Q']

/-- The qubits of `Q'` outside the image of `ι`. -/
abbrev Compl (ι : Q → Q') : Type := {q' : Q' // ∀ a, ι a ≠ q'}

/-- **`Q'` as the image of `ι` and the rest.** -/
noncomputable def eSplit {ι : Q → Q'} (hι : Function.Injective ι) : Q ⊕ Compl ι ≃ Q' where
  toFun := Sum.elim ι Subtype.val
  invFun q' := if h : ∃ a, ι a = q' then Sum.inl h.choose else Sum.inr ⟨q', fun a ha => h ⟨a, ha⟩⟩
  left_inv x := by
    rcases x with a | ⟨q', hq'⟩
    · have h : ∃ a', ι a' = ι a := ⟨a, rfl⟩
      change (if h : ∃ a', ι a' = ι a then _ else _) = _
      rw [dite_eq_left h]
      exact congrArg Sum.inl (hι h.choose_spec)
    · have h : ¬∃ a, ι a = q' := fun ⟨a, ha⟩ => hq' a ha
      change (if h : ∃ a, ι a = q' then _ else _) = _
      rw [dite_eq_right h]
      rfl
  right_inv q' := by
    by_cases h : ∃ a, ι a = q'
    · change Sum.elim ι Subtype.val (if h : ∃ a, ι a = q' then _ else _) = _
      rw [dite_eq_left h]
      exact h.choose_spec
    · change Sum.elim ι Subtype.val (if h : ∃ a, ι a = q' then _ else _) = _
      rw [dite_eq_right h]
      rfl

/-- **The register of a larger circuit as that of the gadget times the rest**: the other qubits
and the environments of all the qubits. -/
noncomputable def regE {ι : Q → Q'} (hι : Function.Injective ι) (Eb : Type) :
    (Q → F2) × ((Compl ι → F2) × (Q' → Eb)) ≃ (Q' → F2) × (Q' → Eb) where
  toFun p := (glueE (eSplit hι) p.1 p.2.1, p.2.2)
  invFun q := ((splitE (eSplit hι) q.1).1, (splitE (eSplit hι) q.1).2, q.2)
  left_inv p := by
    obtain ⟨σ, c, e⟩ := p
    have h : splitE (eSplit hι) (glueE (eSplit hι) σ c) = (σ, c) :=
      (splitE (eSplit hι)).right_inv (σ, c)
    simp only [h]
  right_inv q := by
    obtain ⟨ρ, e⟩ := q
    have h : glueE (eSplit hι) (splitE (eSplit hι) ρ).1 (splitE (eSplit hι) ρ).2 = ρ :=
      (splitE (eSplit hι)).left_inv ρ
    simp only [h]

omit [DecidableEq Q] [Fintype Q'] in
theorem esl_regE {ι : Q → Q'} (hι : Function.Injective ι) {Eb : Type}
    (M : Matrix ((Q' → F2) × (Q' → Eb)) ((Q' → F2) × (Q' → Eb)) ℂ) (c c' : Compl ι → F2)
    (e e' : Q' → Eb) :
    esl (c, e) (c', e') (M.submatrix (regE hι Eb) (regE hι Eb)) =
      csl (eSplit hι) c c' (esl e e' M) :=
  rfl

/-- **A gadget placed on the qubits `ι Q` of a larger register**, in a realization of a larger
circuit with a noiseless classical memory (the memory read by the gadget through `rd`): every
location acts on its qubits and their environments only, and outside `F` is ideal, its Kraus
operators being those of the placed gadget times operators on the environments. -/
structure PlacedReal (op : ℕ → QOp Q R) (N : ℕ) {ι : Q → Q'} (hι : Function.Injective ι)
    (Mr Eb : Type) [Fintype Eb] [DecidableEq Eb] (F : Finset ℕ) where
  /-- The memory read by the gadget. -/
  rd : Mr → R
  /-- The locations of the larger circuit. -/
  f : ℕ → CKFam ((Q' → F2) × (Q' → Eb)) Mr
  /-- The first location of the gadget. -/
  a0 : ℕ
  /-- The outcome reported by each Kraus operator. -/
  outc : ∀ l mr, ((f (a0 + l)).fam mr).idx → (op l).O
  /-- The noiseless update of the memory. -/
  rd_nxt : ∀ l < N, ∀ mr k, rd ((f (a0 + l)).nxt mr k) = (op l).upd (rd mr) (outc l mr k)
  /-- Every location acts on its qubits and their environments. -/
  loc_local : ∀ l < N, ∀ mr k,
    IsBlockLocal (((f (a0 + l)).fam mr).op k) ((op l).supp.map ⟨ι, hι⟩)
  /-- Outside the fault path the locations are ideal (placed). -/
  loc_ideal : ∀ l < N, l ∉ F → ∀ mr,
    IdealCM (liftK ι ((op l).gateK (rd mr))) ((f (a0 + l)).fam mr) (outc l mr)

namespace PlacedReal

variable {op : ℕ → QOp Q R} {N : ℕ} {ι : Q → Q'} {hι : Function.Injective ι} {Mr Eb : Type}
  [Fintype Eb] [DecidableEq Eb] {F : Finset ℕ}

/-- The stretch of the larger circuit making the gadget. -/
def gad (P : PlacedReal op N hι Mr Eb F) : CKFam ((Q' → F2) × (Q' → Eb)) Mr :=
  CKFam.chain P.f P.a0 N

/-- **A placed gadget is a gadget with the rest of the register in the environment.** -/
noncomputable def toE (P : PlacedReal op N hι Mr Eb F) :
    GadRealE op N Mr ((Compl ι → F2) × (Q' → Eb)) F where
  rd := P.rd
  f l := (P.f l).reindex (regE hι Eb)
  a0 := P.a0
  outc := P.outc
  rd_nxt := P.rd_nxt
  loc_local l hl mr k := by
    rintro ⟨c, e⟩ ⟨c', e'⟩
    change ManyBody.IsSupportedOn (esl (c, e) (c', e') ((((P.f (P.a0 + l)).fam mr).op k).submatrix
        (regE hι Eb)
      (regE hι Eb))) (op l).supp
    rw [esl_regE]
    exact csl_isSupportedOn (eSplit hι)
      (DepthOne.isSupportedOn_esl (P.loc_local l hl mr k) e e') c c'
  loc_ideal l hl hF mr := by
    obtain ⟨A, hA, hs⟩ := P.loc_ideal l hl hF mr
    refine ⟨fun k => (1 : Matrix (Compl ι → F2) (Compl ι → F2) ℂ) ⊗ₖ A k, fun k => ?_,
      fun a => ?_⟩
    · change (((P.f (P.a0 + l)).fam mr).op k).submatrix (regE hι Eb) (regE hι Eb) = _
      rw [hA k]
      ext ⟨σ, c, e⟩ ⟨τ, c', e'⟩
      have h : liftI ι (((op l).gateK (P.rd mr)).op (P.outc l mr k)) (glueE (eSplit hι) σ c)
          (glueE (eSplit hι) τ c') =
          (if c = c' then ((op l).gateK (P.rd mr)).op (P.outc l mr k) else 0) σ τ :=
        congrFun (congrFun (csl_liftI_inl (eSplit hι) c c'
          (((op l).gateK (P.rd mr)).op (P.outc l mr k))) σ) τ
      simp only [submatrix_apply, kroneckerMap_apply]
      change liftI ι _ (glueE (eSplit hι) σ c) (glueE (eSplit hι) τ c') * A k e e' = _
      rw [h, Matrix.one_apply]
      split_ifs <;> simp
    · simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
        Matrix.one_mul]
      rw [← HilbertExRec.kronecker_sum]
      convert one_kronecker_one using 2
      refine Eq.trans ?_ (hs a)
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      classical
      exact ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩,
        fun h => (Finset.mem_filter.1 h).2⟩

theorem toE_gad (P : PlacedReal op N hι Mr Eb F) : P.toE.gad = P.gad.reindex (regE hι Eb) :=
  CKFam.chain_reindex (regE hι Eb) P.f P.a0 N

/-- **Fault-free placed realizations exist**: the gadget placed on the qubits `ι Q` of a larger
register, every location its ideal placed instrument, the environments untouched. -/
noncomputable def ideal (op : ℕ → QOp Q R) (N : ℕ) (hι : Function.Injective ι) (Eb : Type)
    [Fintype Eb] [DecidableEq Eb] (F : Finset ℕ) : PlacedReal op N hι R Eb F where
  rd := id
  f n := ⟨fun r => KFam.extOne (R := Q' → Eb) (liftK ι ((op n).gateK r)),
    fun r o => (op n).upd r o⟩
  a0 := 0
  outc l _ o := cast (congrArg (fun n => (op n).O) (Nat.zero_add l)) o
  rd_nxt l _ r k := by
    change (op (0 + l)).upd r k = (op l).upd r (cast _ k)
    generalize_proofs h
    revert h k
    rw [Nat.zero_add]
    intro h k
    rfl
  loc_local l _ r k := by
    change IsBlockLocal (liftI ι ((op (0 + l)).gate r k) ⊗ₖ (1 : Matrix (Q' → Eb) (Q' → Eb) ℂ))
      ((op l).supp.map ⟨ι, hι⟩)
    revert k
    rw [Nat.zero_add]
    exact fun k => isBlockLocal_kronecker (isSupportedOn_liftI hι (QOp.isSupportedOn_gate _ r k))
      (ManyBody.isSupportedOn_one _)
  loc_ideal l _ _ r := by
    change IdealCM (liftK ι ((op l).gateK r)) (KFam.extOne (liftK ι ((op (0 + l)).gateK r)))
      (fun k => cast (congrArg (fun n => (op n).O) (Nat.zero_add l)) k)
    generalize_proofs h
    revert h
    rw [Nat.zero_add]
    intro h
    exact idealCM_extOne _

end PlacedReal

end Placed

/-! ### The Steane encoder of `|0̄⟩` -/

section Encoder

/-- The rank-one operator `|ζ⟩⟨x|` on a block. -/
def ketBra (ζ : (Fin 7 → F2) → ℂ) (x : Fin 7 → F2) : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  Matrix.of fun w v => if v = x then ζ w else 0

/-- **The `19` locations of the Steane encoder of `|0̄⟩`** on the qubits of a block: the
preparations of the seven qubits in `|0⟩` (`0 … 6`), the Hadamards on the qubits `3, 5, 6`
(`7, 8, 9`), whose columns of the parity-check matrix are unit vectors, and the nine `CNOT`s from
them to the other qubits of the rows (`10 … 18`). -/
def encOp {R : Type} : ℕ → QOp (Fin 7) R
  | 0 => .prep 0
  | 1 => .prep 1
  | 2 => .prep 2
  | 3 => .prep 3
  | 4 => .prep 4
  | 5 => .prep 5
  | 6 => .prep 6
  | 7 => .had 3
  | 8 => .had 5
  | 9 => .had 6
  | 10 => .cx 3 0
  | 11 => .cx 3 1
  | 12 => .cx 3 2
  | 13 => .cx 5 0
  | 14 => .cx 5 1
  | 15 => .cx 5 4
  | 16 => .cx 6 0
  | 17 => .cx 6 2
  | 18 => .cx 6 4
  | _ => .had 0

/-- **The `21` locations of the injection of the one-qubit state `ψ` into the Steane code**: the
encoder of `|0̄⟩` (`encOp`) with the qubit `1` prepared in `ψ` instead of `|0⟩` (location `1`),
followed by the `CNOT`s from the qubit `1` to the qubits `2` and `4` (locations `7`, `8`), before
the Hadamards and the nine `CNOT`s of the encoder (locations `9 … 20`). The qubits `1, 2, 4`
support a logical `X̄` avoiding the controls `3, 5, 6` of the encoder, so the circuit maps `ψ` to
its encoding `ψ 0 |0̄⟩ + ψ 1 |1̄⟩`. A single fault in it can cause a logical error: this is the
non-fault-tolerant encoding of a magic state of Gottesman, Section 13.5.1, Protocol 13.4,
step 1 (lines 11952–11954 of `pdftotext -layout References/Gottesman/QECCbook-2026.pdf`:
"Create 15 `R_{π/8} |+⟩` encoded magic states using non-fault-tolerant circuits"). -/
def injOp {R : Type} (ψ : F2 → ℂ) (t : ℕ) : QOp (Fin 7) R :=
  if t = 1 then .prepS 1 ψ else if t < 7 then encOp t else if t = 7 then .cx 1 2
  else if t = 8 then .cx 1 4 else encOp (t - 2)

theorem cxMap_cxMap {Q : Type} [DecidableEq Q] {q q' : Q} (h : q ≠ q') (σ : Q → F2) :
    cxMap q q' (cxMap q q' σ) = σ := by
  funext v
  by_cases h1 : v = q'
  · subst h1
    simp only [cxMap, Function.update_self, Function.update_of_ne h]
    rw [add_assoc, f2_add_self', add_zero]
  · simp only [cxMap, Function.update_of_ne h1]

/-- The basis map of the nine `CNOT`s of the encoder. -/
def encMap (σ : Fin 7 → F2) : Fin 7 → F2 :=
  cxMap 6 4 (cxMap 6 2 (cxMap 6 0 (cxMap 5 4 (cxMap 5 1 (cxMap 5 0 (cxMap 3 2 (cxMap 3 1
    (cxMap 3 0 σ))))))))

/-- Its inverse. -/
def encInv (σ : Fin 7 → F2) : Fin 7 → F2 :=
  cxMap 3 0 (cxMap 3 1 (cxMap 3 2 (cxMap 5 0 (cxMap 5 1 (cxMap 5 4 (cxMap 6 0 (cxMap 6 2
    (cxMap 6 4 σ))))))))

theorem encMap_encInv (σ : Fin 7 → F2) : encMap (encInv σ) = σ := by
  simp (disch := decide) only [encMap, encInv, cxMap_cxMap]

theorem encInv_encMap (σ : Fin 7 → F2) : encInv (encMap σ) = σ := by
  simp (disch := decide) only [encMap, encInv, cxMap_cxMap]

/-- **The words of the simplex code are the images of the words supported on the qubits
`3, 5, 6`.** -/
theorem isSx_iff_encInv : ∀ w : Fin 7 → F2,
    IsSx w ↔ (encInv w 0 = 0 ∧ encInv w 1 = 0 ∧ encInv w 2 = 0 ∧ encInv w 4 = 0) := by
  decide +kernel

theorem hadM_mul_ket0bra_apply (b a c : F2) :
    (hadM * ket0bra b) a c = if c = b then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 0 (fun d _ hd => by
    simp [ket0bra, hd]) (fun h => absurd (mem_univ _) h)]
  simp only [hadM, ket0bra, Matrix.of_apply, true_and, hb, mul_zero, sgn_zero, mul_one]
  split_ifs <;> simp

/-- The normalization of the encoder. -/
noncomputable def encK : ℂ := (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 3

theorem encK_ne_zero : encK ≠ 0 :=
  pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by norm_num))))

/-- The preparations and Hadamards of the encoder, factor by factor. -/
noncomputable def encFac (x : Fin 7 → F2) (i : Fin 7) : Matrix F2 F2 ℂ :=
  if i = 3 ∨ i = 5 ∨ i = 6 then hadM * ket0bra (x i) else ket0bra (x i)

theorem encFac_apply (x : Fin 7 → F2) (i : Fin 7) (a b : F2) :
    encFac x i a b = if b = x i ∧ (¬(i = 3 ∨ i = 5 ∨ i = 6) → a = 0) then
      (if i = 3 ∨ i = 5 ∨ i = 6 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) else 0 := by
  unfold encFac
  by_cases hi : i = 3 ∨ i = 5 ∨ i = 6
  · rw [ite_eq_left hi, ite_eq_left hi, hadM_mul_ket0bra_apply]
    simp [hi]
  · rw [ite_eq_right hi, ite_eq_right hi]
    simp only [ket0bra, Matrix.of_apply, hi, not_false_eq_true, forall_const]
    by_cases h1 : a = 0 <;> by_cases h2 : b = x i <;> simp [h1, h2]

theorem prod_encFac_apply (x u v : Fin 7 → F2) :
    piKronecker (encFac x) u v = if v = x ∧ (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 4 = 0) then encK
      else 0 := by
  rw [piKronecker_apply, Finset.prod_congr rfl fun i _ => encFac_apply x i (u i) (v i),
    Finset.prod_ite_zero]
  have hc : ∏ i : Fin 7, (if i = 3 ∨ i = 5 ∨ i = 6 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) =
      encK := by
    rw [Fin.prod_univ_seven]
    simp [encK]
    ring
  have hiff : (∀ i ∈ (univ : Finset (Fin 7)), v i = x i ∧ (¬(i = 3 ∨ i = 5 ∨ i = 6) → u i = 0)) ↔
      v = x ∧ (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 4 = 0) := by
    constructor
    · intro h
      refine ⟨funext fun i => (h i (mem_univ i)).1, (h 0 (mem_univ _)).2 (by decide),
        (h 1 (mem_univ _)).2 (by decide), (h 2 (mem_univ _)).2 (by decide),
        (h 4 (mem_univ _)).2 (by decide)⟩
    · rintro ⟨rfl, h0, h1, h2, h4⟩ i _
      refine ⟨rfl, fun hi => ?_⟩
      fin_cases i <;> simp_all
  by_cases h : v = x ∧ (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 4 = 0)
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h, hc]
  · rw [ite_eq_right fun h' => h (hiff.1 h'), ite_eq_right h]

/-- **The Steane encoder**: for any outcomes of its preparations (the configuration `x` found on
the block), the product of the ideal Kraus operators of its `19` locations is `|0̄⟩⟨x|` up to the
nonzero factor `encK`. -/
theorem encGad_eq {R : Type} (rs : ℕ → R) (Y : ℕ → Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ)
    (hY : ∀ t < 19, ∃ o, Y t = ((encOp t : QOp (Fin 7) R)).gate (rs t) o) :
    ∃ x : Fin 7 → F2, prodUpTo Y 19 = encK • ketBra sxInd x := by
  obtain ⟨o0, h0⟩ := hY 0 (by norm_num)
  obtain ⟨o1, h1⟩ := hY 1 (by norm_num)
  obtain ⟨o2, h2⟩ := hY 2 (by norm_num)
  obtain ⟨o3, h3⟩ := hY 3 (by norm_num)
  obtain ⟨o4, h4⟩ := hY 4 (by norm_num)
  obtain ⟨o5, h5⟩ := hY 5 (by norm_num)
  obtain ⟨o6, h6⟩ := hY 6 (by norm_num)
  obtain ⟨_, h7⟩ := hY 7 (by norm_num)
  obtain ⟨_, h8⟩ := hY 8 (by norm_num)
  obtain ⟨_, h9⟩ := hY 9 (by norm_num)
  obtain ⟨_, h10⟩ := hY 10 (by norm_num)
  obtain ⟨_, h11⟩ := hY 11 (by norm_num)
  obtain ⟨_, h12⟩ := hY 12 (by norm_num)
  obtain ⟨_, h13⟩ := hY 13 (by norm_num)
  obtain ⟨_, h14⟩ := hY 14 (by norm_num)
  obtain ⟨_, h15⟩ := hY 15 (by norm_num)
  obtain ⟨_, h16⟩ := hY 16 (by norm_num)
  obtain ⟨_, h17⟩ := hY 17 (by norm_num)
  obtain ⟨_, h18⟩ := hY 18 (by norm_num)
  change Y 0 = place1 0 (ket0bra o0) at h0
  change Y 1 = place1 1 (ket0bra o1) at h1
  change Y 2 = place1 2 (ket0bra o2) at h2
  change Y 3 = place1 3 (ket0bra o3) at h3
  change Y 4 = place1 4 (ket0bra o4) at h4
  change Y 5 = place1 5 (ket0bra o5) at h5
  change Y 6 = place1 6 (ket0bra o6) at h6
  change Y 7 = place1 3 hadM at h7
  change Y 8 = place1 5 hadM at h8
  change Y 9 = place1 6 hadM at h9
  change Y 10 = cxQ 3 0 at h10
  change Y 11 = cxQ 3 1 at h11
  change Y 12 = cxQ 3 2 at h12
  change Y 13 = cxQ 5 0 at h13
  change Y 14 = cxQ 5 1 at h14
  change Y 15 = cxQ 5 4 at h15
  change Y 16 = cxQ 6 0 at h16
  change Y 17 = cxQ 6 2 at h17
  change Y 18 = cxQ 6 4 at h18
  let x : Fin 7 → F2 := ![o0, o1, o2, o3, o4, o5, o6]
  refine ⟨x, ?_⟩
  have hP1 : prodUpTo Y 10 = piKronecker (encFac x) := by
    simp only [prodUpTo_succ, prodUpTo_zero, Matrix.mul_one]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rw [show place1 (0 : Fin 7) (ket0bra o0) = piKronecker (Function.update (fun _ => 1) 0
      (ket0bra o0)) from rfl]
    simp only [place1_mul_piKron]
    congr 1
    funext i
    fin_cases i <;> simp [encFac, x]
  have hP2 : prodUpTo (fun t => Y (10 + t)) 9 = DepthOne.permM encMap := by
    simp only [prodUpTo_succ, prodUpTo_zero, Matrix.mul_one]
    rw [h10, h11, h12, h13, h14, h15, h16, h17, h18]
    simp only [cxQ, permM_mul]
    rfl
  rw [show (19 : ℕ) = 10 + 9 from rfl, prodUpTo_add, hP1, hP2]
  ext w v
  rw [Matrix.mul_apply, Finset.sum_eq_single (encInv w) (fun u _ hu => by
    rw [DepthOne.permM_apply, ite_eq_right fun h => hu (by rw [h, encInv_encMap]), zero_mul])
    (fun h => absurd (mem_univ _) h), DepthOne.permM_apply, ite_eq_left (encMap_encInv w).symm,
    one_mul, prod_encFac_apply, Matrix.smul_apply, ketBra, Matrix.of_apply, smul_eq_mul]
  by_cases hv : v = x
  · rw [ite_eq_left hv, sxInd]
    by_cases hs : IsSx w
    · rw [ite_eq_left hs, ite_eq_left ⟨hv, (isSx_iff_encInv w).1 hs⟩, mul_one]
    · rw [ite_eq_right hs, ite_eq_right fun h => hs ((isSx_iff_encInv w).2 h.2), mul_zero]
  · rw [ite_eq_right hv, ite_eq_right fun h => hv h.1, mul_zero]

end Encoder

end MemEC

end HilbertMB
