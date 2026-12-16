/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryFTEC
import FTQCLean.FT.ExRec.HilbertMemoryViewNoise
import FTQCLean.FT.ExRec.HilbertPerBlock

/-!
# Compiling circuits with a noiseless classical memory into the Steane code, with EC

This file builds `FT(C)` (Definition 10.6) for a family of circuits with a noiseless classical
memory that is **closed under compilation**, with the verified preparation of `|0̄⟩` and the
Steane EC gadget of `FTQCLean.FT.ExRec.HilbertMemoryVerifiedPrep` and
`FTQCLean.FT.ExRec.HilbertMemoryFTEC`, both made of one- and two-qubit locations with their
records in the memory, and places every EC stretch and every verified preparation of a compiled
circuit as a `MemEC.PlacedReal`, so that Theorem 12.5 (`cmFtGad_isECb_placed`) and the verified
preparation (`cmVer_mem_placed`) hold **inside every realization of the compiled circuit**.

## The family (`QSpec`)

`QK Q`: the locations on the qubits `Q` with the memory `Q → F2` (one classical slot per qubit,
holding the last outcome measured on it): preparation of `|0⟩`, Hadamard, `CNOT` (distinct
qubits), `Z` and `X` measurements (the qubit left in `|o⟩`, the outcome written into its slot),
the Pauli `X^a Z^b` with `(a, b)` an arbitrary function of the memory, the one-qubit gate `u m`
chosen by the memory `m` among the gates with a transversal implementation (`ColGate`: the
transversal `ū^⊗7` of the entrywise conjugate implements the logical `u`, Gottesman,
Section 11.3), the `CNOT` applied or not according to a function of the memory
(Definition 10.1, item 5), and the raw preparation `raw q ψ` of an arbitrary normalised one-qubit
state `ψ` (for instance a magic state). `QK.Valid` collects the conditions. `QSpec Q n Out`: `n + 2`
such locations, any input state, any readout map of the final memory and readout;
`QSpec.circuit` is the `CMCircuit` (every ideal location is a projective instrument,
`QK.isProj_gateK`).

## The compiler (`QSpec.compile`)

The qubit `q` becomes the block of qubits `(q, x)`, `x : MemEC.MQ`: its seven data qubits
`(q, dq i)` and the workspace of its EC gadgets and verified preparations (two ancilla blocks and
four verification copies). The memory becomes the raw records, decoded by `memDecQ` (the Hamming
decoding of the seven data slots of every block). Every location becomes a **segment**
(`segOp`):

* `prep q`: the verified preparation `vOp` on the data block (copies: the two ancilla blocks),
  then the EC gadget `ecOp` on the block (`318` locations);
* `had q`, `pauli q f`, `u1 q u`: the seven column gates (the Pauli chosen by `f ∘ memDecQ`, the
  gate `ū` for `u ∘ memDecQ`), then `ecOp` (`233`);
* `cx q q'`, `ccx q q' c`: the seven column `CNOT`s (applied if `c ∘ memDecQ`), then `ecOp` on
  `q` and on `q'` (`459`);
* `raw q ψ`: the **non-fault-tolerant** injection `injOp ψ` on the data block (the encoder of
  `|0̄⟩` with one data qubit prepared raw in `ψ`, `21` locations, one of them `raw`), then `ecOp`
  (`247`). A single fault in it can cause a logical error, so its exRec tolerates no fault
  (`QK.Shape.tol`);
* `measZ q`, `measX q`: the seven column measurements, then the re-preparation of the data block
  in `|0̄⟩` (`vOp`), the transversal `X̄^o` with `o` the Hamming decoding of the seven raw outcomes,
  then `ecOp` (`332`): the block leaves the gadget in the code state `|ō⟩`, as the ideal
  location leaves `|o⟩`. So **every block leaving a gadget is a code state, and every location of
  the compiled circuit receives its blocks from an EC gadget or from the encoded input**; no
  restriction on the use of measured qubits is needed.

The compiled circuit is again a `QSpec` (`QSpec.compile`): EC and preparation locations are
placed `QOp`s converted by `conv`, their measurements writing the slots of the measured qubits.
`towerSpec` iterates the compilation.

## Main results

* `QK.isProj_gateK`: the ideal locations are projective instruments (for `raw q ψ`, the Kraus
  operators `|ψ⟩⟨x|`, `isProj_rawBra`).
* `ColGate`, `ColGate.map_star`: the one-qubit gates of the family, closed under the compilation
  step `u ↦ ū` (instances: `FTQCLean.FT.ExRec.HilbertMemoryColGates`).
* `QSpec.compile`, `towerSpec`: **the family is closed under compilation**; `QSpec.NoRaw`,
  `towerSpec_noRaw`: the circuits without raw preparations, closed under compilation as well.
* `QK.shape` (**the shape of a segment**: the length `gLen` of its gadget, the blocks of its one
  or two trailing EC gadgets, its gadget, and the number `tol` of faults its exRec tolerates)
  with `QK.len_eq`, `segOp_eq`, `ecPos_eq`, `ecPos_eq_some_iff`, `ecPos_eq_none_iff`,
  `ecStarts_eq`: the positions of the EC gadgets in a segment, proved from these for every kind
  of location at once.
* `QSpec.layout` (`Layout.ofUses`: a link from each location to the next one on each of its
  qubits), `QSpec.siteE` (the locations of the compiled circuit as sites of `FT(C)`: the EC
  gadget of a link, or the gadget of a location), `QSpec.siteOf_injective`, and
  `QSpec.card_exRec_le` (every exRec has at most `1363` locations).
* `ecOp_meas`, `vOp_meas`, `ecK_lens`, `vK_lens`: every measurement of the EC gadget and of the
  verified preparation writes the memory slot of the measured qubit, which is the slot its
  record is read from (the gadget memories `R2`, `R1` are lenses `ecRd`, `vRd` on the memory of
  the compiled circuit); no measurement of these gadgets touches a data qubit (`ecSlot_ne_dq`,
  `sV_fst_ne_zero`).
* `QSpec.placedOf`, `QSpec.placedOf_gad`: a stretch of any realization of the compiled circuit
  whose locations are converted gadget locations is a `MemEC.PlacedReal` of the gadget, with the
  faults of the stretch.
* `QSpec.ec_isECb` (**Theorem 12.5 in situ**): in every realization of the compiled circuit with
  block-local faults (faults may depend on the whole memory), every Kraus operator of every EC
  stretch (`ecStarts`, `ecStarts_spec`) satisfies the ECRP and ECCP of the Steane code with as
  many faults as faulty locations in the stretch (`cmFtGad_isECb_placed`).
* `QSpec.v_mem` (**the verified preparation in situ**): the same for the verified preparations of
  the preparation and measurement segments (`vStarts`, `vStarts_spec`, `cmVer_mem_placed`).
* `QSpec.ec_isECb_trivial`, `feedQ`, `feedTower`: non-vacuity (fault-free realizations of every
  compiled circuit; a measurement controlling a Pauli, compiled at every level).

These hold in particular for the realizations of
`FTQCLean.FT.ExRec.HilbertMemoryViewNoise` (`ViewLocalRealization.toLocal`).

## What remains for the multi-level threshold with EC

The level reduction `HilbertMB.CMLevelV.sim` for this compiler (Lemma 14.5 in the memory model,
in the class of `FTQCLean.FT.ExRec.HilbertMemoryViewNoise`, where `CMLevel` cannot hold): the
decoded rectangles (transversal gadgets with one faulty column, the ECCP of the trailing EC
gadgets, the verified preparation), the reordering of the EC gadgets cut by Procedure 14.1 past
the locations on other blocks (their records are read only inside their own gadget, so they
commute once the records are summed out), and the readout. With it,
`HilbertMB.toleratesRate_cmTowerV` and `QSpec.card_exRec_le` give the multi-level threshold.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1 (item 5), Definitions 10.2, 10.3, 10.5, 10.6, Section 12.3
(Steane EC, transversal gates and measurements), Theorem 12.5, Section 13.1, Definitions
14.2–14.4, Procedure 14.1.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode SteaneCh PauliFrame.TInjection PauliFrame.ECCircuit EnvSlice

theorem sum_f2 {α : Type*} [AddCommMonoid α] (f : F2 → α) : ∑ x : F2, f x = f 0 + f 1 :=
  Fin.sum_univ_two f

/-! ### Single-qubit instruments -/

section OneQubit

theorem f2_one_add_one : (1 : F2) + 1 = 0 := by decide

theorem f2_val_one : ZMod.val (1 : F2) = 1 := rfl

theorem ket0bra_conj_mul (x : F2) :
    (ket0bra x)ᴴ * ket0bra x = Matrix.diagonal fun a => if a = x then 1 else 0 := by
  ext a b
  rcases f2_cases a with rfl | rfl <;> rcases f2_cases b with rfl | rfl <;>
    rcases f2_cases x with rfl | rfl <;>
    simp [Matrix.mul_apply, conjTranspose_apply, ket0bra]

theorem hZ_conj_mul (o : F2) :
    (hZ o)ᴴ * hZ o = Matrix.diagonal fun a => if a = o then 1 else 0 := by
  ext a b
  rcases f2_cases a with rfl | rfl <;> rcases f2_cases b with rfl | rfl <;>
    rcases f2_cases o with rfl | rfl <;>
    simp [Matrix.mul_apply, conjTranspose_apply, hZ]

theorem hX_eq (o : F2) : hX o = hZ o * hadM := by
  ext a b
  rcases f2_cases a with rfl | rfl <;> rcases f2_cases o with rfl | rfl <;>
    simp [hX, hZ, hadM, Matrix.mul_apply, sum_f2]

theorem hadM_unitary : hadMᴴ * hadM = 1 := by
  rw [hadM_conjTranspose, hadM_mul_self]

theorem pauliM_unitary (x z : F2) : (pauliM x z)ᴴ * pauliM x z = 1 := by
  ext s s'
  rcases f2_cases s with rfl | rfl <;> rcases f2_cases s' with rfl | rfl <;>
    rcases f2_cases x with rfl | rfl <;> rcases f2_cases z with rfl | rfl <;>
    simp [Matrix.mul_apply, conjTranspose_apply, pauliM, f2_one_add_one, f2_val_one]

theorem isProj_ket0bra : (KFam.mk F2 ket0bra).IsProj :=
  isProj_of_diag _ (fun x a => a = x) (fun x => ket0bra_conj_mul x)
    (fun a => ⟨a, rfl, fun _ h => h.symm⟩) (fun x => ⟨x, rfl⟩)

theorem isProj_hZ : (KFam.mk F2 hZ).IsProj :=
  isProj_of_diag _ (fun o a => a = o) (fun o => hZ_conj_mul o)
    (fun a => ⟨a, rfl, fun _ h => h.symm⟩) (fun o => ⟨o, rfl⟩)

theorem isProj_hX : (KFam.mk F2 hX).IsProj := by
  have h := isProj_mul_unitary isProj_hZ hadM_unitary
    (by rw [hadM_conjTranspose, hadM_mul_self])
  have he : (KFam.mk F2 hX) = ⟨(KFam.mk F2 hZ).idx, fun k => (KFam.mk F2 hZ).op k * hadM⟩ := by
    congr 1
    funext o
    exact hX_eq o
  rw [he]
  exact h

theorem rawBra_conj_mul {ψ : F2 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (x : F2) :
    (rawBra ψ x)ᴴ * rawBra ψ x = Matrix.diagonal fun a => if a = x then 1 else 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [conjTranspose_apply, rawBra, Matrix.of_apply]
  by_cases ha : a = x <;> by_cases hb : b = x
  · subst ha hb
    simp only [ite_true]
    rw [← hψ]
    simp [dotProduct]
  · subst ha
    simp [hb, Ne.symm hb]
  · simp [ha]
  · simp [ha]

/-- **The preparation of a normalised state `ψ` is a projective instrument**: its Kraus
operators `|ψ⟩⟨x|` satisfy `(|ψ⟩⟨x|)† |ψ⟩⟨x| = |x⟩⟨x|`. -/
theorem isProj_rawBra {ψ : F2 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) : (KFam.mk F2 (rawBra ψ)).IsProj :=
  isProj_of_diag _ (fun x a => a = x) (fun x => rawBra_conj_mul hψ x)
    (fun a => ⟨a, rfl, fun _ h => h.symm⟩) (fun x => ⟨x, rfl⟩)

theorem place1_ne_zero' {Q Y : Type} [Fintype Q] [DecidableEq Q] [DecidableEq Y] (b : Q)
    {N : Matrix Y Y ℂ} (hN : N ≠ 0) : place1 b N ≠ 0 := fun h => hN (by
  ext z z'
  have h1 : place1 b N (Function.update (fun _ => z) b z) (Function.update (fun _ => z) b z') =
      N z z' := by
    rw [place1, piKronecker_apply, Finset.prod_eq_single b (fun c _ hc => by
      rw [Function.update_of_ne hc, Function.update_of_ne hc, Function.update_of_ne hc,
        one_apply_eq]) (fun h => absurd (mem_univ b) h)]
    simp
  rw [← h1, h, Matrix.zero_apply, Matrix.zero_apply])

/-- **A single-qubit projective instrument placed on the qubit `q`** is a projective instrument. -/
theorem isProj_placeFam1 {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q) {G : KFam F2}
    (hG : G.IsProj) : (placeFam1 q G).IsProj where
  tp := placeFam1_isTP q hG.tp
  ne k := place1_ne_zero' q (hG.ne k)
  orth a b hab := by
    change (place1 q (G.op a))ᴴ * place1 q (G.op a) * ((place1 q (G.op b))ᴴ * place1 q (G.op b))
      = 0
    rw [place1_conjTranspose, place1_conjTranspose, place1_mul, place1_mul, place1_mul,
      hG.orth a b hab]
    exact map_zero (place1Hom (B := Q) (Y := F2) q)

theorem cxQ_unitary {Q : Type} [Fintype Q] [DecidableEq Q] {q q' : Q} (h : q ≠ q') :
    (cxQ q q')ᴴ * cxQ q q' = 1 := by
  ext σ τ
  simp only [Matrix.mul_apply, conjTranspose_apply, cxQ, DepthOne.permM_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (cxMap q q' σ) (fun ρ _ hρ => by
      rw [ite_eq_right (fun h' => hρ h')]; simp)
    (fun hm => absurd (mem_univ _) hm)]
  simp only [ite_true, star_one, one_mul]
  by_cases hστ : σ = τ
  · subst hστ
    simp
  · rw [ite_eq_right, ite_eq_right hστ]
    intro h'
    apply hστ
    have := congrArg (cxMap q q') h'
    rwa [cxMap_cxMap h, cxMap_cxMap h] at this

theorem ite_cxQ_unitary {Q : Type} [Fintype Q] [DecidableEq Q] {q q' : Q} (h : q ≠ q') (b : Bool) :
    (if b then cxQ q q' else 1)ᴴ * (if b then cxQ q q' else 1) = 1 := by
  cases b
  · simp
  · exact cxQ_unitary h

end OneQubit

/-! ### One-qubit gates with a transversal implementation -/

section ColGate

/-- **`w^⊗7` acts on the Steane encoder as the logical `v`**, the logical qubit `Fin 1 → F2` read
as `F2`. -/
def EncInt (w v : Matrix F2 F2 ℂ) : Prop :=
  piKronecker (fun _ : Fin 7 => w) * DepthOne.sFrame.encoderMatrix DepthOne.sZero =
    DepthOne.sFrame.encoderMatrix DepthOne.sZero *
      v.submatrix (Equiv.funUnique (Fin 1) F2) (Equiv.funUnique (Fin 1) F2)

/-- **A one-qubit gate of the family**: a unitary `v` whose logical version on the Steane code is
implemented by the transversal gate of its entrywise conjugate `v̄`, and `v̄` by the transversal
`v`. The transversal `U^⊗7` of a one-qubit Clifford `U` implements the logical `U*` (Gottesman,
Section 11.3, lines 9300–9307 of `pdftotext -layout References/Gottesman/QECCbook-2026.pdf`:
"The transversal `U` does not always give us the logical `U` — instead it gives us the complex
conjugate `U*`"); the second condition makes the class closed under compilation
(`ColGate.map_star`). -/
structure ColGate (v : Matrix F2 F2 ℂ) : Prop where
  /-- `v` is unitary. -/
  unitary : vᴴ * v = 1
  /-- The transversal `v̄` implements the logical `v`. -/
  col : EncInt (v.map star) v
  /-- The transversal `v` implements the logical `v̄`. -/
  col' : EncInt v (v.map star)

theorem map_star_map_star (v : Matrix F2 F2 ℂ) : (v.map star).map star = v := by
  ext a b
  simp

/-- **The column gate of a one-qubit gate of the family is again one.** -/
theorem ColGate.map_star {v : Matrix F2 F2 ℂ} (h : ColGate v) : ColGate (v.map star) where
  unitary := by
    have h1 := congrArg Matrix.transpose h.unitary
    rw [Matrix.transpose_mul, Matrix.transpose_one] at h1
    rw [← h1]
    ext a b
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  col := by
    rw [map_star_map_star]
    exact h.col'
  col' := by
    rw [map_star_map_star]
    exact h.col

end ColGate

/-! ### The locations -/

/-- **The locations of the family** on the qubits `Q`, the memory being one classical slot per
qubit: preparation of `|0⟩`, Hadamard, `CNOT`, `Z` and `X` measurements writing the slot of the
measured qubit, and a Pauli `X^a Z^b` with `(a, b)` an arbitrary function of the memory. -/
inductive QK (Q : Type)
  /-- The preparation of `|0⟩`. -/
  | prep (q : Q)
  /-- The Hadamard gate. -/
  | had (q : Q)
  /-- The `CNOT` from `q` to `q'`. -/
  | cx (q q' : Q)
  /-- The `Z` measurement, the outcome written into the slot of `q`. -/
  | measZ (q : Q)
  /-- The `X` measurement (the qubit left in `|o⟩`), the outcome written into the slot of `q`. -/
  | measX (q : Q)
  /-- The Pauli `X^a Z^b`, `(a, b) = f m` for the memory `m`. -/
  | pauli (q : Q) (f : (Q → F2) → F2 × F2)
  /-- The one-qubit gate `u m` chosen by the memory `m` (a gate location controlled by a
  classical computation on the outcomes, Gottesman, Definition 10.1, items 2 and 5, lines
  8054–8082 of `pdftotext -layout References/Gottesman/QECCbook-2026.pdf`); valid when every
  `u m` is a `ColGate`. -/
  | u1 (q : Q) (u : (Q → F2) → Matrix F2 F2 ℂ)
  /-- The `CNOT` from `q` to `q'` if `c m` holds for the memory `m`, nothing otherwise
  (Definition 10.1, items 2 and 5). -/
  | ccx (q q' : Q) (c : (Q → F2) → Bool)
  /-- **The raw preparation of the one-qubit state `ψ`** (valid when `ψ` is normalised), for
  instance the magic state `T|+⟩`; the outcome is the bit found on the qubit and is not written
  into the memory. Its compilation is not fault tolerant (`injOp`). -/
  | raw (q : Q) (ψ : F2 → ℂ)

namespace QK

variable {Q : Type} [DecidableEq Q]

/-- The location as a `QOp` with the memory `Q → F2`. -/
def op : QK Q → QOp Q (Q → F2)
  | prep q => .prep q
  | had q => .had q
  | cx q q' => .cx q q'
  | measZ q => .meas q fun m o => Function.update m q o
  | measX q => .measX q fun m o => Function.update m q o
  | pauli q f => .pauli q f
  | u1 q u => .u1 q u
  | ccx q q' c => .ccx q q' c
  | raw q ψ => .prepS q ψ

/-- A raw preparation. -/
def isRaw : QK Q → Bool
  | raw _ _ => true
  | _ => false

/-- **The valid locations**: the (controlled) `CNOT`s act on two distinct qubits, the
memory-controlled one-qubit gates are `ColGate`s, the raw preparations prepare normalised states.
Irreducible, so that elaborating against it
never evaluates a location given by a long case distinction; use the lemmas below. -/
@[irreducible] def Valid : QK Q → Prop
  | cx q q' => q ≠ q'
  | ccx q q' _ => q ≠ q'
  | u1 _ u => ∀ m, ColGate (u m)
  | raw _ ψ => star ψ ⬝ᵥ ψ = 1
  | _ => True

omit [DecidableEq Q] in
theorem Valid.ne {q q' : Q} (h : (cx q q').Valid) : q ≠ q' := by
  rwa [Valid] at h

omit [DecidableEq Q] in
theorem Valid.ccx_ne {q q' : Q} {c : (Q → F2) → Bool} (h : (ccx q q' c).Valid) : q ≠ q' := by
  rwa [Valid] at h

omit [DecidableEq Q] in
theorem Valid.colGate {q : Q} {u : (Q → F2) → Matrix F2 F2 ℂ} (h : (u1 q u).Valid) (m : Q → F2) :
    ColGate (u m) := by
  rw [Valid] at h
  exact h m

omit [DecidableEq Q] in
theorem Valid.norm {q : Q} {ψ : F2 → ℂ} (h : (raw q ψ).Valid) : star ψ ⬝ᵥ ψ = 1 := by
  rwa [Valid] at h

omit [DecidableEq Q] in
theorem valid_raw (q : Q) {ψ : F2 → ℂ} (h : star ψ ⬝ᵥ ψ = 1) : (raw q ψ).Valid := by
  rwa [Valid]

omit [DecidableEq Q] in
theorem valid_cx {q q' : Q} (h : q ≠ q') : (cx q q').Valid := by
  rwa [Valid]

omit [DecidableEq Q] in
theorem valid_ccx {q q' : Q} (h : q ≠ q') (c : (Q → F2) → Bool) : (ccx q q' c).Valid := by
  rwa [Valid]

omit [DecidableEq Q] in
theorem valid_u1 (q : Q) {u : (Q → F2) → Matrix F2 F2 ℂ} (h : ∀ m, ColGate (u m)) :
    (u1 q u).Valid := by
  rwa [Valid]

omit [DecidableEq Q] in
theorem valid_prep (q : Q) : (prep q).Valid := by
  simp [Valid]

omit [DecidableEq Q] in
theorem valid_had (q : Q) : (had q).Valid := by
  simp [Valid]

omit [DecidableEq Q] in
theorem valid_measZ (q : Q) : (measZ q).Valid := by
  simp [Valid]

omit [DecidableEq Q] in
theorem valid_measX (q : Q) : (measX q).Valid := by
  simp [Valid]

omit [DecidableEq Q] in
theorem valid_pauli (q : Q) (f : (Q → F2) → F2 × F2) : (pauli q f).Valid := by
  simp [Valid]

/-- The qubits of a location. -/
def supp (a : QK Q) : Finset Q :=
  a.op.supp

theorem card_supp_le_two (a : QK Q) : a.supp.card ≤ 2 := by
  cases a <;> simp only [supp, op, QOp.supp] <;> first
    | exact (card_singleton _).le.trans (by norm_num)
    | exact card_le_two

variable [Fintype Q]

/-- **The ideal locations are projective instruments.** -/
theorem isProj_gateK : ∀ (a : QK Q), a.Valid → ∀ m, (a.op.gateK m).IsProj
  | prep q, _, _ => isProj_placeFam1 q isProj_ket0bra
  | had q, _, _ => isProj_placeFam1 q (KFam.isProj_unitFam hadM_unitary)
  | cx _ _, h, _ => KFam.isProj_unitFam (cxQ_unitary h.ne)
  | measZ q, _, _ => isProj_placeFam1 q isProj_hZ
  | measX q, _, _ => isProj_placeFam1 q isProj_hX
  | pauli q f, _, m => isProj_placeFam1 q (KFam.isProj_unitFam (pauliM_unitary (f m).1 (f m).2))
  | u1 q _, h, m => isProj_placeFam1 q (KFam.isProj_unitFam (h.colGate m).unitary)
  | ccx _ _ c, h, m => KFam.isProj_unitFam (ite_cxQ_unitary h.ccx_ne (c m))
  | raw q _, h, _ => isProj_placeFam1 q (isProj_rawBra h.norm)

end QK

/-! ### Valid gadget locations -/

/-- **A valid gadget location**: its (controlled) `CNOT` acts on two distinct qubits, its
memory-controlled one-qubit gate is a `ColGate` for every memory, its prepared state is
normalised. Irreducible, as `QK.Valid`. -/
@[irreducible] def _root_.HilbertMB.MemEC.QOp.Valid {α R : Type} : QOp α R → Prop
  | .cx x y => x ≠ y
  | .ccx x y _ => x ≠ y
  | .u1 _ u => ∀ r, ColGate (u r)
  | .prepS _ ψ => star ψ ⬝ᵥ ψ = 1
  | _ => True

theorem _root_.HilbertMB.MemEC.QOp.valid_map {α β R : Type} {j : α → β}
    (hj : Function.Injective j) :
    ∀ a : QOp α R, a.Valid → (a.map j).Valid := by
  intro a h
  cases a <;> simp only [QOp.Valid, QOp.map] at h ⊢ <;>
    first | exact h | exact fun h' => h (hj h')

theorem _root_.HilbertMB.MemEC.QOp.valid_mapMem {α R R' : Type} (get : R' → R) (set : R' → R → R') :
    ∀ a : QOp α R, a.Valid → (a.mapMem get set).Valid := by
  intro a h
  cases a <;> simp only [QOp.Valid, QOp.mapMem] at h ⊢ <;>
    first | exact h | exact fun r => h (get r)

theorem valid_encOp {R : Type} (t : ℕ) : (encOp t : QOp (Fin 7) R).Valid := by
  unfold encOp
  split <;> simp [QOp.Valid]

theorem valid_vOp (t : ℕ) : (vOp t).Valid := by
  unfold vOp
  split_ifs
  · exact QOp.valid_map (blkQ_injective _) _ (valid_encOp _)
  · unfold vTail
    split_ifs <;> simp [QOp.Valid]

theorem valid_eTail (t : ℕ) : (eTail t).Valid := by
  rw [eTail]
  split_ifs <;> simp [QOp.Valid]

theorem valid_ecOp (t : ℕ) : (ecOp t).Valid := by
  rw [ecOp]
  split_ifs
  · apply QOp.valid_mapMem
    apply QOp.valid_map (jV_injective _)
    exact valid_vOp _
  · generalize t - 92 = u
    apply QOp.valid_mapMem
    apply QOp.valid_map (jV_injective _)
    exact valid_vOp _
  · generalize t - 184 = u
    apply QOp.valid_mapMem
    apply QOp.valid_map Sum.inl_injective
    exact valid_eTail _

theorem valid_injOp {R : Type} {ψ : F2 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (t : ℕ) :
    (injOp ψ t : QOp (Fin 7) R).Valid := by
  unfold injOp
  split_ifs
  · rwa [QOp.Valid]
  · exact valid_encOp _
  · simp [QOp.Valid]
  · simp [QOp.Valid]
  · exact valid_encOp _

/-! ### Raw preparations -/

/-- A raw preparation among the gadget locations. -/
def _root_.HilbertMB.MemEC.QOp.isRaw {α R : Type} : QOp α R → Bool
  | .prepS _ _ => true
  | _ => false

theorem _root_.HilbertMB.MemEC.QOp.isRaw_map {α β R : Type} (j : α → β) (a : QOp α R) :
    (a.map j).isRaw = a.isRaw := by
  cases a <;> rfl

theorem _root_.HilbertMB.MemEC.QOp.isRaw_mapMem {α R R' : Type} (get : R' → R)
    (set : R' → R → R') (a : QOp α R) : (a.mapMem get set).isRaw = a.isRaw := by
  cases a <;> rfl

theorem encOp_isRaw {R : Type} (t : ℕ) : (encOp t : QOp (Fin 7) R).isRaw = false := by
  unfold encOp
  split <;> rfl

theorem vOp_isRaw (t : ℕ) : (vOp t).isRaw = false := by
  unfold vOp
  split_ifs
  · rw [QOp.isRaw_map]
    exact encOp_isRaw _
  · unfold vTail
    split_ifs <;> rfl

theorem ecOp_isRaw (t : ℕ) : (ecOp t).isRaw = false := by
  rw [ecOp]
  split_ifs <;> rw [QOp.isRaw_mapMem, QOp.isRaw_map]
  · exact vOp_isRaw _
  · exact vOp_isRaw _
  · rw [eTail]
    split_ifs <;> rfl

/-! ### Circuits of the family -/

/-- **A circuit of the family** on the qubits `Q`: `n + 2` locations of `QK Q` in time order, any
input state, and any classical post-processing of the final memory and readout. -/
structure QSpec (Q : Type) [Fintype Q] [DecidableEq Q] (n : ℕ) (Out : Type) where
  /-- The location at each time. -/
  kind : Fin (n + 2) → QK Q
  /-- The `CNOT`s act on distinct qubits. -/
  valid : ∀ j, (kind j).Valid
  /-- The input state. -/
  input : (Q → F2) → ℂ
  input_norm : star input ⬝ᵥ input = 1
  /-- The classical post-processing of the final memory and readout. -/
  read : (Q → F2) → (Q → F2) → Out

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- **A circuit without raw preparations**: every location is fault tolerantly compiled, and its
exRec tolerates one fault (`QK.Shape.tol`). -/
def NoRaw (A : QSpec Q n Out) : Prop :=
  ∀ j, (A.kind j).isRaw = false

/-- The qubits of each location. -/
def blk (A : QSpec Q n Out) (j : Fin (n + 2)) : Finset Q :=
  (A.kind j).supp

/-- **The circuit with noiseless classical memory** `Q → F2` (one slot per qubit), starting at
`0`. -/
noncomputable def circuit (A : QSpec Q n Out) : CMCircuit n (Q → F2) (Q → F2) Out where
  O j := (A.kind j).op.O
  gate j := (A.kind j).op.gate
  gate_proj j m := QK.isProj_gateK _ (A.valid j) m
  upd j := (A.kind j).op.upd
  input := A.input
  input_norm := A.input_norm
  m0 := 0
  read := A.read

theorem gateLocal (A : QSpec Q n Out) : A.circuit.GateLocal A.blk :=
  fun j m o => QOp.isSupportedOn_gate (A.kind j).op m o

end QSpec

/-! ### The compiler -/

section Compile

variable {Q : Type}

/-- The data qubit `i` of a block. -/
def dq (i : Fin 7) : MQ := .inl (0, i)

theorem dq_injective : Function.Injective dq := fun i i' h => by
  simpa [dq] using h

/-- **The decoded memory**: the Hamming decoding of the seven data slots of every block. -/
def memDecQ (m : Q × MQ → F2) : Q → F2 :=
  fun q => decodeBit fun i => m (q, dq i)

/-- **A gadget location placed into the compiled circuit**: placed along `ι`, its controls read
the gadget memory through `rd`, its measurements writing the slots of the measured qubits. -/
def conv {α R Q' : Type} (ι : α → Q') (rd : (Q' → F2) → R) : QOp α R → QK Q'
  | .prep a => .prep (ι a)
  | .had a => .had (ι a)
  | .cx a a' => .cx (ι a) (ι a')
  | .meas a _ => .measZ (ι a)
  | .measX a _ => .measX (ι a)
  | .pauli a f => .pauli (ι a) (f ∘ rd)
  | .u1 a u => .u1 (ι a) (u ∘ rd)
  | .ccx a a' c => .ccx (ι a) (ι a') (c ∘ rd)
  | .prepS a ψ => .raw (ι a) ψ

theorem conv_isRaw {α R Q' : Type} (ι : α → Q') (rd : (Q' → F2) → R) (a : QOp α R) :
    (conv ι rd a).isRaw = a.isRaw := by
  cases a <;> rfl

theorem conv_valid {α R Q' : Type} {ι : α → Q'} (hι : Function.Injective ι)
    (rd : (Q' → F2) → R) : ∀ a : QOp α R, a.Valid → (conv ι rd a).Valid := by
  intro a h
  cases a <;> simp only [QOp.Valid, QK.Valid, conv] at h ⊢ <;>
    first | exact h | exact fun h' => h (hι h') | exact fun m => h (rd m)

/-- The memory slot of the record `p` of the part `c` of the EC gadget (`c = 0, 1`: the two
verifications, `c = 2`: the syndrome extraction): the qubit whose measurement writes it. -/
def ecSlot : Fin 3 → Fin 2 × Fin 7 → MQ
  | 0, p => .inr (0, p.1, p.2)
  | 1, p => .inr (1, p.1, p.2)
  | 2, p => .inl (p.1.succ, p.2)

/-- The memory of the EC gadget of the block `q`, read from the slots of its qubits. -/
def ecRd (q : Q) (m : Q × MQ → F2) : R2 :=
  fun c p => m (q, ecSlot c p)

/-- The memory of the verified preparation on the data block of `q` (copies: the ancilla blocks),
read from the slots of the copies. -/
def vRd (q : Q) (m : Q × MQ → F2) : R1 :=
  fun p => m (q, .inl (p.1.succ, p.2))

/-- The qubits of the block `q`. -/
def ιB (q : Q) : MQ → Q × MQ := fun x => (q, x)

theorem ιB_injective (q : Q) : Function.Injective (ιB q) := fun _ _ h =>
  (Prod.ext_iff.1 h).2

/-- The data and ancilla blocks of `q`, for the verified preparation. -/
def ιP (q : Q) : Fin 3 × Fin 7 → Q × MQ := fun p => (q, .inl p)

theorem ιP_injective (q : Q) : Function.Injective (ιP q) := fun _ _ h => by
  simpa [ιP] using h

/-- The location `t` of the EC gadget of the block `q`. -/
noncomputable def ecK (q : Q) (t : ℕ) : QK (Q × MQ) :=
  conv (ιB q) (ecRd q) (ecOp t)

/-- The location `t` of the verified preparation of the data block of `q`. -/
def vK (q : Q) (t : ℕ) : QK (Q × MQ) :=
  conv (ιP q) (vRd q) (vOp t)

theorem ecK_valid (q : Q) (t : ℕ) : (ecK q t).Valid :=
  conv_valid (ιB_injective q) _ _ (valid_ecOp t)

theorem vK_valid (q : Q) (t : ℕ) : (vK q t).Valid :=
  conv_valid (ιP_injective q) _ _ (valid_vOp t)

theorem ecK_isRaw (q : Q) (t : ℕ) : (ecK q t).isRaw = false := by
  rw [ecK, conv_isRaw]
  exact ecOp_isRaw t

theorem vK_isRaw (q : Q) (t : ℕ) : (vK q t).isRaw = false := by
  rw [vK, conv_isRaw]
  exact vOp_isRaw t

/-- The data qubits of the block `q`. -/
def ιD (q : Q) : Fin 7 → Q × MQ := fun i => (q, dq i)

theorem ιD_injective (q : Q) : Function.Injective (ιD q) := fun _ _ h =>
  dq_injective (Prod.ext_iff.1 h).2

/-- **The location `t` of the injection of `ψ` into the data block of `q`** (`injOp`, not fault
tolerant; it reads no memory). -/
def injK (ψ : F2 → ℂ) (q : Q) (t : ℕ) : QK (Q × MQ) :=
  conv (ιD q) (fun _ => ()) (injOp ψ t)

theorem injK_valid {ψ : F2 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (q : Q) (t : ℕ) : (injK ψ q t).Valid :=
  conv_valid (ιD_injective q) _ _ (valid_injOp hψ t)

/-- **The length of the segment of a location.** -/
def QK.len : QK Q → ℕ
  | .prep _ => 318
  | .had _ => 233
  | .cx _ _ => 459
  | .measZ _ => 332
  | .measX _ => 332
  | .pauli _ _ => 233
  | .u1 _ _ => 233
  | .ccx _ _ _ => 459
  | .raw _ _ => 247

theorem QK.len_pos (a : QK Q) : 2 ≤ a.len := by
  cases a <;> simp [QK.len]

theorem QK.len_le (a : QK Q) : a.len ≤ 459 := by
  cases a <;> simp [QK.len]

/-- The segment of a measurement: the seven column measurements `mk`, the verified preparation
of `|0̄⟩` on the data block, the transversal `X̄^o` for the decoded outcome `o`, the EC gadget. -/
noncomputable def segMeas (mk : Q × MQ → QK (Q × MQ)) (q : Q) (t : ℕ) : QK (Q × MQ) :=
  if t < 7 then mk (q, dq (fin7 t)) else if t < 99 then vK q (t - 7)
  else if t < 106 then .pauli (q, dq (fin7 (t - 99))) (fun m => (memDecQ m q, 0))
  else ecK q (t - 106)

/-- The segment of a one-qubit gate: the seven column gates `gk`, then the EC gadget. -/
noncomputable def seg1 (gk : Q × MQ → QK (Q × MQ)) (q : Q) (t : ℕ) : QK (Q × MQ) :=
  if t < 7 then gk (q, dq (fin7 t)) else ecK q (t - 7)

/-- The segment of a preparation: the verified preparation, then the EC gadget. -/
noncomputable def segPrep (q : Q) (t : ℕ) : QK (Q × MQ) :=
  if t < 92 then vK q t else ecK q (t - 92)

/-- The segment of a `CNOT`: the seven column `CNOT`s, then the EC gadgets of both blocks. -/
noncomputable def segCx (q q' : Q) (t : ℕ) : QK (Q × MQ) :=
  if t < 7 then .cx (q, dq (fin7 t)) (q', dq (fin7 t))
  else if t < 233 then ecK q (t - 7) else ecK q' (t - 233)

/-- The segment of a memory-controlled `CNOT`: the seven column `CNOT`s, each controlled by `c`
of the decoded memory, then the EC gadgets of both blocks. -/
noncomputable def segCcx (c : (Q → F2) → Bool) (q q' : Q) (t : ℕ) : QK (Q × MQ) :=
  if t < 7 then .ccx (q, dq (fin7 t)) (q', dq (fin7 t)) (c ∘ memDecQ)
  else if t < 233 then ecK q (t - 7) else ecK q' (t - 233)

/-- The segment of a raw preparation: the injection of `ψ` into the data block (`injK`), then
the EC gadget. -/
noncomputable def segRaw (ψ : F2 → ℂ) (q : Q) (t : ℕ) : QK (Q × MQ) :=
  if t < 21 then injK ψ q t else ecK q (t - 21)

/-- **The segment of a location**: the location `t` of its gadget, then of its EC gadgets. The
memory-controlled one-qubit gate `u` is compiled into the seven column gates `ū` of the decoded
memory (`ColGate`), the raw preparation into the non-fault-tolerant injection (`segRaw`). -/
noncomputable def segOp : QK Q → ℕ → QK (Q × MQ)
  | .prep q => segPrep q
  | .had q => seg1 .had q
  | .cx q q' => segCx q q'
  | .measZ q => segMeas .measZ q
  | .measX q => segMeas .measX q
  | .pauli q f => seg1 (fun x => .pauli x (f ∘ memDecQ)) q
  | .u1 q u => seg1 (fun x => .u1 x fun m => (u (memDecQ m)).map star) q
  | .ccx q q' c => segCcx c q q'
  | .raw q ψ => segRaw ψ q

theorem segOp_had (q : Q) : segOp (.had q) = seg1 QK.had q := rfl

theorem segOp_measZ (q : Q) : segOp (.measZ q) = segMeas QK.measZ q := rfl

theorem segOp_measX (q : Q) : segOp (.measX q) = segMeas QK.measX q := rfl

theorem segOp_pauli (q : Q) (f : (Q → F2) → F2 × F2) :
    segOp (.pauli q f) = seg1 (fun x => .pauli x (f ∘ memDecQ)) q := rfl

theorem segOp_prep (q : Q) : segOp (.prep q) = segPrep q := rfl

theorem segOp_cx (q q' : Q) : segOp (.cx q q') = segCx q q' := rfl

theorem segOp_u1 (q : Q) (u : (Q → F2) → Matrix F2 F2 ℂ) :
    segOp (.u1 q u) = seg1 (fun x => .u1 x fun m => (u (memDecQ m)).map star) q := rfl

theorem segOp_ccx (c : (Q → F2) → Bool) (q q' : Q) : segOp (.ccx q q' c) = segCcx c q q' := rfl

theorem segOp_raw (q : Q) (ψ : F2 → ℂ) : segOp (.raw q ψ) = segRaw ψ q := rfl

theorem segMeas_valid {mk : Q × MQ → QK (Q × MQ)} (hmk : ∀ x, (mk x).Valid) (q : Q) (t : ℕ) :
    (segMeas mk q t).Valid := by
  unfold segMeas
  split_ifs
  · exact hmk _
  · exact vK_valid q _
  · exact QK.valid_pauli _ _
  · exact ecK_valid q _

theorem seg1_valid {gk : Q × MQ → QK (Q × MQ)} (hgk : ∀ x, (gk x).Valid) (q : Q) (t : ℕ) :
    (seg1 gk q t).Valid := by
  unfold seg1
  split_ifs
  · exact hgk _
  · exact ecK_valid q _

theorem segOp_valid : ∀ (a : QK Q), a.Valid → ∀ t, (segOp a t).Valid
  | .prep q, _, t => by
    change (segPrep q t).Valid
    unfold segPrep
    split_ifs
    · exact vK_valid q t
    · exact ecK_valid q _
  | .had q, _, t => by
    rw [segOp_had]
    exact seg1_valid (gk := QK.had) QK.valid_had q t
  | .cx q q', h, t => by
    change (segCx q q' t).Valid
    unfold segCx
    split_ifs
    · exact QK.valid_cx fun h' => h.ne (congrArg Prod.fst h')
    · exact ecK_valid q (t - 7)
    · exact ecK_valid q' (t - 233)
  | .measZ q, _, t => by
    rw [segOp_measZ]
    exact segMeas_valid (mk := QK.measZ) QK.valid_measZ q t
  | .measX q, _, t => by
    rw [segOp_measX]
    exact segMeas_valid (mk := QK.measX) QK.valid_measX q t
  | .pauli q f, _, t => by
    rw [segOp_pauli]
    exact seg1_valid (gk := fun x => .pauli x (f ∘ memDecQ)) (fun x => QK.valid_pauli x _) q t
  | .u1 q u, h, t => by
    rw [segOp_u1]
    exact seg1_valid (fun x => QK.valid_u1 x fun m => (h.colGate (memDecQ m)).map_star) q t
  | .ccx q q' c, h, t => by
    change (segCcx c q q' t).Valid
    unfold segCcx
    split_ifs
    · exact QK.valid_ccx (fun h' => h.ccx_ne (congrArg Prod.fst h')) _
    · exact ecK_valid q (t - 7)
    · exact ecK_valid q' (t - 233)
  | .raw q ψ, h, t => by
    rw [segOp_raw, segRaw]
    split_ifs
    · exact injK_valid h.norm q t
    · exact ecK_valid q _

/-- **The compilation of a location other than a raw preparation contains no raw preparation.** -/
theorem segOp_isRaw : ∀ (a : QK Q), a.isRaw = false → ∀ t, (segOp a t).isRaw = false := by
  intro a ha t
  cases a
  case raw => cases ha
  all_goals simp only [segOp, segPrep, seg1, segCx, segCcx, segMeas]; split_ifs <;>
    first | exact ecK_isRaw _ _ | exact vK_isRaw _ _ | rfl

end Compile

/-! ### The encoded input -/

section Input

variable {Q : Type}

/-- A configuration of the data qubits, the workspaces in `|0⟩`. -/
def dataCfg (y : Q → Fin 7 → F2) : Q × MQ → F2
  | (q, .inl (c, i)) => if c = 0 then y q i else 0
  | (_, .inr _) => 0

/-- The workspace qubits are in `|0⟩`. -/
def WsZero (σ : Q × MQ → F2) : Prop :=
  ∀ q x, (∀ i, x ≠ dq i) → σ (q, x) = 0

instance [Fintype Q] (σ : Q × MQ → F2) : Decidable (WsZero σ) := by
  unfold WsZero
  infer_instance

theorem dataCfg_dq (y : Q → Fin 7 → F2) (q : Q) (i : Fin 7) : dataCfg y (q, dq i) = y q i := by
  simp [dataCfg, dq]

theorem wsZero_dataCfg (y : Q → Fin 7 → F2) : WsZero (dataCfg y) := by
  rintro q ((⟨c, i⟩ | p)) h
  · have hc : c ≠ 0 := fun hc => h i (by rw [hc]; rfl)
    simp [dataCfg, hc]
  · rfl

theorem dataCfg_injective : Function.Injective (dataCfg (Q := Q)) := fun y y' h => by
  funext q i
  have := congrFun h (q, dq i)
  rwa [dataCfg_dq, dataCfg_dq] at this

theorem eq_dataCfg {σ : Q × MQ → F2} (h : WsZero σ) :
    σ = dataCfg fun q i => σ (q, dq i) := by
  funext ⟨q, x⟩
  rcases x with ⟨c, i⟩ | p
  · by_cases hc : c = 0
    · subst hc
      simp [dataCfg, dq]
    · simp only [dataCfg, hc, ite_false]
      exact h q _ fun i' h' => hc (by
        simp only [dq, Sum.inl.injEq, Prod.mk.injEq] at h'
        exact h'.1)
  · exact h q _ fun i h' => by simp [dq] at h'

/-- The logical input on the encoded registers of `DepthOne.encIn`. -/
def in1 (ψ : (Q → F2) → ℂ) : (Q → Fin 1 → F2) → ℂ :=
  fun y => ψ fun q => y q 0

/-- The equivalence `(Q → Fin 1 → F2) ≃ (Q → F2)`. -/
def e1 : (Q → Fin 1 → F2) ≃ (Q → F2) where
  toFun y q := y q 0
  invFun σ q _ := σ q
  left_inv y := by
    funext q i
    rw [Subsingleton.elim i 0]
  right_inv _ := rfl

theorem in1_norm [Fintype Q] [DecidableEq Q] {ψ : (Q → F2) → ℂ} (h : star ψ ⬝ᵥ ψ = 1) :
    star (in1 ψ) ⬝ᵥ in1 ψ = 1 := by
  rw [← h]
  exact (e1 (Q := Q)).sum_comp fun σ => star (ψ σ) * ψ σ

/-- **The encoded input**: the input in Steane blocks with zero syndromes, the workspaces in
`|0⟩`. -/
noncomputable def encInput [Fintype Q] [DecidableEq Q] (ψ : (Q → F2) → ℂ) : (Q × MQ → F2) → ℂ :=
  fun σ => if WsZero σ then DepthOne.encIn (in1 ψ) (fun q i => σ (q, dq i)) else 0

theorem encInput_norm [Fintype Q] [DecidableEq Q] {ψ : (Q → F2) → ℂ} (h : star ψ ⬝ᵥ ψ = 1) :
    star (encInput ψ) ⬝ᵥ encInput ψ = 1 := by
  rw [← DepthOne.encIn_norm (in1_norm h)]
  simp only [dotProduct, Pi.star_apply]
  symm
  refine Fintype.sum_of_injective dataCfg dataCfg_injective _ _ (fun σ hσ => ?_) (fun y => ?_)
  · have hw : ¬ WsZero σ := fun hw => hσ ⟨_, (eq_dataCfg hw).symm⟩
    simp [encInput, hw]
  · simp only [encInput, wsZero_dataCfg, ite_true, dataCfg_dq]

end Input

/-! ### The compiled circuit -/

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- The number of locations of the compiled circuit. -/
def total (A : QSpec Q n Out) : ℕ :=
  ∑ j, (A.kind j).len

theorem two_le_total (A : QSpec Q n Out) : 2 ≤ A.total :=
  (QK.len_pos (A.kind 0)).trans (Finset.single_le_sum (f := fun j => (A.kind j).len)
    (fun _ _ => Nat.zero_le _) (mem_univ _))

/-- The compiled circuit has the locations `0, …, nc + 1`. -/
def nc (A : QSpec Q n Out) : ℕ :=
  A.total - 2

/-- **The locations of the compiled circuit**: the location `t` of the segment of `j`, in
lexicographic (time) order. -/
def locEq (A : QSpec Q n Out) : (Σ j : Fin (n + 2), Fin (A.kind j).len) ≃ Fin (A.nc + 2) :=
  finSigmaFinEquiv.trans (finCongr (by have := A.two_le_total; unfold nc total at *; omega))

/-- The first location of the segment of `j`. -/
def off (A : QSpec Q n Out) (j : Fin (n + 2)) : ℕ :=
  ∑ i : Fin j, (A.kind (Fin.castLE j.isLt.le i)).len

theorem locEq_val (A : QSpec Q n Out) (p : Σ j : Fin (n + 2), Fin (A.kind j).len) :
    (A.locEq p).val = A.off p.1 + p.2.val := by
  simp [locEq, off, finSigmaFinEquiv_apply]

/-- **The compilation into the Steane code with EC between the locations**: every location
becomes its segment; the input is encoded with zero syndromes and the workspaces in `|0⟩`; the
readout decodes the final memory and the final readout block by block with the Hamming decoder.
It is again a circuit of the family. -/
noncomputable def compile (A : QSpec Q n Out) : QSpec (Q × MQ) A.nc Out where
  kind y := segOp (A.kind (A.locEq.symm y).1) (A.locEq.symm y).2
  valid _ := segOp_valid _ (A.valid _) _
  input := encInput A.input
  input_norm := encInput_norm A.input_norm
  read m σ := A.read (memDecQ m) fun q => decodeBit fun i => σ (q, dq i)

theorem compile_kind (A : QSpec Q n Out) (j : Fin (n + 2)) (t : Fin (A.kind j).len) :
    A.compile.kind (A.locEq ⟨j, t⟩) = segOp (A.kind j) t := by
  change segOp (A.kind (A.locEq.symm (A.locEq ⟨j, t⟩)).1) (A.locEq.symm (A.locEq ⟨j, t⟩)).2 = _
  rw [Equiv.symm_apply_apply]

end QSpec

/-! ### The layout and the sites of `FT(C)` -/

section Sites

variable {Q : Type} [DecidableEq Q]

/-- **The EC gadget at a position of a segment**: the block it corrects and its location. -/
def ecPos : QK Q → ℕ → Option (Q × Fin 226)
  | .prep q, t => if h : 92 ≤ t ∧ t < 318 then some (q, ⟨t - 92, by omega⟩) else none
  | .had q, t => if h : 7 ≤ t ∧ t < 233 then some (q, ⟨t - 7, by omega⟩) else none
  | .cx q q', t => if h : 7 ≤ t ∧ t < 233 then some (q, ⟨t - 7, by omega⟩)
      else if h' : 233 ≤ t ∧ t < 459 then some (q', ⟨t - 233, by omega⟩) else none
  | .measZ q, t => if h : 106 ≤ t ∧ t < 332 then some (q, ⟨t - 106, by omega⟩) else none
  | .measX q, t => if h : 106 ≤ t ∧ t < 332 then some (q, ⟨t - 106, by omega⟩) else none
  | .pauli q _, t => if h : 7 ≤ t ∧ t < 233 then some (q, ⟨t - 7, by omega⟩) else none
  | .u1 q _, t => if h : 7 ≤ t ∧ t < 233 then some (q, ⟨t - 7, by omega⟩) else none
  | .ccx q q' _, t => if h : 7 ≤ t ∧ t < 233 then some (q, ⟨t - 7, by omega⟩)
      else if h' : 233 ≤ t ∧ t < 459 then some (q', ⟨t - 233, by omega⟩) else none
  | .raw q _, t => if h : 21 ≤ t ∧ t < 247 then some (q, ⟨t - 21, by omega⟩) else none

end Sites

/-! ### The shape of a segment -/

section Shape

variable {Q : Type}

/-- **The shape of a segment**: the length of its gadget, the blocks of its trailing EC gadgets
(a second one for a two-block location), the locations of its gadget, and the number of faults
its exRec tolerates. -/
structure QK.Shape (Q : Type) where
  /-- The length of the gadget: the positions before the first EC gadget. -/
  gLen : ℕ
  /-- The block of the first trailing EC gadget. -/
  b1 : Q
  /-- The block of the second trailing EC gadget, if any. -/
  b2 : Option Q
  /-- The location `t < gLen` of the gadget. -/
  gad : ℕ → QK (Q × MQ)
  /-- **The number of faults the exRec tolerates**: `1` for a fault-tolerant gadget (the Steane
  code corrects one error), `0` for the non-fault-tolerant injection of a raw preparation. It is
  the criterion of Procedure 14.1 at the location (`QSpec.crit`). -/
  tol : ℕ

/-- The shape of the segment of a location. -/
def QK.shape : QK Q → QK.Shape Q
  | .prep q => ⟨92, q, none, vK q, 1⟩
  | .had q => ⟨7, q, none, fun t => .had (q, dq (fin7 t)), 1⟩
  | .cx q q' => ⟨7, q, some q', fun t => .cx (q, dq (fin7 t)) (q', dq (fin7 t)), 1⟩
  | .measZ q => ⟨106, q, none, fun t => if t < 7 then .measZ (q, dq (fin7 t))
      else if t < 99 then vK q (t - 7)
      else .pauli (q, dq (fin7 (t - 99))) fun m => (memDecQ m q, 0), 1⟩
  | .measX q => ⟨106, q, none, fun t => if t < 7 then .measX (q, dq (fin7 t))
      else if t < 99 then vK q (t - 7)
      else .pauli (q, dq (fin7 (t - 99))) fun m => (memDecQ m q, 0), 1⟩
  | .pauli q f => ⟨7, q, none, fun t => .pauli (q, dq (fin7 t)) (f ∘ memDecQ), 1⟩
  | .u1 q u => ⟨7, q, none, fun t => .u1 (q, dq (fin7 t)) fun m => (u (memDecQ m)).map star, 1⟩
  | .ccx q q' c =>
    ⟨7, q, some q', fun t => .ccx (q, dq (fin7 t)) (q', dq (fin7 t)) (c ∘ memDecQ), 1⟩
  | .raw q ψ => ⟨21, q, none, injK ψ q, 0⟩

/-- **The length of the gadget of a segment**: the positions before its first EC gadget. -/
def gLen (a : QK Q) : ℕ :=
  a.shape.gLen

/-- The location `t` of the trailing EC gadgets of a segment of shape `s`. -/
noncomputable def QK.Shape.ec (s : QK.Shape Q) (t : ℕ) : QK (Q × MQ) :=
  match s.b2 with
  | none => ecK s.b1 t
  | some q' => if t < 226 then ecK s.b1 t else ecK q' (t - 226)

theorem QK.Shape.ec_of_lt (s : QK.Shape Q) {t : ℕ} (ht : t < 226) : s.ec t = ecK s.b1 t := by
  unfold QK.Shape.ec
  split
  · rfl
  · exact ite_eq_left ht

theorem QK.Shape.ec_of_le (s : QK.Shape Q) {q' : Q} (hq : s.b2 = some q') {t : ℕ}
    (ht : 226 ≤ t) : s.ec t = ecK q' (t - 226) := by
  rw [QK.Shape.ec, hq]
  exact ite_eq_right (by omega)

/-- The segment length: the gadget, then one or two EC gadgets of `226` locations. -/
theorem QK.len_eq (a : QK Q) :
    a.len = gLen a + 226 + if a.shape.b2.isSome then 226 else 0 := by
  cases a <;> rfl

/-- **The segment of a location**: its gadget, then its trailing EC gadgets. -/
theorem segOp_eq (a : QK Q) (t : ℕ) :
    segOp a t = if t < gLen a then a.shape.gad t else a.shape.ec (t - gLen a) := by
  cases a with
  | cx q q' =>
    rw [show gLen (QK.cx q q') = 7 from rfl]
    simp only [segOp, segCx, QK.shape, QK.Shape.ec]
    split_ifs <;> first | omega | rw [Nat.sub_sub] | rfl
  | ccx q q' c =>
    rw [show gLen (QK.ccx q q' c) = 7 from rfl]
    simp only [segOp, segCcx, QK.shape, QK.Shape.ec]
    split_ifs <;> first | omega | rw [Nat.sub_sub] | rfl
  | measZ q =>
    rw [show gLen (QK.measZ q) = 106 from rfl]
    simp only [segOp, segMeas, QK.shape]
    split_ifs <;> first | rfl | omega
  | measX q =>
    rw [show gLen (QK.measX q) = 106 from rfl]
    simp only [segOp, segMeas, QK.shape]
    split_ifs <;> first | rfl | omega
  | _ => rfl

/-- **The EC position of a segment**: the location `t - gLen` of the EC gadget of the first
block, then the location `t - gLen - 226` of the EC gadget of the second block. -/
theorem ecPos_eq (a : QK Q) (t : ℕ) : ecPos a t =
    if h : gLen a ≤ t ∧ t < gLen a + 226 then some (a.shape.b1, ⟨t - gLen a, by omega⟩)
    else match a.shape.b2 with
      | none => none
      | some q' => if h' : gLen a + 226 ≤ t ∧ t < gLen a + 452 then
          some (q', ⟨t - gLen a - 226, by omega⟩) else none := by
  cases a
  all_goals rfl

theorem ecPos_eq_some_iff (a : QK Q) (t : ℕ) (x : Q × Fin 226) : ecPos a t = some x ↔
    x.1 = a.shape.b1 ∧ t = gLen a + x.2 ∨ a.shape.b2 = some x.1 ∧ t = gLen a + 226 + x.2 := by
  rcases x with ⟨b, l, hl⟩
  rw [ecPos_eq]
  split_ifs with h1 h2
  · simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact Or.inl ⟨rfl, by omega⟩
    · rintro (⟨rfl, rfl⟩ | ⟨-, rfl⟩)
      · exact ⟨rfl, by omega⟩
      · omega
  · rcases a.shape.b2 with _ | q'
    · simp only [reduceCtorEq, false_and, or_false, false_iff, not_and]
      omega
    · simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact Or.inr ⟨rfl, by omega⟩
      · rintro (⟨-, rfl⟩ | ⟨rfl, rfl⟩)
        · omega
        · exact ⟨rfl, by omega⟩
  · rcases a.shape.b2 with _ | q' <;> simp only [reduceCtorEq, false_iff, not_or, not_and] <;>
      exact ⟨fun _ => by omega, fun _ => by omega⟩

theorem ecPos_eq_none_iff (a : QK Q) (t : ℕ) : ecPos a t = none ↔ t < gLen a ∨ a.len ≤ t := by
  have hl := QK.len_eq a
  rw [ecPos_eq]
  split_ifs with h1 h2 <;> rcases hb : a.shape.b2 with _ | q' <;>
    simp only [hb, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ite_false,
      ite_true, reduceCtorEq, false_iff, true_iff] at hl ⊢ <;> omega

theorem gLen_le (a : QK Q) : gLen a ≤ a.len := by
  rw [QK.len_eq]
  omega

theorem ecPos_of_lt_gLen (a : QK Q) {t : ℕ} (h : t < gLen a) : ecPos a t = none :=
  (ecPos_eq_none_iff a t).2 (Or.inl h)

theorem ecPos_val_le {a : QK Q} {t : ℕ} {x : Q × Fin 226} (h : ecPos a t = some x) :
    x.2.val ≤ t := by
  rcases (ecPos_eq_some_iff a t x).1 h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega

/-- **The EC position of a segment is an EC location.** -/
theorem segOp_of_ecPos {a : QK Q} {t : ℕ} {x : Q × Fin 226} (h : ecPos a t = some x) :
    segOp a t = ecK x.1 x.2.val := by
  rcases (ecPos_eq_some_iff a t x).1 h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · rw [segOp_eq, ite_eq_right (by omega), Nat.add_sub_cancel_left,
      QK.Shape.ec_of_lt _ x.2.isLt, h1]
  · rw [segOp_eq, ite_eq_right (by omega), QK.Shape.ec_of_le _ h1 (by omega),
      show gLen a + 226 + x.2.val - gLen a - 226 = x.2.val by omega]

theorem QK.shape_b1_ne {a : QK Q} (ha : a.Valid) {q' : Q} (h : a.shape.b2 = some q') :
    a.shape.b1 ≠ q' := by
  cases a <;> simp only [QK.shape, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · exact ha.ne
  · exact ha.ccx_ne

theorem ecPos_inj {a : QK Q} (ha : a.Valid) {t t' : ℕ} {x : Q × Fin 226}
    (h : ecPos a t = some x) (h' : ecPos a t' = some x) : t = t' := by
  rcases (ecPos_eq_some_iff a t x).1 h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
    rcases (ecPos_eq_some_iff a t' x).1 h' with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
  · rfl
  · exact absurd h1.symm (QK.shape_b1_ne ha h2)
  · exact absurd h2.symm (QK.shape_b1_ne ha h1)
  · rfl

variable [DecidableEq Q]

theorem QK.mem_supp_iff (a : QK Q) (b : Q) :
    b ∈ a.supp ↔ b = a.shape.b1 ∨ a.shape.b2 = some b := by
  cases a <;> simp [QK.supp, QK.op, QOp.supp, QK.shape, eq_comm]

omit [DecidableEq Q] in
/-- **The exRec of a location tolerates at most one fault**, exactly one unless it is a raw
preparation. -/
theorem QK.tol_le_one (a : QK Q) : a.shape.tol ≤ 1 := by
  cases a <;> simp [QK.shape]

omit [DecidableEq Q] in
theorem QK.tol_eq_one {a : QK Q} (h : a.isRaw = false) : a.shape.tol = 1 := by
  cases a
  case raw => cases h
  all_goals rfl

theorem ecPos_mem {a : QK Q} {t : ℕ} {x : Q × Fin 226} (h : ecPos a t = some x) :
    x.1 ∈ a.supp := by
  rcases (ecPos_eq_some_iff a t x).1 h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact (QK.mem_supp_iff a _).2 (Or.inl h1)
  · exact (QK.mem_supp_iff a _).2 (Or.inr h1)

end Shape

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- **The layout of a circuit of the family**: a link from each location to the next location
acting on each of its qubits (`Layout.ofUses`). -/
def layout (A : QSpec Q n Out) : Layout n Q (Layout.ULink A.blk) :=
  Layout.ofUses A.blk

/-- **The exRecs of the compiled circuit have at most `1363` locations**: at most two leading and
two trailing EC gadgets of `226` locations, and a gadget of at most `459` locations. -/
theorem card_exRec_le (A : QSpec Q n Out) (j : Fin (n + 2)) (cut : Layout.ULink A.blk → Bool) :
    #(A.layout.W.exRec (Le := Fin 226) (Lg := fun _ => Fin 459) j cut) ≤ 1363 := by
  have h := A.layout.card_exRec_le_of_card_blk (Le := Fin 226) (Lg := Fin 459) (m := 2)
    (fun j => QK.card_supp_le_two (A.kind j)) j cut
  simpa using h

/-- **The site of `FT(C)` of the location `t` of the segment of `j`**: the location of the EC
gadget of the link leaving `j` on the corrected block if there is one, otherwise a location of the
gadget of `j`. -/
noncomputable def siteOf (A : QSpec Q n Out) (j : Fin (n + 2)) (t : Fin (A.kind j).len) :
    Site n (Layout.ULink A.blk) (Fin 226) (Fin 459) :=
  if h : ∃ x, ecPos (A.kind j) t = some x ∧ Layout.HasNext A.blk j.val x.1 then
    DagExRec.Site.ec ⟨(j, h.choose.1), ecPos_mem h.choose_spec.1, h.choose_spec.2⟩ h.choose.2
  else DagExRec.Site.gad j ⟨t, t.isLt.trans_le (QK.len_le _)⟩

theorem siteOf_injective (A : QSpec Q n Out) {j j' : Fin (n + 2)} {t : Fin (A.kind j).len}
    {t' : Fin (A.kind j').len} (h : A.siteOf j t = A.siteOf j' t') :
    (⟨j, t⟩ : Σ j : Fin (n + 2), Fin (A.kind j).len) = ⟨j', t'⟩ := by
  unfold siteOf at h
  split_ifs at h with h1 h2 h2
  · obtain ⟨hk, hb⟩ := DagExRec.Site.ec_injective2 h
    have hk' := congrArg Subtype.val hk
    simp only [Prod.mk.injEq] at hk'
    obtain ⟨rfl, hq⟩ := hk'
    have hx : h1.choose = h2.choose := Prod.ext hq hb
    have := ecPos_inj (A.valid j) h1.choose_spec.1 (hx ▸ h2.choose_spec.1)
    rw [Fin.val_eq_val] at this
    rw [this]
  · exact absurd h (DagExRec.Site.ec_ne_gad _ _ _ _)
  · exact absurd h.symm (DagExRec.Site.ec_ne_gad _ _ _ _)
  · have h3 := Sum.inr_injective h
    obtain ⟨rfl, h4⟩ := Sigma.mk.inj_iff.1 h3
    have h5 := congrArg Fin.val (eq_of_heq h4)
    simp only at h5
    rw [Fin.val_eq_val] at h5
    rw [h5]

/-- **The locations of the compiled circuit as locations of `FT(C)`** (injective). -/
noncomputable def siteE (A : QSpec Q n Out) :
    Fin (A.nc + 2) ↪ Site n (Layout.ULink A.blk) (Fin 226) (Fin 459) where
  toFun y := A.siteOf (A.locEq.symm y).1 (A.locEq.symm y).2
  inj' _ _ h := A.locEq.symm.injective (A.siteOf_injective h)

end QSpec

/-! ### Gadgets of the compiled circuit as placed gadgets -/

section Conv

variable {Q' : Type} [DecidableEq Q'] {α R : Type} (ι : α → Q') (rd : (Q' → F2) → R)

/-- The outcome of a gadget location read from that of its conversion. -/
def convO : (a : QOp α R) → (conv ι rd a).op.O → a.O
  | .prep _, o => o
  | .had _, o => o
  | .cx _ _, o => o
  | .meas _ _, o => o
  | .measX _ _, o => o
  | .pauli _ _, o => o
  | .u1 _ _, o => o
  | .ccx _ _ _, o => o
  | .prepS _ _, o => o

/-- Its inverse. -/
def convI : (a : QOp α R) → a.O → (conv ι rd a).op.O
  | .prep _, o => o
  | .had _, o => o
  | .cx _ _, o => o
  | .meas _ _, o => o
  | .measX _ _, o => o
  | .pauli _ _, o => o
  | .u1 _ _, o => o
  | .ccx _ _ _, o => o
  | .prepS _ _, o => o

theorem convO_eq_iff : ∀ (a : QOp α R) (o : (conv ι rd a).op.O) (o' : a.O),
    convO ι rd a o = o' ↔ o = convI ι rd a o'
  | .prep _, _, _ => Iff.rfl
  | .had _, _, _ => Iff.rfl
  | .cx _ _, _, _ => Iff.rfl
  | .meas _ _, _, _ => Iff.rfl
  | .measX _ _, _, _ => Iff.rfl
  | .pauli _ _, _, _ => Iff.rfl
  | .u1 _ _, _, _ => Iff.rfl
  | .ccx _ _ _, _, _ => Iff.rfl
  | .prepS _ _, _, _ => Iff.rfl

/-- A default outcome. -/
def defO : (a : QOp α R) → a.O
  | .prep _ => (0 : F2)
  | .had _ => ()
  | .cx _ _ => ()
  | .meas _ _ => (0 : F2)
  | .measX _ _ => (0 : F2)
  | .pauli _ _ => ()
  | .u1 _ _ => ()
  | .ccx _ _ _ => ()
  | .prepS _ _ => (0 : F2)

/-- **The measurements of a gadget location write the slot read at their record** through the
lens `rd`. -/
def LensOK (a : QOp α R) : Prop :=
  ∀ x w, (a = .meas x w ∨ a = .measX x w) →
    ∀ m o, rd (Function.update m (ι x) o) = w (rd m) o

variable {ι}

theorem conv_gate [Fintype Q'] [Fintype α] [DecidableEq α] (hι : Function.Injective ι) :
    ∀ (a : QOp α R) (m : Q' → F2) (o : (conv ι rd a).op.O),
      (conv ι rd a).op.gate m o = liftI ι (a.gate (rd m) (convO ι rd a o))
  | .prep x, _, _ => (liftI_place1 hι x _).symm
  | .had x, _, _ => (liftI_place1 hι x _).symm
  | .cx x x', _, _ => (liftI_cxQ hι x x').symm
  | .meas x _, _, _ => (liftI_place1 hι x _).symm
  | .measX x _, _, _ => (liftI_place1 hι x _).symm
  | .pauli x _, _, _ => (liftI_place1 hι x _).symm
  | .u1 x _, _, _ => (liftI_place1 hι x _).symm
  | .ccx x x' c, m, _ => (liftI_ite_cxQ hι x x' (c (rd m))).symm
  | .prepS x _, _, _ => (liftI_place1 hι x _).symm

theorem conv_upd : ∀ (a : QOp α R), LensOK ι rd a → ∀ (m : Q' → F2) (o : (conv ι rd a).op.O),
      rd ((conv ι rd a).op.upd m o) = a.upd (rd m) (convO ι rd a o)
  | .prep _, _, _, _ => rfl
  | .had _, _, _, _ => rfl
  | .cx _ _, _, _, _ => rfl
  | .meas x w, h, m, o => h x w (Or.inl rfl) m o
  | .measX x w, h, m, o => h x w (Or.inr rfl) m o
  | .pauli _ _, _, _, _ => rfl
  | .u1 _ _, _, _, _ => rfl
  | .ccx _ _ _, _, _, _ => rfl
  | .prepS _ _, _, _, _ => rfl

theorem conv_supp [DecidableEq α] (hι : Function.Injective ι) :
    ∀ a : QOp α R, (conv ι rd a).supp = a.supp.map ⟨ι, hι⟩
  | .prep _ => by simp [conv, QK.supp, QK.op, QOp.supp]
  | .had _ => by simp [conv, QK.supp, QK.op, QOp.supp]
  | .cx _ _ => by simp [conv, QK.supp, QK.op, QOp.supp]
  | .meas _ _ => by simp [conv, QK.supp, QK.op, QOp.supp]
  | .measX _ _ => by simp [conv, QK.supp, QK.op, QOp.supp]
  | .pauli _ _ => by simp [conv, QK.supp, QK.op, QOp.supp]
  | .u1 _ _ => by simp [conv, QK.supp, QK.op, QOp.supp]
  | .ccx _ _ _ => by simp [conv, QK.supp, QK.op, QOp.supp]
  | .prepS _ _ => by simp [conv, QK.supp, QK.op, QOp.supp]

variable {rd}

/-- The outcome of a gadget location read from that of a location equal to its conversion. -/
def toO {c : QK Q'} {a : QOp α R} (h : c = conv ι rd a) (o : c.op.O) : a.O :=
  convO ι rd a (cast (by rw [h]) o)

/-- Its inverse. -/
def fromO {c : QK Q'} {a : QOp α R} (h : c = conv ι rd a) (o : a.O) : c.op.O :=
  cast (by rw [h]) (convI ι rd a o)

theorem toO_eq_iff {c : QK Q'} {a : QOp α R} (h : c = conv ι rd a) (o : c.op.O) (o' : a.O) :
    toO h o = o' ↔ o = fromO h o' := by
  subst h
  exact convO_eq_iff ι rd a o o'

theorem toO_gate [Fintype Q'] [Fintype α] [DecidableEq α] (hι : Function.Injective ι)
    {c : QK Q'} {a : QOp α R} (h : c = conv ι rd a) (m : Q' → F2) (o : c.op.O) :
    c.op.gate m o = liftI ι (a.gate (rd m) (toO h o)) := by
  subst h
  exact conv_gate rd hι a m o

theorem toO_upd {c : QK Q'} {a : QOp α R} (h : c = conv ι rd a) (hl : LensOK ι rd a)
    (m : Q' → F2) (o : c.op.O) : rd (c.op.upd m o) = a.upd (rd m) (toO h o) := by
  subst h
  exact conv_upd rd a hl m o

end Conv

open scoped Classical in
/-- **Ideal locations along a relabelling of the outcomes**: if the instruments agree along a
bijection of the labels, an ideal location of one is an ideal location of the other. -/
theorem idealCM_transport {L Rr : Type} [Fintype Rr] [DecidableEq Rr] {G G' : KFam L}
    {K : KFam (L × Rr)} {cl : K.idx → G.idx} (φ : G.idx → G'.idx) (ψ : G'.idx → G.idx)
    (hφ : ∀ o a', φ o = a' ↔ o = ψ a') (hG : ∀ o, G.op o = G'.op (φ o))
    (h : IdealCM G K cl) : IdealCM G' K (φ ∘ cl) := by
  obtain ⟨A, hA, hs⟩ := h
  refine ⟨A, fun k => by rw [hA k, hG]; rfl, fun a' => ?_⟩
  rw [← hs (ψ a')]
  exact Finset.sum_congr (Finset.filter_congr fun k _ => hφ (cl k) a') fun _ _ => rfl

theorem chain_congr {X M : Type} [Fintype X] [DecidableEq X] {f g : ℕ → CKFam X M} {a b N : ℕ}
    (h : ∀ i < N, f (a + i) = g (b + i)) : ∀ m ≤ N, CKFam.chain f a m = CKFam.chain g b m
  | 0, _ => rfl
  | m + 1, hm => by
    rw [CKFam.chain, CKFam.chain, chain_congr h m (by omega), h m (by omega)]

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- The location `t` of the segment of `j` (clamped to the segment). -/
def segLoc (A : QSpec Q n Out) (j : Fin (n + 2)) (t : ℕ) : Fin (A.nc + 2) :=
  A.locEq ⟨j, ⟨min t ((A.kind j).len - 1), by have := QK.len_pos (A.kind j); omega⟩⟩

theorem segLoc_val (A : QSpec Q n Out) {j : Fin (n + 2)} {t : ℕ} (ht : t < (A.kind j).len) :
    (A.segLoc j t).val = A.off j + t := by
  rw [segLoc, locEq_val]
  simp only
  omega

theorem kind_segLoc (A : QSpec Q n Out) {j : Fin (n + 2)} {t : ℕ} (ht : t < (A.kind j).len) :
    A.compile.kind (A.segLoc j t) = segOp (A.kind j) t := by
  rw [segLoc, compile_kind]
  congr 1
  simp only
  omega

end QSpec

/-! ### The measurements of the gadgets write the slots of the measured qubits -/

section Lens

theorem map_eq_meas {α β R : Type} (j : α → β) {a : QOp α R} {x : β} {w : R → F2 → R}
    (h : a.map j = .meas x w ∨ a.map j = .measX x w) :
    ∃ x', (a = .meas x' w ∨ a = .measX x' w) ∧ x = j x' := by
  cases a with
  | meas x' w' =>
    rcases h with h | h
    · cases h
      exact ⟨x', Or.inl rfl, rfl⟩
    · cases h
  | measX x' w' =>
    rcases h with h | h
    · cases h
    · cases h
      exact ⟨x', Or.inr rfl, rfl⟩
  | _ => rcases h with h | h <;> cases h

theorem mapMem_eq_meas {α R R' : Type} {get : R' → R} {set : R' → R → R'} {a : QOp α R} {x : α}
    {w : R' → F2 → R'} (h : a.mapMem get set = .meas x w ∨ a.mapMem get set = .measX x w) :
    ∃ w', (a = .meas x w' ∨ a = .measX x w') ∧ w = fun r o => set r (w' (get r) o) := by
  cases a with
  | meas x' w' =>
    rcases h with h | h
    · cases h
      exact ⟨w', Or.inl rfl, rfl⟩
    · cases h
  | measX x' w' =>
    rcases h with h | h
    · cases h
    · cases h
      exact ⟨w', Or.inr rfl, rfl⟩
  | _ => rcases h with h | h <;> cases h

theorem encOp_not_meas {R : Type} (s : ℕ) (x : Fin 7) (w : R → F2 → R) :
    encOp s ≠ .meas x w ∧ encOp s ≠ .measX x w := by
  unfold encOp
  split <;> exact ⟨nofun, nofun⟩

/-- **The measurements of the verified preparation**: the qubit `sV u` writes the slot
`vSlot u`. -/
theorem vOp_meas (t : ℕ) {x : Fin 3 × Fin 7} {w : R1 → F2 → R1}
    (h : vOp t = .meas x w ∨ vOp t = .measX x w) :
    ∃ u, u < 14 ∧ x = sV u ∧ w = fun r o => Function.update r (vSlot u) o := by
  unfold vOp at h
  split_ifs at h with h1
  · obtain ⟨x', hx', -⟩ := map_eq_meas _ h
    rcases hx' with hx' | hx'
    · exact absurd hx' (encOp_not_meas _ _ _).1
    · exact absurd hx' (encOp_not_meas _ _ _).2
  · unfold vTail at h
    split_ifs at h with h2 h3 h4
    · rcases h with h | h <;> cases h
    · rcases h with h | h <;> cases h
    · rcases h with h | h
      · cases h
        exact ⟨t - 57 - 14, by omega, rfl, rfl⟩
      · cases h
    · rcases h with h | h <;> cases h

/-- **The measurements of the syndrome extraction of the EC gadget**: the qubit `sV u` writes the
slot `vSlot u`. -/
theorem eTail_meas (t : ℕ) {x : Fin 3 × Fin 7} {w : R1 → F2 → R1}
    (h : eTail t = .meas x w ∨ eTail t = .measX x w) :
    ∃ u, u < 14 ∧ x = sV u ∧ w = fun r o => Function.update r (vSlot u) o := by
  rw [eTail] at h
  split_ifs at h with h1 h2 h3 h4 h5
  · rcases h with h | h <;> cases h
  · rcases h with h | h <;> cases h
  · rcases h with h | h <;> cases h
  · rcases h with h | h
    · cases h
    · cases h
      exact ⟨t - 21, by omega, rfl, rfl⟩
  · rcases h with h | h
    · cases h
      exact ⟨t - 21, by omega, rfl, rfl⟩
    · cases h
  · rcases h with h | h <;> cases h

theorem sV_eq (u : ℕ) : sV u = ((vSlot u).1.succ, (vSlot u).2) := by
  unfold sV vSlot
  split_ifs <;> rfl

theorem jV_succ (κ : Fin 2) (c : Fin 2) (i : Fin 7) : jV κ (c.succ, i) = .inr (κ, c, i) := by
  simp [jV, Fin.succ_ne_zero]

theorem ecSlot_inj {c c' : Fin 3} {p p' : Fin 2 × Fin 7} :
    ecSlot c p = ecSlot c' p' ↔ c = c' ∧ p = p' := by
  constructor
  · intro h
    fin_cases c <;> fin_cases c' <;> simp_all [ecSlot, Prod.ext_iff, Fin.succ_inj]
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The records of the EC gadget are not in the slots of the data qubits. -/
theorem ecSlot_ne_dq (c : Fin 3) (p : Fin 2 × Fin 7) (i : Fin 7) : ecSlot c p ≠ dq i := by
  fin_cases c <;> simp [ecSlot, dq, Fin.succ_ne_zero]

/-- The qubits measured by the verified preparation are not in the kept block. -/
theorem sV_fst_ne_zero (u : ℕ) : (sV u).1 ≠ 0 := by
  rw [sV_eq]
  exact Fin.succ_ne_zero _

/-- **The measurements of the EC gadget**: every measured qubit is the slot of its record. -/
theorem ecOp_meas (t : ℕ) {x : MQ} {w : R2 → F2 → R2}
    (h : ecOp t = .meas x w ∨ ecOp t = .measX x w) :
    ∃ c u, x = ecSlot c (vSlot u) ∧
      w = fun (r : R2) o => Function.update r c (Function.update (r c) (vSlot u) o) := by
  rw [ecOp] at h
  split_ifs at h with h1 h2
  · obtain ⟨w', hw', rfl⟩ := mapMem_eq_meas h
    obtain ⟨x', hx', rfl⟩ := map_eq_meas _ hw'
    obtain ⟨u, -, rfl, rfl⟩ := vOp_meas t hx'
    exact ⟨0, u, by rw [sV_eq, jV_succ]; rfl, rfl⟩
  · generalize t - 92 = t' at h
    obtain ⟨w', hw', rfl⟩ := mapMem_eq_meas h
    obtain ⟨x', hx', rfl⟩ := map_eq_meas _ hw'
    obtain ⟨u, -, rfl, rfl⟩ := vOp_meas t' hx'
    exact ⟨1, u, by rw [sV_eq, jV_succ]; rfl, rfl⟩
  · generalize t - 184 = t' at h
    obtain ⟨w', hw', rfl⟩ := mapMem_eq_meas h
    obtain ⟨x', hx', rfl⟩ := map_eq_meas _ hw'
    obtain ⟨u, -, rfl, rfl⟩ := eTail_meas t' hx'
    exact ⟨2, u, by rw [sV_eq]; rfl, rfl⟩

variable {Q : Type} [DecidableEq Q]

theorem ecK_lens (q : Q) (l : ℕ) : LensOK (ιB q) (ecRd q) (ecOp l) := by
  intro x w hx m o
  obtain ⟨c, u, rfl, rfl⟩ := ecOp_meas l hx
  funext c' p
  simp only [ecRd, ιB, Function.update_apply, Prod.mk.injEq, true_and, ecSlot_inj]
  by_cases hc : c' = c
  · subst hc
    simp [Function.update_apply, ecRd]
  · simp [hc, ecRd]

theorem vK_lens (q : Q) (l : ℕ) : LensOK (ιP q) (vRd q) (vOp l) := by
  intro x w hx m o
  obtain ⟨u, -, rfl, rfl⟩ := vOp_meas l hx
  funext p
  simp only [vRd, ιP, Function.update_apply, sV_eq, Prod.mk.injEq, true_and, Sum.inl.injEq,
    Fin.succ_inj]
  by_cases hp : p = vSlot u
  · subst hp
    simp
  · have : ¬ (p.1 = (vSlot u).1 ∧ p.2 = (vSlot u).2) := fun h => hp (Prod.ext h.1 h.2)
    simp [this, hp]

end Lens

/-! ### The EC gadgets and verified preparations of a realization of the compiled circuit -/

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- The positions `l < N` whose location `y l` is in `F'`. -/
def filtF {m : ℕ} (y : ℕ → Fin m) (F' : Finset (Fin m)) (N : ℕ) : Finset ℕ :=
  (range N).filter fun l => y l ∈ F'

section Placed

set_option synthInstance.maxSize 256

variable (A : QSpec Q n Out) {Eb : Type} [Fintype Eb] [DecidableEq Eb]
  {F' : Finset (Fin (A.nc + 2))} (r : A.compile.circuit.LocalRealization A.compile.blk Eb F')

/-- **A stretch of a realization of the compiled circuit as a placed gadget**: the locations
`y 0, …, y (N - 1)` of the compiled circuit are the conversions of the locations of the gadget
`op` placed along `ι` with the memory read through `rd`; the realization, restricted to them, is a
`PlacedReal` with the faults of the stretch. Faulty locations may depend on the whole memory. -/
noncomputable def placedOf {α R : Type} [Fintype α] [DecidableEq α] (op : ℕ → QOp α R) (N : ℕ)
    {ι : α → Q × MQ} (hι : Function.Injective ι) (rd : (Q × MQ → F2) → R)
    (y : ℕ → Fin (A.nc + 2)) (hk : ∀ l < N, A.compile.kind (y (0 + l)) = conv ι rd (op l))
    (hl : ∀ l < N, LensOK ι rd (op l)) :
    PlacedReal op N hι r.Mr Eb (filtF y F' N) where
  rd mr := rd (r.proj mr)
  f l := r.loc (y l)
  a0 := 0
  outc l mr k := if hl' : l < N then toO (hk l hl') (r.outc (y (0 + l)) mr k) else defO (op l)
  rd_nxt l hl' mr k := by
    simp only [hl', ↓reduceDIte]
    rw [r.proj_nxt]
    exact toO_upd (hk l hl') (hl l hl') _ _
  loc_local l hl' mr k := by
    have h := r.loc_local (y (0 + l)) mr k
    have he : A.compile.blk (y (0 + l)) = (op l).supp.map ⟨ι, hι⟩ := by
      change (A.compile.kind (y (0 + l))).supp = _
      rw [hk l hl', conv_supp rd hι]
    rwa [he] at h
  loc_ideal l hl' hF mr := by
    have hy : y (0 + l) ∉ F' := by
      rw [Nat.zero_add]
      simp only [filtF, mem_filter, mem_range, not_and] at hF
      exact hF hl'
    simp only [hl', ↓reduceDIte]
    exact idealCM_transport (G := A.compile.circuit.gateK (y (0 + l)) (r.proj mr))
      (G' := liftK ι ((op l).gateK (rd (r.proj mr))))
      (toO (hk l hl')) (fromO (hk l hl')) (toO_eq_iff (hk l hl'))
      (fun o => toO_gate hι (hk l hl') (r.proj mr) o) (r.loc_ideal _ hy mr)

/-- **The placed gadget is the stretch of the realization** starting at the location `a0`. -/
theorem placedOf_gad {α R : Type} [Fintype α] [DecidableEq α] (op : ℕ → QOp α R) (N : ℕ)
    {ι : α → Q × MQ} (hι : Function.Injective ι) (rd : (Q × MQ → F2) → R)
    (y : ℕ → Fin (A.nc + 2)) (hk : ∀ l < N, A.compile.kind (y (0 + l)) = conv ι rd (op l))
    (hl : ∀ l < N, LensOK ι rd (op l)) (a0 : ℕ) (hy : ∀ l < N, (y l).val = a0 + l) :
    (A.placedOf r op N hι rd y hk hl).gad = CKFam.chain r.toRealization.locN a0 N := by
  refine chain_congr (fun i hi => ?_) N le_rfl
  change r.loc (y (0 + i)) = r.toRealization.locN (a0 + i)
  have h1 : a0 + i < A.nc + 2 := by rw [← hy i hi]; exact (y i).isLt
  simp only [CMCircuit.Realization.locN, h1, ↓reduceDIte, Nat.zero_add]
  exact congrArg r.loc (Fin.ext (hy i hi))

/-- The faulty locations among the locations `s0, …, s0 + N - 1` of the segment of `j`. -/
def stretchFaults (F' : Finset (Fin (A.nc + 2))) (j : Fin (n + 2)) (s0 N : ℕ) : Finset ℕ :=
  filtF (fun l => A.segLoc j (s0 + l)) F' N

/-- **Theorem 12.5 inside every realization of the compiled circuit**: if the locations
`s0, …, s0 + 225` of the segment of `j` are the EC gadget of the block `q`, every Kraus operator of
that stretch of a realization with block-local faults (any environment per qubit, faults
depending on the whole memory) satisfies the ECRP and ECCP of the Steane code, the rest of the
register and all environments in the syndrome register, with as many faults as faulty locations
in the stretch. -/
theorem ec_isECb {κ : Type} [Fintype κ] [DecidableEq κ] {Fr : Steane713.code.Frame (Fin 1) κ}
    {z : Fr.toLogicalFrame.ZeroState} (hMin : Fr.IsMinWeight) (j : Fin (n + 2)) (q : Q)
    (s0 : ℕ) (hlen : s0 + 226 ≤ (A.kind j).len)
    (hstr : ∀ l < 226, segOp (A.kind j) (s0 + l) = ecK q l)
    (e₀ : EME ((Compl (ιB q) → F2) × (Q × MQ → Eb))) (mr : r.Mr)
    (p : ((CKFam.chain r.toRealization.locN (A.off j + s0) 226).fam mr).idx) :
    ((Stab.blockCode Fr z).envExt (EME ((Compl (ιB q) → F2) × (Q × MQ → Eb))) e₀).IsECb 1
      (blkOpM ((((CKFam.chain r.toRealization.locN (A.off j + s0) 226).fam mr).op p).submatrix
        (regE (ιB_injective q) Eb) (regE (ιB_injective q) Eb)))
        (A.stretchFaults F' j s0 226).card := by
  have hk : ∀ l < 226, A.compile.kind ((fun l => A.segLoc j (s0 + l)) (0 + l)) =
      conv (ιB q) (ecRd q) (ecOp l) := fun l hl => by
    have h1 : s0 + (0 + l) < (A.kind j).len := by omega
    have h2 : segOp (A.kind j) (s0 + (0 + l)) = segOp (A.kind j) (s0 + l) := by rw [Nat.zero_add]
    exact (kind_segLoc A h1).trans (h2.trans (hstr l hl))
  have hP := A.placedOf_gad r ecOp 226 (ιB_injective q) (ecRd q)
    (fun l => A.segLoc j (s0 + l)) hk
    (fun l _ => ecK_lens q l) (A.off j + s0) fun l hl => by
      rw [segLoc_val A (by omega)]
      omega
  have key : ∀ (K : CKFam ((Q × MQ → F2) × (Q × MQ → Eb)) r.Mr)
      (_ : (A.placedOf r ecOp 226 (ιB_injective q) (ecRd q) (fun l => A.segLoc j (s0 + l)) hk
        (fun l _ => ecK_lens q l)).gad = K)
      (p : (K.fam mr).idx),
      ((Stab.blockCode Fr z).envExt (EME ((Compl (ιB q) → F2) × (Q × MQ → Eb))) e₀).IsECb 1
        (blkOpM (((K.fam mr).op p).submatrix (regE (ιB_injective q) Eb)
          (regE (ιB_injective q) Eb))) (A.stretchFaults F' j s0 226).card := by
    rintro K rfl p
    exact cmFtGad_isECb_placed hMin e₀ _ mr p
  exact key _ hP p

/-- **The verified preparation inside every realization of the compiled circuit**: if the
locations `s0, …, s0 + 91` of the segment of `j` are the verified preparation of the data block
of `q`, and at most one of them is faulty, every Kraus operator of that stretch, sliced between
configurations of the copies, the rest of the register and the environments, is an operator on
the data block whose columns are single-qubit errors on `|0̄⟩`; without fault, multiples of
`|0̄⟩` (`cmVer_mem_placed`). -/
theorem v_mem (j : Fin (n + 2)) (q : Q) (s0 : ℕ) (hlen : s0 + 92 ≤ (A.kind j).len)
    (hstr : ∀ l < 92, segOp (A.kind j) (s0 + l) = vK q l)
    (hF : (A.stretchFaults F' j s0 92).card ≤ 1) (mr : r.Mr)
    (p : ((CKFam.chain r.toRealization.locN (A.off j + s0) 92).fam mr).idx)
    (u u' : (Compl (ιP q) → F2) × (Q × MQ → Eb)) (b c b' c' : Fin 7 → F2) :
    vsl b c b' c' (esl u u' ((((CKFam.chain r.toRealization.locN (A.off j + s0) 92).fam mr).op
        p).submatrix (regE (ιP_injective q) Eb) (regE (ιP_injective q) Eb))) ∈ colSub sxV1 ∧
      ((∀ m < 92, m ∉ A.stretchFaults F' j s0 92) →
        vsl b c b' c' (esl u u' ((((CKFam.chain r.toRealization.locN (A.off j + s0) 92).fam
          mr).op p).submatrix (regE (ιP_injective q) Eb) (regE (ιP_injective q) Eb))) ∈
          colSub (Submodule.span ℂ {sxInd})) := by
  have hk : ∀ l < 92, A.compile.kind ((fun l => A.segLoc j (s0 + l)) (0 + l)) =
      conv (ιP q) (vRd q) (vOp l) := fun l hl => by
    have h1 : s0 + (0 + l) < (A.kind j).len := by omega
    have h2 : segOp (A.kind j) (s0 + (0 + l)) = segOp (A.kind j) (s0 + l) := by rw [Nat.zero_add]
    exact (kind_segLoc A h1).trans (h2.trans (hstr l hl))
  have hP := A.placedOf_gad r vOp 92 (ιP_injective q) (vRd q)
    (fun l => A.segLoc j (s0 + l)) hk
    (fun l _ => vK_lens q l) (A.off j + s0) fun l hl => by
      rw [segLoc_val A (by omega)]
      omega
  have key : ∀ (K : CKFam ((Q × MQ → F2) × (Q × MQ → Eb)) r.Mr)
      (_ : (A.placedOf r vOp 92 (ιP_injective q) (vRd q) (fun l => A.segLoc j (s0 + l)) hk
        (fun l _ => vK_lens q l)).gad = K)
      (p : (K.fam mr).idx),
      vsl b c b' c' (esl u u' (((K.fam mr).op p).submatrix (regE (ιP_injective q) Eb)
        (regE (ιP_injective q) Eb))) ∈ colSub sxV1 ∧
      ((∀ m < 92, m ∉ A.stretchFaults F' j s0 92) →
        vsl b c b' c' (esl u u' (((K.fam mr).op p).submatrix (regE (ιP_injective q) Eb)
          (regE (ιP_injective q) Eb))) ∈ colSub (Submodule.span ℂ {sxInd})) := by
    rintro K rfl p
    exact cmVer_mem_placed (A.placedOf r vOp 92 (ιP_injective q) (vRd q)
      (fun l => A.segLoc j (s0 + l)) hk (fun l _ => vK_lens q l))
      (F := filtF (fun l => A.segLoc j (s0 + l)) F' 92) hF mr p u u' b c b' c'
  exact key _ hP p

end Placed

end QSpec

/-! ### The EC stretches and verified preparations of every segment -/

section Stretches

variable {Q : Type}

theorem segOp_prep_v (q : Q) {l : ℕ} (hl : l < 92) : segOp (.prep q) (0 + l) = vK q l := by
  rw [segOp_prep, segPrep, ite_eq_left (by omega), Nat.zero_add]

theorem segMeas_v (mk : Q × MQ → QK (Q × MQ)) (q : Q) {l : ℕ} (hl : l < 92) :
    segMeas mk q (7 + l) = vK q l := by
  rw [segMeas, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- **Every segment ends with the EC gadget of each of its output blocks**: the positions of the
EC gadgets, `ecStarts`, and the verified preparations, `vStarts`. -/
def ecStarts : QK Q → List (Q × ℕ)
  | .prep q => [(q, 92)]
  | .had q => [(q, 7)]
  | .cx q q' => [(q, 7), (q', 233)]
  | .measZ q => [(q, 106)]
  | .measX q => [(q, 106)]
  | .pauli q _ => [(q, 7)]
  | .u1 q _ => [(q, 7)]
  | .ccx q q' _ => [(q, 7), (q', 233)]
  | .raw q _ => [(q, 21)]

/-- The positions of the verified preparations of a segment. -/
def vStarts : QK Q → List (Q × ℕ)
  | .prep q => [(q, 0)]
  | .measZ q => [(q, 7)]
  | .measX q => [(q, 7)]
  | _ => []

theorem ecStarts_eq (a : QK Q) :
    ecStarts a = (a.shape.b1, gLen a) :: a.shape.b2.toList.map fun q' => (q', gLen a + 226) := by
  cases a
  all_goals rfl

theorem ecPos_of_mem_ecStarts {a : QK Q} {x : Q × ℕ} (hx : x ∈ ecStarts a) (l : ℕ)
    (hl : l < 226) : ecPos a (x.2 + l) = some (x.1, ⟨l, hl⟩) := by
  rw [ecPos_eq_some_iff]
  rw [ecStarts_eq, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hx
    exact Or.inr ⟨Option.mem_toList.1 hq', rfl⟩

theorem ecStarts_spec : ∀ (a : QK Q) (x : Q × ℕ), x ∈ ecStarts a →
    x.2 + 226 ≤ a.len ∧ ∀ l < 226, segOp a (x.2 + l) = ecK x.1 l := fun a x hx => by
  refine ⟨by_contra fun hc => ?_, fun l hl => segOp_of_ecPos (ecPos_of_mem_ecStarts hx l hl)⟩
  have h := (ecPos_eq_none_iff a (x.2 + 225)).2 (Or.inr (by omega))
  rw [ecPos_of_mem_ecStarts hx 225 (by norm_num)] at h
  cases h

theorem vStarts_spec : ∀ (a : QK Q) (x : Q × ℕ), x ∈ vStarts a →
    x.2 + 92 ≤ a.len ∧ ∀ l < 92, segOp a (x.2 + l) = vK x.1 l
  | .prep q, x, hx => by
    simp only [vStarts, List.mem_singleton] at hx
    subst hx
    exact ⟨by simp [QK.len], fun l hl => segOp_prep_v q hl⟩
  | .measZ q, x, hx => by
    simp only [vStarts, List.mem_singleton] at hx
    subst hx
    exact ⟨by simp [QK.len], fun l hl => by rw [segOp_measZ]; exact segMeas_v _ q hl⟩
  | .measX q, x, hx => by
    simp only [vStarts, List.mem_singleton] at hx
    subst hx
    exact ⟨by simp [QK.len], fun l hl => by rw [segOp_measX]; exact segMeas_v _ q hl⟩
  | .had _, _, hx => by simp [vStarts] at hx
  | .cx _ _, _, hx => by simp [vStarts] at hx
  | .pauli _ _, _, hx => by simp [vStarts] at hx
  | .u1 _ _, _, hx => by simp [vStarts] at hx
  | .ccx _ _ _, _, hx => by simp [vStarts] at hx
  | .raw _ _, _, hx => by simp [vStarts] at hx

end Stretches

/-! ### Non-vacuity -/

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

theorem stretchFaults_empty (A : QSpec Q n Out) (j : Fin (n + 2)) (s0 N : ℕ) :
    A.stretchFaults ∅ j s0 N = ∅ := by
  simp [stretchFaults, filtF]

set_option synthInstance.maxSize 256 in
/-- **Non-vacuity of `ec_isECb`**: every compiled circuit has fault-free realizations with
block-local faults (any environment per qubit), and in them every EC stretch of every segment
satisfies the ECRP and ECCP of the Steane code without fault. -/
theorem ec_isECb_trivial (A : QSpec Q n Out) (Eb : Type) [Fintype Eb] [DecidableEq Eb]
    (e0 : Q × MQ → Eb) (j : Fin (n + 2)) {x : Q × ℕ} (hx : x ∈ ecStarts (A.kind j))
    (e₀ : EME ((Compl (ιB x.1) → F2) × (Q × MQ → Eb)))
    (mr : (CMCircuit.trivialLocalRealization A.compile.gateLocal Eb e0).Mr)
    (p : ((CKFam.chain (CMCircuit.trivialLocalRealization A.compile.gateLocal Eb
      e0).toRealization.locN (A.off j + x.2) 226).fam mr).idx) :
    ((Stab.blockCode DepthOne.sFrame DepthOne.sZero).envExt
      (EME ((Compl (ιB x.1) → F2) × (Q × MQ → Eb))) e₀).IsECb 1
      (blkOpM ((((CKFam.chain (CMCircuit.trivialLocalRealization A.compile.gateLocal Eb
        e0).toRealization.locN (A.off j + x.2) 226).fam mr).op p).submatrix
        (regE (ιB_injective x.1) Eb) (regE (ιB_injective x.1) Eb))) 0 := by
  have h := A.ec_isECb (CMCircuit.trivialLocalRealization A.compile.gateLocal Eb e0)
    (z := DepthOne.sZero) DepthOne.sFrame_isMinWeight j x.1 x.2 (ecStarts_spec _ x hx).1
    (ecStarts_spec _ x hx).2
    e₀ mr p
  rwa [stretchFaults_empty, card_empty] at h

end QSpec

/-! ### An instance: a measurement controlling a Pauli -/

/-- **A measurement-controlled `X`**: prepare the qubit `0`, apply `H`, measure it in the `Z`
basis, and apply `X` to the qubit `1` when the outcome is `1`; the readout is the final value of
the qubit `1` (a uniformly random bit, equal to the recorded outcome). -/
noncomputable def feedQ : QSpec (Fin 2) 2 F2 where
  kind := ![.prep 0, .had 0, .measZ 0, .pauli 1 fun m => (m 0, 0)]
  valid j := by
    fin_cases j
    · exact QK.valid_prep _
    · exact QK.valid_had _
    · exact QK.valid_measZ _
    · exact QK.valid_pauli _ _
  input := Pi.single 0 1
  input_norm := by simp [dotProduct, Pi.single_apply]
  read _ x := x 1

theorem feedQ_noRaw : feedQ.NoRaw := by
  intro j
  fin_cases j <;> rfl

/-! ### The tower -/

/-- The qubits of the level `k`. -/
def towerQ (Q : Type) : ℕ → Type
  | 0 => Q
  | k + 1 => towerQ Q k × MQ

instance towerQ.instFintype (Q : Type) [Fintype Q] : ∀ k, Fintype (towerQ Q k)
  | 0 => inferInstanceAs (Fintype Q)
  | k + 1 =>
    letI := towerQ.instFintype Q k
    inferInstanceAs (Fintype (towerQ Q k × MQ))

instance towerQ.instDecidableEq (Q : Type) [DecidableEq Q] : ∀ k, DecidableEq (towerQ Q k)
  | 0 => inferInstanceAs (DecidableEq Q)
  | k + 1 =>
    letI := towerQ.instDecidableEq Q k
    inferInstanceAs (DecidableEq (towerQ Q k × MQ))

/-- **The tower**: the circuit compiled `k` times, with its number of locations. Every level is a
circuit of the family (closure under compilation). -/
noncomputable def towerSpec {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}
    (A : QSpec Q n Out) : ∀ k, (N : ℕ) × QSpec (towerQ Q k) N Out
  | 0 => ⟨n, A⟩
  | k + 1 => ⟨_, (towerSpec A k).2.compile⟩

/-- **Compilation preserves the absence of raw preparations.** -/
theorem QSpec.noRaw_compile {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}
    {A : QSpec Q n Out} (h : A.NoRaw) : A.compile.NoRaw :=
  fun _ => segOp_isRaw _ (h _) _

/-- **Every level of the tower of a circuit without raw preparations has none.** -/
theorem towerSpec_noRaw {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}
    {A : QSpec Q n Out} (h : A.NoRaw) : ∀ k, (towerSpec A k).2.NoRaw
  | 0 => h
  | k + 1 => QSpec.noRaw_compile (towerSpec_noRaw h k)

/-- **The tower of the instance**: the circuit compiled `k` times, every level a circuit of the
family with its EC gadgets and verified preparations in the memory model. -/
noncomputable def feedTower (k : ℕ) : (N : ℕ) × QSpec (towerQ (Fin 2) k) N F2 :=
  towerSpec feedQ k

end MemTower

end HilbertMB
