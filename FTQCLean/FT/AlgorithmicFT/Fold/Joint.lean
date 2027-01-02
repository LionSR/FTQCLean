/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.CNOT.Born

/-!
# Joint-frame transversal Clifford circuits on fold-symmetric CSS codes

Zhou et al., arXiv:2406.17653v2, Definition of the transversal realization and of the
surface-code realization: the logical Clifford gates of a transversal circuit are transversal
`CNOT`s between blocks, and, on the surface code, fold-transversal `H` (transversal `H` followed by
the reflection `σ` of the patch) and fold-transversal `S` (`S` and `CZ` on the reflection orbits
`{q, σ q}`). The fold gates mix the `X` and `Z` Pauli sectors, so the decoding problem of such a
circuit is not block diagonal with two sector problems as for transversal `CNOT` circuits
(`FT/AlgorithmicFT/CNOT/Born.lean`).

## The fold coordinates

Let the code have `Z` checks given by the rows of `H` and `X` checks given by the rows of `H`
composed with an involution `σ` of the qubits: the code is **fold-symmetric** (for the unrotated
surface code, `H` the `Z` check matrix and `σ` the reflection; `AFT.hgpFold`). A Pauli frame
`(x_b, z_b)` on the blocks `b` is written as the matrix `V` on the **virtual blocks** `(b, false)`
and `(b, true)` with `V (b, false) = x_b` and `V (b, true) = z_b ∘ σ` (`AFT.foldSymp`). In these
coordinates both kinds of checks are the rows of `H`: the `Z` checks see `x_b` through `H`, and
the `X` check `H j ∘ σ` sees `z_b` as `H j · (z_b ∘ σ)`. Transversal `CNOT`, fold `H` and fold `S`
act on `V` by block matrices on the virtual blocks, the same at every qubit position:

* `CNOT` from `c` to `t`: `V (t, false) += V (c, false)` and `V (c, true) += V (t, true)`;
* fold `H` on `b`: exchange of `V (b, false)` and `V (b, true)`;
* fold `S` on `b`: `V (b, true) += V (b, false)` (`x ↦ x`, `z ↦ z + x ∘ σ`).

So the whole circuit is **one** Pauli sector on twice as many blocks (`AFT.JointCircuit.sector`),
an `AFT.SectorCircuit` whose layers are those block matrices. Its transversal distance property
(`AFT.SectorCircuit.dist_spread`) is the joint distance property of the circuit.

## Main definitions

* `AFT.JointCircuit`: a non-adaptive circuit of transversal layers on `B` blocks of a
  fold-symmetric CSS code, each layer a list of Clifford gates together with the block matrix by
  which it acts on the fold coordinates (`JointCircuit.hlay`).
* `AFT.JointCircuit.ops`: the circuit as a labelled stabilizer circuit, with the noise model of
  `AFT.CNOTCircuit.ops` (single-qubit `X` and `Z` faults at every time step, readout errors on a
  pivot qubit of every check).
* `AFT.JointCircuit.detP`, `AFT.JointCircuit.outP`: the detectors and outputs of the virtual
  sector, read on the record.

## Main results

* `AFT.JointCircuit.lflip_ops`: the record flips of a fault configuration are those of the virtual
  sector.
* `AFT.JointCircuit.isLogical_sector`: a logical fault configuration of the record model derived
  from the Born rule is logical in the virtual sector.
* `AFT.JointCircuit.dist_spread`: **the joint transversal distance property** `d ≤ 1 · |f|`;
  `AFT.JointCircuit.dist_spread_two`: the printed form `d ≤ 2 · |f|` (`t = 2`).
* `AFT.JointCircuit.degree_le`: adjacency degree at most `(r + a) · max c (a + 1)`.
* `AFT.JointCircuit.tvDist_born_le`: SI Theorem 10 in Born-rule total-variation form, given that
  the detectors are deterministic (`AFT.JointCircuit.DetOK`, proved in
  `FT/AlgorithmicFT/Fold/JointDet.lean`).

**Scope restriction (noise model, fold-symmetric codes):** the faults are single-qubit `X` and `Z`
errors between the layers and readout errors on a pivot qubit; faults inside a layer and of the
syndrome-extraction circuit are not modelled. The code must be fold-symmetric (`X` checks are the
`Z` checks composed with `σ`, `X̄ = Z̄ ∘ σ`). Documented in
`docs/paper-gaps/zhou24_aft_frame_model.tex`.
-/

open Matrix Pauli Finset
open ComposableFT (tvDist)

namespace AFT

/-- **The fold coordinates of a Pauli frame** (module docstring): the symplectic vector whose `X`
part on block `b` is `V (b, false)` and whose `Z` part on block `b` is `V (b, true) ∘ σ`. -/
def foldSymp {B : ℕ} {ι : Type*} (σ : ι ≃ ι) (V : Matrix (Fin B × Bool) ι F2) :
    Symp (Fin B × ι) F2 :=
  blockSymp (Matrix.of fun b q => V (b, false) q) (Matrix.of fun b q => V (b, true) (σ q))

/-- **A joint-frame transversal circuit** (Zhou et al., arXiv:2406.17653v2, transversal
realization with fold-transversal gates): `T` layers of Clifford gates on `B` blocks of a
fold-symmetric CSS code with `Z` checks `H`, `X` checks `H j ∘ σ`, logical representatives `Z̄_ℓ =
zLog ℓ` and `X̄_ℓ = zLog ℓ ∘ σ`. Each layer acts on the fold coordinates by the block matrix
`lay n`. -/
structure JointCircuit (B : ℕ) (ι κ Lg : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The `Z` check matrix; the `X` checks are its rows composed with `σ`. -/
  H : Matrix κ ι F2
  /-- The fold involution of the qubits of a block. -/
  σ : ι ≃ ι
  /-- `σ` is an involution. -/
  hσ : ∀ q, σ (σ q) = q
  /-- The logical `Z̄` representatives; the `X̄` representatives are `zLog ℓ ∘ σ`. -/
  zLog : Matrix Lg ι F2
  /-- A pivot qubit of every check, for its readout error. -/
  piv : κ → ι
  /-- The pivot lies in the support of the check. -/
  hpiv : ∀ j, H j (piv j) = 1
  /-- The number of layers; there are `T + 1` rounds of syndrome extraction. -/
  T : ℕ
  /-- The gates of layer `n`. -/
  gates : Fin T → List (CliffordGate (Fin B × ι))
  /-- The block matrix by which layer `n` acts on the fold coordinates. -/
  lay : Fin T → Matrix (Fin B × Bool) (Fin B × Bool) F2
  /-- The gates of layer `n` act on the fold coordinates by `lay n`. -/
  hlay : ∀ n V, (CliffordCircuit.apply (gates n) (ofSymp (foldSymp σ V))).toSymp =
    foldSymp σ (lay n * V)
  /-- The blocks initialized in `|+⟩` (the others in `|0⟩`). -/
  plusBlk : Fin B → Bool
  /-- The blocks measured at the end in the `X` basis (the others in the `Z` basis). -/
  xMeasBlk : Fin B → Bool

namespace JointCircuit

variable {B : ℕ} {ι κ Lg : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (C : JointCircuit B ι κ Lg)

/-- **The virtual sector of the circuit** (module docstring): one Pauli sector on the virtual
blocks `(b, false)` (the `X` errors of block `b`) and `(b, true)` (the `Z` errors of block `b`,
composed with `σ`), with check `H` and logical `zLog`. The frame blocks are the `X` parts of the
`|+⟩` blocks and the `Z` parts of the `|0⟩` blocks; the measured blocks are the `X` parts of the
`Z`-measured blocks and the `Z` parts of the `X`-measured blocks. -/
abbrev sector : SectorCircuit (Fin B × Bool) ι κ Lg where
  T := C.T
  layer := C.lay
  check := C.H
  logical := C.zLog
  frameBlk v := if v.2 then !C.plusBlk v.1 else C.plusBlk v.1
  measBlk v := if v.2 then C.xMeasBlk v.1 else !C.xMeasBlk v.1

omit [Fintype κ] [DecidableEq κ] in
@[simp] theorem sector_T : C.sector.T = C.T := rfl
omit [Fintype κ] [DecidableEq κ] in
@[simp] theorem sector_check : C.sector.check = C.H := rfl
omit [Fintype κ] [DecidableEq κ] in
@[simp] theorem sector_logical : C.sector.logical = C.zLog := rfl
omit [Fintype κ] [DecidableEq κ] in
@[simp] theorem sector_frameBlk_false (b : Fin B) : C.sector.frameBlk (b, false) = C.plusBlk b :=
  rfl
omit [Fintype κ] [DecidableEq κ] in
@[simp] theorem sector_frameBlk_true (b : Fin B) : C.sector.frameBlk (b, true) = !C.plusBlk b :=
  rfl
omit [Fintype κ] [DecidableEq κ] in
@[simp] theorem sector_measBlk_false (b : Fin B) :
    C.sector.measBlk (b, false) = !C.xMeasBlk b := rfl
omit [Fintype κ] [DecidableEq κ] in
@[simp] theorem sector_measBlk_true (b : Fin B) : C.sector.measBlk (b, true) = C.xMeasBlk b :=
  rfl

/-- The fault mechanisms: those of the virtual sector. -/
abbrev Mech := C.sector.Mech

/-- Decidable equality of the fault mechanisms of the virtual sector circuit. (2406.17653 SI §B) -/
instance instDecidableEqMech : DecidableEq C.Mech :=
  inferInstanceAs (DecidableEq C.sector.Mech)

/-- The measurement labels: the check outcomes of rounds `0, …, T` (indexed as in the virtual
sector: `(n, (b, false), j)` the `Z` check `j` of block `b`, `(n, (b, true), j)` its `X` check
`j`), and the final single-qubit outcomes. -/
abbrev Lbl := (Fin (C.T + 1) × (Fin B × Bool) × κ) ⊕ (Fin B × ι)

/-- The labelled operations of the circuit. -/
abbrev JOp := LOp (Fin B × ι) C.Mech C.Lbl

/-- The fault slot `n`: an `X` error on every qubit `(b, q)` and a `Z` error on every qubit
`(b, σ q)`, the latter the virtual data fault at `((b, true), q)`. -/
noncomputable def slot (n : ℕ) : List C.JOp :=
  if h : n < C.T + 2 then
    LOp.faults (univ : Finset (Fin B × ι)).toList
        (fun p => (Sum.inl (⟨n, h⟩, (p.1, false), p.2), GenPauli.X p)) ++
      LOp.faults (univ : Finset (Fin B × ι)).toList
        (fun p => (Sum.inl (⟨n, h⟩, (p.1, true), p.2), GenPauli.Z (p.1, C.σ p.2)))
  else []

/-- The `Z` check `j` of block `b`. -/
def zCheck (b : Fin B) (j : κ) : Pauli (Fin B × ι) :=
  GenPauli.ofZ (blockVec b (C.H j))

/-- The `X` check `j` of block `b`: the row `j` of `H` composed with `σ`. -/
def xCheck (b : Fin B) (j : κ) : Pauli (Fin B × ι) :=
  GenPauli.ofX (blockVec b (C.H j ∘ C.σ))

/-- The `Z`-check measurements of round `n`, each between two copies of its readout fault. -/
noncomputable def zRound (n : ℕ) : List C.JOp :=
  if h : n < C.T + 1 then
    LOp.trips (univ : Finset (Fin B × κ)).toList fun a =>
      (Sum.inl (⟨n, h⟩, (a.1, false), a.2), C.zCheck a.1 a.2,
        Sum.inr (⟨n, h⟩, (a.1, false), a.2), GenPauli.X (a.1, C.piv a.2))
  else []

/-- The `X`-check measurements of round `n`, each between two copies of its readout fault. -/
noncomputable def xRound (n : ℕ) : List C.JOp :=
  if h : n < C.T + 1 then
    LOp.trips (univ : Finset (Fin B × κ)).toList fun a =>
      (Sum.inl (⟨n, h⟩, (a.1, true), a.2), C.xCheck a.1 a.2,
        Sum.inr (⟨n, h⟩, (a.1, true), a.2), GenPauli.Z (a.1, C.σ (C.piv a.2)))
  else []

/-- The gates of layer `n`. -/
noncomputable def layerOps (n : ℕ) : List C.JOp :=
  if h : n < C.T then LOp.gates (C.gates ⟨n, h⟩) else []

/-- Time step `n`: faults, `Z` checks, `X` checks, layer. -/
noncomputable def stage (n : ℕ) : List C.JOp :=
  C.slot n ++ C.zRound n ++ C.xRound n ++ C.layerOps n

/-- The time steps `a, …, a + k - 1`. -/
noncomputable def stages (a k : ℕ) : List C.JOp :=
  (List.range' a k).flatMap C.stage

/-- The preparation: Hadamards on the qubits of the `|+⟩` blocks. -/
noncomputable def prep : List C.JOp :=
  LOp.gates (LOp.hadGates ((univ : Finset (Fin B × ι)).filter fun p => C.plusBlk p.1).toList)

/-- The final single-qubit measurements, in the `X` basis on the `X`-measured blocks. -/
noncomputable def final : List C.JOp :=
  LOp.meass (univ : Finset (Fin B × ι)).toList fun p =>
    (Sum.inr p, if C.xMeasBlk p.1 then GenPauli.X p else GenPauli.Z p)

/-- **The joint-frame circuit as a labelled stabilizer circuit** (Zhou et al., arXiv:2406.17653v2,
transversal realization, one syndrome round per gate layer): all qubits start in `|0⟩`, the
`|+⟩` blocks get Hadamards, then `T + 1` time steps of faults, `Z` checks, `X` checks and a layer,
then a fault slot and the final transversal measurements. -/
noncomputable def ops : List C.JOp :=
  C.prep ++ C.stages 0 (C.T + 1) ++ C.slot (C.T + 1) ++ C.final

/-! ### Forward propagation -/

omit [Fintype κ] [DecidableEq κ] in
/-- Fold coordinates are additive. (2406.17653 SI §B) -/
theorem foldSymp_add (V W : Matrix (Fin B × Bool) ι F2) :
    foldSymp C.σ (V + W) = foldSymp C.σ V + foldSymp C.σ W := by
  funext i; rcases i with p | p <;> rfl

omit [Fintype κ] [DecidableEq κ] in
/-- Fold coordinates of the zero matrix are zero. (2406.17653 SI §B) -/
theorem foldSymp_zero : foldSymp C.σ (0 : Matrix (Fin B × Bool) ι F2) = 0 := by
  funext i; rcases i with p | p <;> rfl

omit [Fintype κ] [DecidableEq κ] in
/-- The data error inserted at a slot before the end is the sector's data error. (2406.17653 SI
§B) -/
theorem dataErr_of_lt (e : C.Mech → F2) {n : ℕ} (h : n < C.T + 2) (v : Fin B × Bool) (q : ι) :
    C.sector.dataErr e n v q = e (Sum.inl (⟨n, h⟩, v, q)) :=
  dite_eq_left h

omit [Fintype κ] [DecidableEq κ] in
/-- No data error is inserted at a slot past the last one. (2406.17653 SI §B) -/
theorem dataErr_of_not_lt (e : C.Mech → F2) {n : ℕ} (h : ¬ n < C.T + 2) :
    C.sector.dataErr e n = 0 := by
  funext v q
  exact dite_eq_right h

omit [Fintype κ] [DecidableEq κ] in
/-- Forward propagation through a fault slot adds the slot's data error in fold coordinates.
(2406.17653 SI §B) -/
theorem fwdS_slot (e : C.Mech → F2) (n : ℕ) (V : Matrix (Fin B × Bool) ι F2) :
    LOp.fwdS e (C.slot n) (foldSymp C.σ V) = foldSymp C.σ (V + C.sector.dataErr e n) := by
  unfold slot
  split_ifs with h
  · rw [LOp.fwdS_append, LOp.fwdS_faults, LOp.fwdS_faults]
    simp only [Finset.sum_map_toList]
    funext i
    rcases i with ⟨b, q⟩ | ⟨b, q⟩
    · simp [foldSymp, blockSymp, GenPauli.toSymp, Finset.sum_apply, Pi.single_apply,
        C.dataErr_of_lt e h]
    · simp only [foldSymp, blockSymp, GenPauli.toSymp, Finset.sum_apply, Pi.add_apply,
        Matrix.of_apply, Matrix.add_apply, C.dataErr_of_lt e h]
      simp only [Symp.mk_inr, GenPauli.X_x, GenPauli.X_z, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, mul_zero, sum_const_zero, add_zero, GenPauli.Z_x,
        GenPauli.Z_z, Pi.single_apply, Prod.mk.injEq, mul_ite, mul_one, add_right_inj]
      rw [Finset.sum_eq_single (b, C.σ q)]
      · simp [C.hσ]
      · rintro ⟨b', q'⟩ - hne
        rw [ite_eq_right]
        rintro ⟨rfl, rfl⟩
        exact hne (by rw [C.hσ])
      · simp
  · rw [C.dataErr_of_not_lt e h, add_zero]
    rfl

omit [Fintype κ] in
/-- A fault slot contains no measurement, so it flips no label. (2406.17653 SI §B) -/
theorem lflip_slot (e : C.Mech → F2) (n : ℕ) (s : Symp (Fin B × ι) F2) :
    LOp.lflip e (C.slot n) s = 0 := by
  unfold slot
  split_ifs
  · rw [LOp.lflip_append, LOp.lflip_faults, LOp.lflip_faults, add_zero]
  · rfl

/-- The record flips of the check rounds `n` on the frame `V`. -/
def roundFlip (e : C.Mech → F2) (n : ℕ) (V : Matrix (Fin B × Bool) ι F2) : C.Lbl → F2 :=
  Sum.elim (fun m => if m.1.val = n then
    (C.sector.syn V + C.sector.roErr e n) m.2.1 m.2.2 else 0) 0

/-- The part of `roundFlip` on the `Z`-check labels. -/
def zRoundFlip (e : C.Mech → F2) (n : ℕ) (V : Matrix (Fin B × Bool) ι F2) : C.Lbl → F2 :=
  Sum.elim (fun m => if m.1.val = n ∧ m.2.1.2 = false then
    (C.sector.syn V + C.sector.roErr e n) m.2.1 m.2.2 else 0) 0

/-- The part of `roundFlip` on the `X`-check labels. -/
def xRoundFlip (e : C.Mech → F2) (n : ℕ) (V : Matrix (Fin B × Bool) ι F2) : C.Lbl → F2 :=
  Sum.elim (fun m => if m.1.val = n ∧ m.2.1.2 = true then
    (C.sector.syn V + C.sector.roErr e n) m.2.1 m.2.2 else 0) 0

omit [Fintype κ] [DecidableEq κ] in
/-- The flips of the `Z` and `X` check rounds sum to the flips of the whole round. (2406.17653
SI §B) -/
theorem zRoundFlip_add_xRoundFlip (e : C.Mech → F2) (n : ℕ) (V : Matrix (Fin B × Bool) ι F2) :
    C.zRoundFlip e n V + C.xRoundFlip e n V = C.roundFlip e n V := by
  funext ℓ
  rcases ℓ with ⟨m, ⟨b, t⟩, j⟩ | p
  · cases t <;> by_cases hm : m.val = n <;> simp [zRoundFlip, xRoundFlip, roundFlip, hm]
  · simp [zRoundFlip, xRoundFlip, roundFlip]

omit [DecidableEq κ] in
/-- A `Z`-check round leaves the propagated fault operator unchanged. (2406.17653 SI §B) -/
theorem fwdS_zRound (e : C.Mech → F2) (n : ℕ) (s : Symp (Fin B × ι) F2) :
    LOp.fwdS e (C.zRound n) s = s := by
  unfold zRound; split_ifs
  · exact LOp.fwdS_trips _ _ _ _
  · rfl

omit [DecidableEq κ] in
/-- An `X`-check round leaves the propagated fault operator unchanged. (2406.17653 SI §B) -/
theorem fwdS_xRound (e : C.Mech → F2) (n : ℕ) (s : Symp (Fin B × ι) F2) :
    LOp.fwdS e (C.xRound n) s = s := by
  unfold xRound; split_ifs
  · exact LOp.fwdS_trips _ _ _ _
  · rfl

omit [Fintype κ] [DecidableEq κ] in
/-- Pairing of a fold-coordinate error with a `Z` check is the `X`-block syndrome. (2406.17653
SI §B) -/
theorem form_foldSymp_zCheck (V : Matrix (Fin B × Bool) ι F2) (b : Fin B) (j : κ) :
    Symp.form (foldSymp C.σ V) (C.zCheck b j).toSymp = C.sector.syn V (b, false) j := by
  rw [foldSymp, zCheck, form_blockSymp_ofZ, dotProduct_blockVec]
  simp only [SectorCircuit.syn, Matrix.mul_apply, Matrix.transpose_apply]
  rfl

omit [Fintype κ] [DecidableEq κ] in
/-- Pairing of a fold-coordinate error with an `X` check is the `Z`-block syndrome. (2406.17653
SI §B) -/
theorem form_foldSymp_xCheck (V : Matrix (Fin B × Bool) ι F2) (b : Fin B) (j : κ) :
    Symp.form (foldSymp C.σ V) (C.xCheck b j).toSymp = C.sector.syn V (b, true) j := by
  rw [foldSymp, xCheck, form_blockSymp_ofX, dotProduct_blockVec]
  simp only [SectorCircuit.syn, Matrix.mul_apply, Matrix.transpose_apply,
    Function.comp_apply]
  exact Equiv.sum_comp C.σ (fun q => V (b, true) q * C.H j q)

omit [Fintype κ] [DecidableEq κ] in
/-- A single-qubit `X` anticommutes with a `Z` check exactly on its support. (2406.17653 SI §B) -/
theorem form_X_zCheck (b : Fin B) (j : κ) :
    Symp.form (K := F2) (GenPauli.X (b, C.piv j) : Pauli (Fin B × ι)).toSymp
      (C.zCheck b j).toSymp = 1 := by
  rw [zCheck, CNOTCircuit.form_X_ofZ_blockVec, C.hpiv]

omit [Fintype κ] [DecidableEq κ] in
/-- A single-qubit `Z` anticommutes with an `X` check exactly on its support. (2406.17653 SI §B) -/
theorem form_Z_xCheck (b : Fin B) (j : κ) :
    Symp.form (K := F2) (GenPauli.Z (b, C.σ (C.piv j)) : Pauli (Fin B × ι)).toSymp
      (C.xCheck b j).toSymp = 1 := by
  rw [xCheck, CNOTCircuit.form_Z_ofX_blockVec, Function.comp_apply, C.hσ, C.hpiv]

/-- The label flips of a `Z`-check round are the `Z`-check syndromes of the carried error.
(2406.17653 SI §B) -/
theorem lflip_zRound (e : C.Mech → F2) (n : ℕ) (V : Matrix (Fin B × Bool) ι F2) :
    LOp.lflip e (C.zRound n) (foldSymp C.σ V) = C.zRoundFlip e n V := by
  unfold zRound
  split_ifs with h
  · rw [LOp.lflip_trips]
    funext ℓ
    rcases ℓ with ⟨m, ⟨b, t⟩, j⟩ | ℓ
    · by_cases hm : m.val = n ∧ t = false
      · obtain ⟨hm, rfl⟩ := hm
        obtain rfl : m = ⟨n, h⟩ := Fin.ext hm
        have := LOp.sum_map_toList_single_apply (univ : Finset (Fin B × κ))
          (fun a => (Sum.inl (⟨n, h⟩, (a.1, false), a.2) : C.Lbl)) (fun a a' h' => by
            simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
            exact Prod.ext h'.2.1.1 h'.2.2) (fun a => Symp.form (K := F2) (foldSymp C.σ V)
              (C.zCheck a.1 a.2).toSymp +
              e (Sum.inr (⟨n, h⟩, (a.1, false), a.2)) * Symp.form (K := F2)
                (GenPauli.X (a.1, C.piv a.2) : Pauli (Fin B × ι)).toSymp
                (C.zCheck a.1 a.2).toSymp)
          (Finset.mem_univ (b, j))
        refine this.trans ?_
        simp only [zRoundFlip, Sum.elim_inl, and_self, ite_true, form_foldSymp_zCheck,
          form_X_zCheck, mul_one, Matrix.add_apply, SectorCircuit.roErr]
        simp [h]
      · rw [LOp.sum_map_toList_single_apply_of_notMem]
        · simp only [zRoundFlip, Sum.elim_inl]
          rw [ite_eq_right hm]
        · intro a _ h'
          simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
          exact hm ⟨h'.1 ▸ rfl, h'.2.1.2.symm⟩
    · rw [LOp.sum_map_toList_single_apply_of_notMem]
      · rfl
      · intro a _ h'; cases h'
  · funext ℓ
    rcases ℓ with ⟨m, ⟨b, t⟩, j⟩ | ℓ
    · have : m.val ≠ n := fun hm => h (hm ▸ m.isLt)
      simp [LOp.lflip, zRoundFlip, this]
    · rfl

/-- The label flips of an `X`-check round are the `X`-check syndromes of the carried error.
(2406.17653 SI §B) -/
theorem lflip_xRound (e : C.Mech → F2) (n : ℕ) (V : Matrix (Fin B × Bool) ι F2) :
    LOp.lflip e (C.xRound n) (foldSymp C.σ V) = C.xRoundFlip e n V := by
  unfold xRound
  split_ifs with h
  · rw [LOp.lflip_trips]
    funext ℓ
    rcases ℓ with ⟨m, ⟨b, t⟩, j⟩ | ℓ
    · by_cases hm : m.val = n ∧ t = true
      · obtain ⟨hm, rfl⟩ := hm
        obtain rfl : m = ⟨n, h⟩ := Fin.ext hm
        have := LOp.sum_map_toList_single_apply (univ : Finset (Fin B × κ))
          (fun a => (Sum.inl (⟨n, h⟩, (a.1, true), a.2) : C.Lbl)) (fun a a' h' => by
            simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
            exact Prod.ext h'.2.1.1 h'.2.2) (fun a => Symp.form (K := F2) (foldSymp C.σ V)
              (C.xCheck a.1 a.2).toSymp +
              e (Sum.inr (⟨n, h⟩, (a.1, true), a.2)) * Symp.form (K := F2)
                (GenPauli.Z (a.1, C.σ (C.piv a.2)) : Pauli (Fin B × ι)).toSymp
                (C.xCheck a.1 a.2).toSymp)
          (Finset.mem_univ (b, j))
        refine this.trans ?_
        simp only [xRoundFlip, Sum.elim_inl, and_self, ite_true, form_foldSymp_xCheck,
          form_Z_xCheck, mul_one, Matrix.add_apply, SectorCircuit.roErr]
        simp [h]
      · rw [LOp.sum_map_toList_single_apply_of_notMem]
        · simp only [xRoundFlip, Sum.elim_inl]
          rw [ite_eq_right hm]
        · intro a _ h'
          simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
          exact hm ⟨h'.1 ▸ rfl, h'.2.1.2.symm⟩
    · rw [LOp.sum_map_toList_single_apply_of_notMem]
      · rfl
      · intro a _ h'; cases h'
  · funext ℓ
    rcases ℓ with ⟨m, ⟨b, t⟩, j⟩ | ℓ
    · have : m.val ≠ n := fun hm => h (hm ▸ m.isLt)
      simp [LOp.lflip, xRoundFlip, this]
    · rfl

omit [Fintype κ] [DecidableEq κ] in
/-- A gate layer acts on a fold-coordinate error by the virtual layer matrix. (2406.17653 SI §B) -/
theorem fwdS_layerOps (e : C.Mech → F2) (n : ℕ) (V : Matrix (Fin B × Bool) ι F2) :
    LOp.fwdS e (C.layerOps n) (foldSymp C.σ V) = foldSymp C.σ (C.sector.lay n * V) := by
  unfold layerOps
  split_ifs with h
  · rw [show foldSymp C.σ V = (ofSymp (foldSymp C.σ V) : Pauli (Fin B × ι)).toSymp from
      (GenPauli.toSymp_ofSymp _).symm, LOp.fwdS_gates, C.hlay]
    simp [SectorCircuit.lay, sector, h]
  · simp [SectorCircuit.lay, h]
    rfl

omit [Fintype κ] in
/-- A gate layer contains no measurement, so it flips no label. (2406.17653 SI §B) -/
theorem lflip_layerOps (e : C.Mech → F2) (n : ℕ) (s : Symp (Fin B × ι) F2) :
    LOp.lflip e (C.layerOps n) s = 0 := by
  unfold layerOps
  split_ifs
  · exact LOp.lflip_gates _ _ _
  · rfl

omit [Fintype κ] [DecidableEq κ] in
/-- Preparation carries no fault, so the propagated error after it is zero. (2406.17653 SI §B) -/
theorem fwdS_prep_zero (e : C.Mech → F2) : LOp.fwdS e C.prep 0 = 0 := by
  rw [prep, show (0 : Symp (Fin B × ι) F2) = (1 : Pauli (Fin B × ι)).toSymp from
    (GenPauli.toSymp_one).symm, LOp.fwdS_gates, LOp.apply_hadGates _ (Finset.nodup_toList _)]
  funext i; rcases i with p | p <;> simp [GenPauli.toSymp]

omit [Fintype κ] in
/-- Preparation contains no labelled measurement flip. (2406.17653 SI §B) -/
theorem lflip_prep (e : C.Mech → F2) (s : Symp (Fin B × ι) F2) :
    LOp.lflip e C.prep s = 0 :=
  LOp.lflip_gates _ _ _

/-- The record flips of the final measurements on the frame `V`. -/
def finalFlip (V : Matrix (Fin B × Bool) ι F2) : C.Lbl → F2 :=
  Sum.elim 0 fun p => if C.xMeasBlk p.1 then V (p.1, true) (C.σ p.2) else V (p.1, false) p.2

omit [Fintype κ] in
/-- The label flips of the final transversal measurement are the measured error components.
(2406.17653 SI §B) -/
theorem lflip_final (e : C.Mech → F2) (V : Matrix (Fin B × Bool) ι F2) :
    LOp.lflip e C.final (foldSymp C.σ V) = C.finalFlip V := by
  rw [final, LOp.lflip_meass]
  funext ℓ
  rcases ℓ with ℓ | p
  · rw [LOp.sum_map_toList_single_apply_of_notMem]
    · rfl
    · intro a _ h'; cases h'
  · refine (LOp.sum_map_toList_single_apply (univ : Finset (Fin B × ι))
      (fun p => (Sum.inr p : C.Lbl)) (fun a a' h' => by simpa using h')
      (fun p => Symp.form (K := F2) (foldSymp C.σ V)
        (if C.xMeasBlk p.1 then GenPauli.X p else GenPauli.Z p : Pauli (Fin B × ι)).toSymp)
      (Finset.mem_univ p)).trans ?_
    simp only [finalFlip, Sum.elim_inr]
    split_ifs
    · rw [GenPauli.X, foldSymp, form_blockSymp_ofX, dotProduct_single, mul_one]
      rfl
    · rw [GenPauli.Z, foldSymp, form_blockSymp_ofZ, dotProduct_single, mul_one]
      rfl

omit [DecidableEq κ] in
/-- Forward propagation through one stage: fault slot, check rounds, gate layer. (2406.17653 SI
§B) -/
theorem fwdS_stage (e : C.Mech → F2) (n : ℕ) (V : Matrix (Fin B × Bool) ι F2) :
    LOp.fwdS e (C.stage n) (foldSymp C.σ V) =
      foldSymp C.σ (C.sector.lay n * (V + C.sector.dataErr e n)) := by
  rw [stage, LOp.fwdS_append, LOp.fwdS_append, LOp.fwdS_append, fwdS_slot, fwdS_zRound,
    fwdS_xRound, fwdS_layerOps]

/-- Label flips of one stage are the syndromes of the carried error. (2406.17653 SI §B) -/
theorem lflip_stage (e : C.Mech → F2) (n : ℕ) (V : Matrix (Fin B × Bool) ι F2) :
    LOp.lflip e (C.stage n) (foldSymp C.σ V) =
      C.roundFlip e n (V + C.sector.dataErr e n) := by
  rw [stage, LOp.lflip_append, LOp.lflip_append, LOp.lflip_append, LOp.fwdS_append,
    LOp.fwdS_append, lflip_slot, fwdS_slot, lflip_zRound, fwdS_zRound, lflip_xRound,
    fwdS_xRound, lflip_layerOps, ← zRoundFlip_add_xRoundFlip]
  abel

omit [DecidableEq κ] in
/-- Appending one stage to the stage list. (2406.17653 SI §B) -/
theorem stages_succ (k : ℕ) : C.stages 0 (k + 1) = C.stages 0 k ++ C.stage k := by
  simp [stages, List.range'_concat]

/-- Propagated error and label flips after the first `k` stages agree with the sector model.
(2406.17653 SI §B) -/
theorem fwdS_lflip_stages (e : C.Mech → F2) (k : ℕ) :
    LOp.fwdS e (C.stages 0 k) 0 = foldSymp C.σ (C.sector.pre e k) ∧
      LOp.lflip e (C.stages 0 k) 0 = ∑ n ∈ Finset.range k,
        C.roundFlip e n (C.sector.xErr e n) := by
  induction k with
  | zero => exact ⟨C.foldSymp_zero.symm, rfl⟩
  | succ k ih =>
    rw [stages_succ, LOp.fwdS_append, LOp.lflip_append, ih.1, fwdS_stage, lflip_stage, ih.2,
      Finset.sum_range_succ, ← SectorCircuit.xErr_eq_pre_add]
    exact ⟨rfl, rfl⟩

/-- The record flips of the fault configuration `e`, read through the labels: the check outcomes
of the virtual sector, and on the final label `(b, q)` the final error of the virtual block
measured there (`(b, true)` at the position `σ q` on the `X`-measured blocks). -/
def physFlip (e : C.Mech → F2) : C.Lbl → F2 :=
  Sum.elim (fun m => C.sector.faultFun e (Sum.inl m))
    fun p => if C.xMeasBlk p.1 then C.sector.faultFun e (Sum.inr ((p.1, true), C.σ p.2))
      else C.sector.faultFun e (Sum.inr ((p.1, false), p.2))

/-- **The record flips of the joint circuit are those of the virtual sector.** -/
theorem lflip_ops (e : C.Mech → F2) : LOp.lflip e C.ops 0 = C.physFlip e := by
  rw [ops, LOp.lflip_append, LOp.lflip_append, LOp.lflip_append, LOp.fwdS_append,
    LOp.fwdS_append, LOp.fwdS_append, lflip_prep, fwdS_prep_zero, (C.fwdS_lflip_stages e _).2,
    (C.fwdS_lflip_stages e _).1, lflip_slot, fwdS_slot, lflip_final,
    ← SectorCircuit.xErr_eq_pre_add, zero_add, add_zero]
  funext ℓ
  rcases ℓ with ⟨m, v, j⟩ | p
  · simp only [Pi.add_apply, Finset.sum_apply, roundFlip, finalFlip, Sum.elim_inl,
      Pi.zero_apply, add_zero]
    rw [Finset.sum_eq_single m.val]
    · simp only [ite_true]
      rfl
    · intro n _ hn; simp [Ne.symm hn]
    · intro hm; exact absurd (Finset.mem_range.2 m.isLt) hm
  · simp only [Pi.add_apply, Finset.sum_apply, roundFlip, finalFlip, Sum.elim_inr,
      Pi.zero_apply, Finset.sum_const_zero, zero_add]
    simp only [physFlip, Sum.elim_inr, SectorCircuit.faultFun]

/-! ### Detectors, outputs and fault flips -/

/-- The records of the virtual sector read through the labels: the check outcomes, and the final
outcome of qubit `(b, q)` for `((b, false), q)`, of qubit `(b, σ q)` for `((b, true), q)`. -/
def rho : (C.Lbl → F2) →ₗ[F2] (C.sector.Meas → F2) where
  toFun u := Sum.elim (fun m => u (Sum.inl m))
    (fun p => if p.1.2 then u (Sum.inr (p.1.1, C.σ p.2)) else u (Sum.inr (p.1.1, p.2)))
  map_add' u u' := by
    funext m; rcases m with m | ⟨⟨b, t⟩, q⟩
    · rfl
    · cases t <;> rfl
  map_smul' a u := by
    funext m; rcases m with m | ⟨⟨b, t⟩, q⟩
    · rfl
    · cases t <;> rfl

/-- The detectors of the circuit: those of the virtual sector. -/
abbrev JDet := C.sector.Det

/-- The detectors as a linear map of the labelled record. -/
def detLinJ : (C.Lbl → F2) →ₗ[F2] (C.JDet → F2) :=
  C.sector.detLin ∘ₗ C.rho

/-- The outputs as a linear map of the labelled record. -/
def outLinJ : (C.Lbl → F2) →ₗ[F2] ((Fin B × Bool) × Lg → F2) :=
  C.sector.outLin ∘ₗ C.rho

/-- **The detector matrix of the circuit**: the detectors of the virtual sector as parities of
the record. -/
noncomputable def detP : Matrix C.JDet (Fin (FOp.nMeas (LOp.circ C.ops))) F2 :=
  LOp.lmat C.ops fun d ℓ => C.detLinJ (Pi.single ℓ 1) d

/-- **The output matrix of the circuit**: the logical outputs of the virtual sector as parities
of the record. -/
noncomputable def outP : Matrix ((Fin B × Bool) × Lg) (Fin (FOp.nMeas (LOp.circ C.ops))) F2 :=
  LOp.lmat C.ops fun o ℓ => C.outLinJ (Pi.single ℓ 1) o

/-- The detector parity matrix applied to a record is the detector map. (2406.17653 SI §B) -/
theorem detP_mulVec (v : Fin (FOp.nMeas (LOp.circ C.ops)) → F2) :
    C.detP *ᵥ v = C.detLinJ (LOp.push C.ops v) := by
  funext d
  rw [detP, LOp.lmat_mulVec]
  exact (linearMap_eq_dotProduct (LinearMap.proj d ∘ₗ C.detLinJ) _).symm

/-- The output parity matrix applied to a record is the output map. (2406.17653 SI §B) -/
theorem outP_mulVec (v : Fin (FOp.nMeas (LOp.circ C.ops)) → F2) :
    C.outP *ᵥ v = C.outLinJ (LOp.push C.ops v) := by
  funext d
  rw [outP, LOp.lmat_mulVec]
  exact (linearMap_eq_dotProduct (LinearMap.proj d ∘ₗ C.outLinJ) _).symm

/-- The record flips of a fault configuration are the labelled flips pushed to measurements.
(2406.17653 SI §B) -/
theorem push_fault_mulVec (e : C.Mech → F2) :
    LOp.push C.ops (LinearMap.toMatrix' (FOp.faultLin (LOp.circ C.ops)) *ᵥ e) = C.physFlip e := by
  rw [LinearMap.toMatrix'_mulVec]
  change LOp.push C.ops (FOp.faultFlip e (LOp.circ C.ops)) = _
  rw [LOp.push_faultFlip, lflip_ops]

omit [Fintype κ] [DecidableEq κ] in
/-- On the measured virtual blocks, the virtual record read from the physical flips is the
virtual fault flip. -/
theorem rho_physFlip_inr (e : C.Mech → F2) (p : (Fin B × Bool) × ι)
    (hp : C.sector.measBlk p.1 = true) :
    C.rho (C.physFlip e) (Sum.inr p) = C.sector.faultFun e (Sum.inr p) := by
  obtain ⟨⟨b, t⟩, q⟩ := p
  cases t
  · have : C.xMeasBlk b = false := by simpa using hp
    change (if false = true then C.physFlip e (Sum.inr (b, C.σ q))
      else C.physFlip e (Sum.inr (b, q))) = _
    simp [physFlip, this]
  · have : C.xMeasBlk b = true := hp
    change (if true = true then C.physFlip e (Sum.inr (b, C.σ q))
      else C.physFlip e (Sum.inr (b, q))) = _
    simp [physFlip, this, C.hσ]

omit [Fintype κ] [DecidableEq κ] in
/-- Detector flips of the physical label flips are those of the sector model. (2406.17653 SI §B) -/
theorem detLinJ_physFlip (e : C.Mech → F2) :
    C.detLinJ (C.physFlip e) = C.sector.detLin (C.sector.faultFun e) := by
  rw [detLinJ, LinearMap.comp_apply]
  exact C.sector.detFun_congr (fun m => rfl) fun p hp => C.rho_physFlip_inr e p hp

omit [Fintype κ] [DecidableEq κ] in
/-- Output flips of the physical label flips are those of the sector model. (2406.17653 SI §B) -/
theorem outLinJ_physFlip (e : C.Mech → F2) :
    C.outLinJ (C.physFlip e) = C.sector.outLin (C.sector.faultFun e) := by
  rw [outLinJ, LinearMap.comp_apply]
  exact C.sector.outLin_congr fun p hp => C.rho_physFlip_inr e p hp

omit [DecidableEq κ] in
/-- Every measurement of the joint circuit is a Hermitian Pauli. (2406.17653 SI §B) -/
theorem measHerm_ops : FOp.MeasHerm (LOp.circ C.ops) := by
  refine LOp.measHerm_circ _ fun ℓ P h => ?_
  simp only [ops, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨g, -, hg⟩ := LOp.mem_gates h; cases hg
  · obtain ⟨n, -, h⟩ := List.mem_flatMap.1 h
    simp only [stage, List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · unfold slot at h; split_ifs at h
      · rcases List.mem_append.1 h with h | h <;>
          (obtain ⟨a, -, ha⟩ := LOp.mem_faults h; cases ha)
      · simp at h
    · unfold zRound at h; split_ifs at h
      · obtain ⟨a, -, ha | ha⟩ := LOp.mem_trips h
        · cases ha
        · cases ha; exact LOp.Pauli.isHermitian_ofZ _
      · simp at h
    · unfold xRound at h; split_ifs at h
      · obtain ⟨a, -, ha | ha⟩ := LOp.mem_trips h
        · cases ha
        · cases ha; exact LOp.isHermitian_ofX _
      · simp at h
    · unfold layerOps at h; split_ifs at h
      · obtain ⟨g, -, hg⟩ := LOp.mem_gates h; cases hg
      · simp at h
  · unfold slot at h; split_ifs at h
    · rcases List.mem_append.1 h with h | h <;>
        (obtain ⟨a, -, ha⟩ := LOp.mem_faults h; cases ha)
    · simp at h
  · obtain ⟨p, -, hp⟩ := LOp.mem_meass h
    cases hp
    split_ifs
    · exact LOp.isHermitian_ofX _
    · exact LOp.Pauli.isHermitian_ofZ _

/-! ### Frame variables -/

/-- The `Z`-type operator on `|0…0⟩` whose image after the preparation is the frame configuration
`g` of the virtual sector: `X` errors on the `|+⟩` blocks, `Z` errors on the `|0⟩` blocks. -/
def frameW (g : C.sector.Frame → F2) : Fin B × ι → F2 :=
  fun p => if h : C.plusBlk p.1 = true then g (⟨(p.1, false), by simpa using h⟩, p.2)
    else g (⟨(p.1, true), by simpa using h⟩, C.σ p.2)

/-- The operations after the fault slot `0`. -/
noncomputable def rest : List C.JOp :=
  C.zRound 0 ++ C.xRound 0 ++ C.layerOps 0 ++ C.stages 1 C.T ++ C.slot (C.T + 1) ++ C.final

omit [DecidableEq κ] in
/-- The joint circuit splits as preparation, the first fault slot and the rest. (2406.17653 SI
§B) -/
theorem ops_eq : C.ops = C.prep ++ (C.slot 0 ++ C.rest) := by
  simp [ops, rest, stages, stage, List.range'_succ, List.append_assoc]

omit [Fintype κ] [DecidableEq κ] in
/-- Frame embedding into a later fault slot is zero. (2406.17653 SI §B) -/
theorem frameEmbed_slot {n : ℕ} (hn : n ≠ 0) (g : C.sector.Frame → F2) {μ : C.Mech}
    {E : Pauli (Fin B × ι)} (h : LOp.fault μ E ∈ C.slot n) : C.sector.frameEmbed g μ = 0 := by
  unfold slot at h
  split_ifs at h with hn'
  · rcases List.mem_append.1 h with h | h <;> obtain ⟨p, -, hp⟩ := LOp.mem_faults h <;>
      cases hp <;>
      exact (SectorCircuit.frameEmbed_inl _ _ _).trans (dite_eq_right fun h => hn h.1)
  · simp at h

omit [DecidableEq κ] in
/-- Frame embedding into a `Z`-check round is zero. (2406.17653 SI §B) -/
theorem frameEmbed_zRound (n : ℕ) (g : C.sector.Frame → F2) {μ : C.Mech}
    {E : Pauli (Fin B × ι)} (h : LOp.fault μ E ∈ C.zRound n) : C.sector.frameEmbed g μ = 0 := by
  unfold zRound at h
  split_ifs at h
  · obtain ⟨a, -, ha | ha⟩ := LOp.mem_trips h
    · cases ha; exact SectorCircuit.frameEmbed_inr _ _ _
    · cases ha
  · simp at h

omit [DecidableEq κ] in
/-- Frame embedding into an `X`-check round is zero. (2406.17653 SI §B) -/
theorem frameEmbed_xRound (n : ℕ) (g : C.sector.Frame → F2) {μ : C.Mech}
    {E : Pauli (Fin B × ι)} (h : LOp.fault μ E ∈ C.xRound n) : C.sector.frameEmbed g μ = 0 := by
  unfold xRound at h
  split_ifs at h
  · obtain ⟨a, -, ha | ha⟩ := LOp.mem_trips h
    · cases ha; exact SectorCircuit.frameEmbed_inr _ _ _
    · cases ha
  · simp at h

omit [Fintype κ] [DecidableEq κ] in
/-- A gate layer contains no fault operation. (2406.17653 SI §B) -/
theorem not_fault_mem_layerOps (n : ℕ) {μ : C.Mech} {E : Pauli (Fin B × ι)} :
    LOp.fault μ E ∉ C.layerOps n := by
  intro h
  unfold layerOps at h
  split_ifs at h
  · obtain ⟨g, -, hg⟩ := LOp.mem_gates h; cases hg
  · simp at h

omit [DecidableEq κ] in
/-- Frame embedding into the part of the circuit after the first slot is zero. (2406.17653 SI
§B) -/
theorem frameEmbed_rest (g : C.sector.Frame → F2) (μ : C.Mech) (E : Pauli (Fin B × ι))
    (h : LOp.fault μ E ∈ C.rest) : C.sector.frameEmbed g μ = 0 := by
  simp only [rest, List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact C.frameEmbed_zRound 0 g h
  · exact C.frameEmbed_xRound 0 g h
  · exact absurd h (C.not_fault_mem_layerOps 0)
  · obtain ⟨n, hn, h⟩ := List.mem_flatMap.1 h
    have hn0 : n ≠ 0 := by rw [List.mem_range'] at hn; omega
    simp only [stage, List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · exact C.frameEmbed_slot hn0 g h
    · exact C.frameEmbed_zRound n g h
    · exact C.frameEmbed_xRound n g h
    · exact absurd h (C.not_fault_mem_layerOps n)
  · exact C.frameEmbed_slot (by omega) g h
  · obtain ⟨p, -, hp⟩ := LOp.mem_meass h; cases hp

omit [Fintype κ] [DecidableEq κ] in
/-- The frame embedding vanishes at the initial slot. (2406.17653 SI §B) -/
theorem frameEmbed_zero (g : C.sector.Frame → F2) (v : Fin B × Bool) (q : ι) :
    C.sector.frameEmbed g (Sum.inl ((0 : Fin (C.T + 2)), v, q) : C.Mech) =
      if h : C.sector.frameBlk v = true then g (⟨v, h⟩, q) else 0 := by
  rw [SectorCircuit.frameEmbed_inl]
  simp

omit [Fintype κ] [DecidableEq κ] in
/-- The data error of the frame embedding vanishes. (2406.17653 SI §B) -/
theorem dataErr_frameEmbed_zero (g : C.sector.Frame → F2) (v : Fin B × Bool) (q : ι) :
    C.sector.dataErr (C.sector.frameEmbed g) 0 v q =
      if h : C.sector.frameBlk v = true then g (⟨v, h⟩, q) else 0 := by
  rw [C.dataErr_of_lt _ (by omega)]
  exact C.frameEmbed_zero g v q

/-- **Frame variables are input-stabilizer elements** (Zhou et al., arXiv:2406.17653v2, SI,
frame variables): the record flips of the frame configuration `g` of the virtual sector are those
of the `Z`-type operator `frameW g` on `|0…0⟩`, which the Hadamards of the preparation turn into
the frame errors. -/
theorem lflip_frame (g : C.sector.Frame → F2) :
    LOp.lflip 0 C.ops (GenPauli.ofZ (C.frameW g) : Pauli (Fin B × ι)).toSymp =
      LOp.lflip (C.sector.frameEmbed g) C.ops 0 := by
  have hs : LOp.fwdS 0 C.prep (GenPauli.ofZ (C.frameW g) : Pauli (Fin B × ι)).toSymp =
      foldSymp C.σ (C.sector.dataErr (C.sector.frameEmbed g) 0) := by
    rw [prep, LOp.fwdS_gates, LOp.apply_hadGates _ (Finset.nodup_toList _)]
    funext i
    rcases i with ⟨b, q⟩ | ⟨b, q⟩
    · by_cases hb : C.plusBlk b = true
      · simp [GenPauli.toSymp, foldSymp, blockSymp, hb, C.dataErr_frameEmbed_zero, frameW]
      · simp [GenPauli.toSymp, foldSymp, blockSymp, hb, C.dataErr_frameEmbed_zero]
    · by_cases hb : C.plusBlk b = true
      · simp [GenPauli.toSymp, foldSymp, blockSymp, hb, C.dataErr_frameEmbed_zero]
      · simp [GenPauli.toSymp, foldSymp, blockSymp, hb, C.dataErr_frameEmbed_zero, frameW]
  have h0 : C.sector.dataErr (0 : C.Mech → F2) 0 = 0 := CNOTCircuit.dataErr_zero _ 0
  rw [ops_eq]
  conv_lhs => rw [LOp.lflip_append, LOp.lflip_append, lflip_prep, lflip_slot, hs, fwdS_slot,
    h0, add_zero, zero_add, zero_add]
  conv_rhs => rw [LOp.lflip_append, LOp.lflip_append, lflip_prep, fwdS_prep_zero, lflip_slot,
    ← C.foldSymp_zero, fwdS_slot, zero_add, zero_add, zero_add]
  exact (LOp.lflip_congr _ (fun μ E h => (C.frameEmbed_rest g μ E h).symm) _).1

/-! ### The record model of the circuit and its decoding problem -/

/-- The detectors vanish on every fault-free record of positive Born-rule probability. -/
def DetOK : Prop :=
  ∀ v, FOp.probR 0 (LOp.circ C.ops) (LOp.zeroStab (Fin B × ι)) v ≠ 0 → C.detP *ᵥ v = 0

section RecordModel

variable {C} (L : FOp.StabLaw (LOp.circ C.ops) (LOp.zeroStab (Fin B × ι))) (hdet : C.DetOK)

/-- **The detectors flipped by a fault configuration are those of the virtual sector.** -/
theorem det_fault_mulVec (f : C.Mech → F2) :
    (L.recordModel C.detP hdet C.outP).det *ᵥ ((L.recordModel C.detP hdet C.outP).fault *ᵥ f) =
      C.sector.recordModel.det *ᵥ (C.sector.recordModel.fault *ᵥ f) := by
  change C.detP *ᵥ (LinearMap.toMatrix' (FOp.faultLin (LOp.circ C.ops)) *ᵥ f) = _
  rw [detP_mulVec, push_fault_mulVec, detLinJ_physFlip, CNOTCircuit.sector_det_fault]

/-- **The outputs flipped by a fault configuration are those of the virtual sector.** -/
theorem out_fault_mulVec (f : C.Mech → F2) :
    (L.recordModel C.detP hdet C.outP).out *ᵥ ((L.recordModel C.detP hdet C.outP).fault *ᵥ f) =
      C.sector.recordModel.out *ᵥ (C.sector.recordModel.fault *ᵥ f) := by
  change C.outP *ᵥ (LinearMap.toMatrix' (FOp.faultLin (LOp.circ C.ops)) *ᵥ f) = _
  rw [outP_mulVec, push_fault_mulVec, outLinJ_physFlip, CNOTCircuit.sector_out_fault]

variable [Fintype Lg] [DecidableEq Lg]

/-- **A logical fault configuration of the circuit is logical in the virtual sector.** The frame
configurations of the virtual sector are frame flips of the Born-rule record, because the
corresponding operators stabilize the input `|0…0⟩` (`lflip_frame`). -/
theorem isLogical_sector (f : C.Mech → F2)
    (hf : (L.recordModel C.detP hdet C.outP).problem.IsLogical f) :
    C.sector.recordModel.problem.IsLogical f := by
  rw [RecordModel.problem_isLogical_iff, det_fault_mulVec] at hf
  obtain ⟨hdz, hnl⟩ := hf
  rw [RecordModel.problem_isLogical_iff]
  refine ⟨hdz, fun ⟨g, hg⟩ => ?_⟩
  obtain ⟨g', hg'⟩ := L.exists_frame_eq_flipVec LOp.isStabState_zeroStab.1
    (LOp.ofZ_mem_zeroStab (C.frameW g))
  apply hnl
  refine ⟨g', ?_⟩
  rw [out_fault_mulVec, RecordModel.frameLogical, ← mulVec_mulVec]
  change C.outP *ᵥ (L.frame *ᵥ g') = _
  rw [hg', outP_mulVec, LOp.push_flipVec, lflip_frame, lflip_ops, outLinJ_physFlip, ← hg,
    SectorCircuit.frameLogical_mulVec]
  simp only [SectorCircuit.recordModel, LinearMap.toMatrix'_mulVec]

/-- **The joint transversal distance property** (Zhou et al., arXiv:2406.17653v2, SI Lemma
*transversal* and Lemma *trivial_action*, for circuits of transversal `CNOT`, fold `H` and fold
`S` layers): if the code has distance `d` for the logical `Z̄` representatives (equivalently,
by the fold symmetry, for `X̄`) and these are linearly independent, every logical fault
configuration has weight at least `d`. In the fold coordinates every single-qubit fault sits on
one qubit position, and the layers preserve positions (`AFT.SectorCircuit.dist_spread`); the
`CZ` spread of fold `S` from `q` to `σ q` is absorbed by the coordinate `V (b, true) = z_b ∘ σ`. -/
theorem dist_spread {d : ℕ}
    (hdist : ∀ x : ι → F2, C.H *ᵥ x = 0 → ∀ ℓ, C.zLog ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hind : LinearIndependent F2 fun ℓ => C.zLog ℓ) (f : C.Mech → F2)
    (hf : (L.recordModel C.detP hdet C.outP).problem.IsLogical f) :
    d ≤ 1 * hammingNorm f :=
  C.sector.dist_spread hdist hind f (isLogical_sector L hdet f hf)

/-- **The joint transversal distance property in the printed form** `d ≤ t · |f|` with the
partition size `t = 2` of the surface-code realization (Zhou et al., arXiv:2406.17653v2, SI Lemma
*transversal*): a consequence of `dist_spread`. -/
theorem dist_spread_two {d : ℕ}
    (hdist : ∀ x : ι → F2, C.H *ᵥ x = 0 → ∀ ℓ, C.zLog ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hind : LinearIndependent F2 fun ℓ => C.zLog ℓ) (f : C.Mech → F2)
    (hf : (L.recordModel C.detP hdet C.outP).problem.IsLogical f) :
    d ≤ 2 * hammingNorm f :=
  (dist_spread L hdet hdist hind f hf).trans (Nat.mul_le_mul_right _ (by norm_num))

/-- The check matrix of the decoding problem of the joint circuit is the sector's. (2406.17653
SI §B) -/
theorem problem_H_eq :
    (L.recordModel C.detP hdet C.outP).problem.H = C.sector.recordModel.problem.H := by
  ext d μ
  have h1 := congrFun (det_fault_mulVec L hdet (Pi.single μ 1)) d
  rw [← RecordModel.problem_H_mulVec, ← RecordModel.problem_H_mulVec, mulVec_single_one,
    mulVec_single_one] at h1
  exact h1

/-- Decidable relations for the decoding problem of the joint circuit. (2406.17653 SI §B) -/
noncomputable instance : DecidableRel (L.recordModel C.detP hdet C.outP).problem.adjGraph.Adj :=
  DistProblem.instDecidableRelAdjGraph _

/-- **The degree of the decoding problem of the circuit**: at most `(r + a) · max c (a + 1)` for
checks of row weight `≤ r` and column weight `≤ c` and layers of row and column weight `≤ a` on
the virtual blocks (`a = 2` for transversal `CNOT`, fold `H` and fold `S` layers). -/
theorem degree_le {r c a : ℕ} (ha : 1 ≤ a) (hrow : C.H.RowWeightLe r) (hcol : C.H.ColWeightLe c)
    (hlr : ∀ n, (C.lay n).RowWeightLe a) (hlc : ∀ n, (C.lay n).ColWeightLe a) (μ : C.Mech) :
    ((L.recordModel C.detP hdet C.outP).problem.adjGraph.neighborFinset μ).card ≤
      (r + a) * max c (a + 1) := by
  have h := (L.recordModel C.detP hdet C.outP).problem.degree_adjGraph_le
    (r := r + 1 + a) (c := max c (a + 1)) (fun k => ?_) (fun i => ?_) μ
  · simpa [show r + 1 + a - 1 = r + a by omega] using h
  · rw [problem_H_eq]
    exact C.sector.hammingNorm_row_le ha hrow hlr k
  · rw [problem_H_eq]
    exact C.sector.hammingNorm_col_le ha hcol hlc i

/-- **Zhou et al., arXiv:2406.17653v2, SI Theorem 10 for joint-frame transversal circuits,
Born-rule form** (`t = 1`, which implies the printed `t = 2`): for a circuit of transversal
layers (transversal `CNOT`, fold `H`, fold `S`) on a fold-symmetric CSS code of distance `d`, with
deterministic detectors (`hdet`), checks of row weight `≤ r` and column weight `≤ c`, layers of
row and column weight `≤ a` on the virtual blocks, local stochastic noise of rate
`p < (121/144) p₀`, `p₀ = zhouThreshold (max c (a + 1)) (r + a)`, and a minimum-weight decoder,
the decoded output distribution computed from the Born rule is within
`|faults| / (4 e · max c (a + 1) · (r + a)) · (p/p₀)^{d/2}` of the ideal Born-rule output
distribution. -/
theorem tvDist_born_le {d r c a : ℕ} (hd : 0 < d) (ha : 1 ≤ a) (hrow : C.H.RowWeightLe r)
    (hcol : C.H.ColWeightLe c) (hlr : ∀ n, (C.lay n).RowWeightLe a)
    (hlc : ∀ n, (C.lay n).ColWeightLe a)
    (hdist : ∀ x : ι → F2, C.H *ᵥ x = 0 → ∀ ℓ, C.zLog ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hind : LinearIndependent F2 fun ℓ => C.zLog ℓ)
    {dec : Decoder (L.recordModel C.detP hdet C.outP).problem}
    (hdec : dec.IsMinWeight) {w : Finset C.Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : p < (121 / 144 : ℝ) * zhouThreshold (max c (a + 1)) (r + a)) :
    tvDist (L.bornDecodedDist (L.recordModel C.detP hdet C.outP) w dec.decode)
      (FOp.bornIdealDist (LOp.circ C.ops) (LOp.zeroStab (Fin B × ι)) C.outP) ≤
      (Fintype.card C.Mech : ℝ) /
          (4 * Real.exp 1 * ((max c (a + 1) : ℕ) : ℝ) * ((r + a : ℕ) : ℝ)) *
        (p / zhouThreshold (max c (a + 1)) (r + a)) ^ ((d : ℝ) / 2) := by
  have h := L.tvDist_born_le_zhou C.detP hdet C.outP (t := 1) (c := max c (a + 1))
    (r := r + a) (le_max_of_le_right (by omega)) (by omega) hd one_pos
    (dist_spread L hdet hdist hind)
    (fun μ => (degree_le L hdet ha hrow hcol hlr hlc μ).trans
      (show (r + a) * max c (a + 1) ≤ 48 * max c (a + 1) * (r + a) by
        nlinarith [Nat.zero_le ((r + a) * max c (a + 1))]))
    hdec hw hp0 hp
  simpa using h

end RecordModel

end JointCircuit

end AFT
