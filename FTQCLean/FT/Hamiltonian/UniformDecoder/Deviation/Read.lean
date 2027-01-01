/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UniformDecoder.Deviation.Fresh
import FTQCLean.FT.Hamiltonian.UniformDecoder.Prepared
import FTQCLean.FT.Tower.Clifford.PhaseStep

/-!
# Lemma 15.7: the readings of a frame by the \*-decoder

The decoded deviation of Lemma 15.7 (`QHam.exists_dev`) is proved in four steps, each a
statement about what the \*-decoder reads from a frame of one level of the Steane simulation:

1. the waits of the filled program are absorbed into the locations of `FT(E)`;
2. the binary frame of `FT(E)` is read as the classical two-picture frame of Lemma 14.5,
   up to the flips and sign bits of the faulty preparations of the data blocks;
3. Lemma 14.5 along the whole run: the classical frame of `FT(E)` with faults on `Φ`
   simulates a classical frame of `E` with gauge faults at the good locations;
4. the classical frame of `E` is the binary frame of a pattern of Pauli faults of `E`.

This file holds the definitions shared by these steps; it contains no proof obligations.

## Main definitions

* `QHam.Dread`, `QHam.Sread`: the decoded bits and the decoded sign bits of the blocks of the
  \*-decoder read from a frame.
* `QHam.liftSft`: a frame of `FT(E)` as a frame of the filled program.
* `QHam.clSft`: the classical frame of `FT(E)` after the blocks of some locations of `E`.
* `QHam.clB`: the binary frame of the decoder built from a classical frame of `FT(E)`.
* `QHam.clE`: the classical frame of `E` after some of its locations.
* `QHam.RunInv`: the invariant of Lemma 14.5 at every cut of the run.
* `QHam.ReadOK`: the readings of the decoder agree with a classical frame of `E`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.63); Lemma 14.5; Section 14.4.2.
-/

open Finset Matrix

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-! ### The readings of a frame -/

/-- **The decoded bits of a frame**: the decoded bits of the blocks of the \*-decoder at the
configuration the frame moves `0` to. -/
noncomputable def Dread (E : STower.Circuit Out) (σ : E.L → ℕ)
    (W : BFr (ftW E σ).L (ftW E σ).Q) : {l : E.L // IsLive E l} ⊕ E.Q → Bool :=
  fun i => (starFam E σ).d i (W.sh 0)

/-- **The decoded sign bits of a frame**: the Steane decoding of the sign bits of each block of
the \*-decoder, in the frame estimated at the configuration the frame moves `0` to. -/
noncomputable def Sread (E : STower.Circuit Out) (σ : E.L → ℕ)
    (W : BFr (ftW E σ).L (ftW E σ).Q) : {l : E.L // IsLive E l} ⊕ E.Q → Bool :=
  fun i => dec ((starFam E σ).e i (W.sh 0) + W.word E σ i)

/-- **A frame of `FT(E)` as a frame of the filled program**: the waits carry no flip and no
sign. -/
def liftSft (E : STower.Circuit Out) (σ : E.L → ℕ)
    (V : BFr (sft E.fixC).L (sft E.fixC).Q) : BFr (ftW E σ).L (ftW E σ).Q :=
  ⟨Sum.elim V.c fun _ => false, Sum.elim V.a fun _ => false, V.x, V.z⟩

/-! ### Classical frames -/

/-- **The classical frame of `FT(E)`** with the faults `F` (both pictures, Lemma 14.5) after
the blocks of the locations `pre` of `E`, from the trivial frame. -/
noncomputable def clSft (E : STower.Circuit Out) (F : Site E.fixC.prog → Fault)
    (pre : List (E.L × Op E.Q)) :
    PSt (FQ E.fixC.prog) (Site E.fixC.prog) × PSt (FQ E.fixC.prog) (Site E.fixC.prog) :=
  STower.frun (ftBasis E.fixC.prog E.fixC.basis false) (ftHad E.fixC.prog E.fixC.had)
    (ftHad E.fixC.prog E.fixC.ph) F (pre.flatMap (blockProg E.fixC.prog)) 0

/-- The locations of `E` before `l`. -/
def preOf (E : STower.Circuit Out) (l : E.L) : List (E.L × Op E.Q) :=
  E.fixC.prog.takeWhile fun x => decide (x.1 ≠ l)

/-- **The readings of the preparations of the data block of a preparation of `E`**: at the
`i`-th preparation of the data block of the gadget of a preparation `l` of `q`, the classical
bit of the qubit before the block of `l` in the picture of the basis of `l` (first) and in the
other picture (second), each shifted by the error bits `ε` of the site. -/
noncomputable def prepRd (E : STower.Circuit Out) (σ : E.L → ℕ)
    (F : Site E.fixC.prog → Fault) (ε : Site E.fixC.prog → Bool × Bool) (l : E.L)
    (i : Fin 7) : Bool × Bool :=
  match opOf E.fixC l with
  | .prep q =>
    ((if E.fixC.basis l then (clSft E F (preOf E l)).2.v (dataQub E σ q i)
        else (clSft E F (preOf E l)).1.v (dataQub E σ q i)) +
        (ε (gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i))))).1,
      (if E.fixC.basis l then (clSft E F (preOf E l)).1.v (dataQub E σ q i)
        else (clSft E F (preOf E l)).2.v (dataQub E σ q i)) +
        (ε (gs E.fixC.prog l (Sum.inl (Sum.inl (0, Sum.inl i))))).2)
  | _ => (false, false)

/-- **The frame of the decoder built from a classical frame of `FT(E)`**: the cells of the
measurements carry the classical record of `F`, the cells of the preparations of the data
blocks their readings `QHam.prepRd`; the sign bits of the measurements of `E` are the classical
bits of the measured ancillas in the picture of the sign, those of the preparations of `E` the
second readings; the qubits carry the classical bits of the two pictures at the end. -/
noncomputable def clB (E : STower.Circuit Out) (σ : E.L → ℕ) (F : Site E.fixC.prog → Fault)
    (ε : Site E.fixC.prog → Bool × Bool) : BFr (ftW E σ).L (ftW E σ).Q where
  c := fun w => Sum.elim (crec (ftBasis E.fixC.prog E.fixC.basis false) (clSft E F E.fixC.prog))
      (fun _ => false) w +
    ∑ l : E.L, ∑ i : Fin 7, if prepCell E σ l i = w then (prepRd E σ F ε l i).1 else false
  a := fun w => (∑ l : E.L, ∑ i : Fin 7,
      if measCell E σ l i = w then
        (match measKind E l with
          | some false => (clSft E F E.fixC.prog).2.v (ancQub E σ l i)
          | some true => (clSft E F E.fixC.prog).1.v (ancQub E σ l i)
          | none => false)
      else false) +
    ∑ l : E.L, ∑ i : Fin 7, if prepCell E σ l i = w then (prepRd E σ F ε l i).2 else false
  x := fun u => F2.ofBool ((clSft E F E.fixC.prog).1.v u)
  z := fun u => F2.ofBool ((clSft E F E.fixC.prog).2.v u)

/-- **The classical frame of `E`** (both pictures) with the faults `G` after its locations
`pre`, from the trivial frame. -/
def clE (E : STower.Circuit Out) (G : E.L → Fault) (pre : List (E.L × Op E.Q)) :
    PSt E.Q E.L × PSt E.Q E.L :=
  STower.frun E.fixC.basis E.fixC.had E.fixC.ph G pre 0

/-- **The last location acting on `q` is outside `B`** (vacuous if no location acts on `q`). -/
def LastOut (E : STower.Circuit Out) (B : Finset E.L) (q : E.Q) : Prop :=
  ∀ (pre rest : List (E.L × Op E.Q)) (l : E.L) (op : Op E.Q),
    E.fixC.prog = pre ++ (l, op) :: rest → q ∈ op.supp → (∀ y ∈ rest, q ∉ y.2.supp) → l ∉ B

/-! ### The interfaces between the steps -/

/-- **Lemma 14.5 at every cut of the run.** The classical faults `G` of `E` are gauge faults
(Section 14.4.2) at the good locations, the gauge bit of a good measurement being the decoded
classical word of its measured ancilla in the picture of its sign; at every cut of the program
the invariants of Lemma 14.5 hold in both pictures (`CSSTower.Inv`, `STower.JInv`), with the
trackers run on the classical records of `F`; at the end, the data block of a qubit whose last
location is good decodes, in the tracked frame, to the bit of `E` in both pictures. -/
def RunInv (E : STower.Circuit Out) (Φ : Finset (Site E.fixC.prog))
    (F : Site E.fixC.prog → Fault) (G : E.L → Fault) : Prop :=
  (∀ x ∈ E.fixC.prog, x.1 ∉ badX E.fixC.nodup Φ →
    ∃ b, G x.1 = gaugeF (E.fixC.basis x.1) x.2 b) ∧
  (∀ (l : E.L) (q : E.Q), (l, Op.meas q) ∈ E.fixC.prog → l ∉ badX E.fixC.nodup Φ →
    G l = gaugeF (E.fixC.basis l) (Op.meas q) (dec fun i =>
      if E.fixC.basis l then
        (clSft E F E.fixC.prog).1.v ((Sum.inr (Sum.inl (l, 0)), i) : FQ E.fixC.prog)
      else (clSft E F E.fixC.prog).2.v ((Sum.inr (Sum.inl (l, 0)), i) : FQ E.fixC.prog))) ∧
  (∀ pre rest : List (E.L × Op E.Q), pre ++ rest = E.fixC.prog →
    Inv E.fixC.nodup E.fixC.basis Φ (fun s => (F s).1) rest (clE E G pre).1
        (clSft E F pre).1
        (trackS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
          (clSft E F E.fixC.prog).1.r (clSft E F E.fixC.prog).2.r pre (⟨0, 0⟩, ⟨0, 0⟩)).1 ∧
      Inv E.fixC.nodup (fun l => !E.fixC.basis l) Φ (fun s => (F s).2) rest (clE E G pre).2
        (clSft E F pre).2
        (trackS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
          (clSft E F E.fixC.prog).1.r (clSft E F E.fixC.prog).2.r pre (⟨0, 0⟩, ⟨0, 0⟩)).2 ∧
      JInv E.fixC.nodup Φ rest (clSft E F pre)
        (trackS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
          (clSft E F E.fixC.prog).1.r (clSft E F E.fixC.prog).2.r pre (⟨0, 0⟩, ⟨0, 0⟩)).1
        (trackS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
          (clSft E F E.fixC.prog).1.r (clSft E F E.fixC.prog).2.r pre (⟨0, 0⟩, ⟨0, 0⟩)).2) ∧
  ∀ q, LastOut E (badX E.fixC.nodup Φ) q →
    dec (CSSTower.bw (clSft E F E.fixC.prog).1 q +
        (trackS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
          (clSft E F E.fixC.prog).1.r (clSft E F E.fixC.prog).2.r E.fixC.prog
          (⟨0, 0⟩, ⟨0, 0⟩)).1.est q) = (clE E G E.fixC.prog).1.v q ∧
      dec (CSSTower.bw (clSft E F E.fixC.prog).2 q +
        (trackS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
          (clSft E F E.fixC.prog).1.r (clSft E F E.fixC.prog).2.r E.fixC.prog
          (⟨0, 0⟩, ⟨0, 0⟩)).2.est q) = (clE E G E.fixC.prog).2.v q

/-- **Readings that agree with a classical frame of `E`** outside the locations `B`: the
classical faults `G` are gauge faults outside `B`; at a preparation outside `B` the decoded
bit and sign bit are the bits of the qubit before the location in the picture of its basis
and in the other picture; at a measurement outside `B` the decoded bit is the classical record
and the gauge bit is the decoded sign bit; the data block of a qubit whose last location is
outside `B` decodes to its bits at the end. -/
def ReadOK (E : STower.Circuit Out) (B : Finset E.L)
    (D S : {l : E.L // IsLive E l} ⊕ E.Q → Bool) (G : E.L → Fault) : Prop :=
  (∀ x ∈ E.fixC.prog, x.1 ∉ B → ∃ b, G x.1 = gaugeF (E.fixC.basis x.1) x.2 b) ∧
  (∀ (l : E.L) (h : IsLive E l) (q : E.Q), (l, Op.prep q) ∈ E.fixC.prog → l ∉ B →
    D (.inl ⟨l, h⟩) = (if E.fixC.basis l then (clE E G (preOf E l)).2.v q
      else (clE E G (preOf E l)).1.v q) ∧
    S (.inl ⟨l, h⟩) = (if E.fixC.basis l then (clE E G (preOf E l)).1.v q
      else (clE E G (preOf E l)).2.v q)) ∧
  (∀ (l : E.L) (h : IsLive E l) (q : E.Q), (l, Op.meas q) ∈ E.fixC.prog → l ∉ B →
    D (.inl ⟨l, h⟩) = (if E.fixC.basis l then (clE E G E.fixC.prog).2.r l
      else (clE E G E.fixC.prog).1.r l) ∧
    G l = gaugeF (E.fixC.basis l) (Op.meas q) (S (.inl ⟨l, h⟩))) ∧
  ∀ q, LastOut E B q →
    D (.inr q) = (clE E G E.fixC.prog).1.v q ∧ S (.inr q) = (clE E G E.fixC.prog).2.v q

end QHam
