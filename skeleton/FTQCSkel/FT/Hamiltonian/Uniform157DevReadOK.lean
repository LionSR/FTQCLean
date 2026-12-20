/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.Uniform157DevRead

/-!
# Lemma 15.7: the readings of the decoder on a classical frame

The \*-decoder reads, from the frame `QHam.clB` built from a classical frame of `FT(E)` with
faults `F` and error bits `ε` on the sites of `Φ`, what Lemma 14.5 says about the classical
frame: if Lemma 14.5 holds at every cut of the run (`QHam.RunInv`), the readings agree with the
classical frame of `E` with the gauge faults at the good locations (`QHam.ReadOK`).

At a measurement of `E` the decoder reads the record decoded by the tracker, which is the
record of `E`. At a preparation of `E` it reads the classical bits of the data block before the
gadget, shifted by the error bits of the preparations of the data block; one fault in the
extended rectangle of a good location leaves the leading error correction fault-free, so the
data block is then a codeword and the shift of weight at most one does not change its
decoding. At the end it reads the data blocks of the qubits.

## Main statements

* `QHam.recS_clB`: the record read from the frame is the classical record.
* `QHam.trk_clB`, `QHam.decP_clB`: the trackers read the classical records.
* `QHam.read_clB`: the readings of the blocks of the decoder.
* `QHam.prepRd_dec`: the readings of a good preparation.
* `QHam.readOK_clB`: the readings agree with the classical frame of `E`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.63); Lemma 14.5; Section 14.4.2.
-/

open Finset Matrix

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-- **The trackers of Lemma 14.5** on the classical records of the faults `F`, the X tracker on
the record of the X picture and the Z tracker on that of the Z picture, along the locations
`xs`. -/
noncomputable def trkC (E : STower.Circuit Out) (F : Site E.fixC.prog → Fault)
    (xs : List (E.L × Op E.Q)) : TrSt E.Q E.L × TrSt E.Q E.L :=
  trackS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false (clSft E F E.fixC.prog).1.r
    (clSft E F E.fixC.prog).2.r xs (⟨0, 0⟩, ⟨0, 0⟩)

-- SKEL unit=g15.ld_read size=S route=regRec_of_mem / regRec_apply_of_notMeas; frun writes r at meas
/-- **The record read from the frame of a classical frame is the classical record**: the
cells of the measurements carry the classical record, and the records vanish elsewhere. -/
theorem recS_clB (E : STower.Circuit Out) (σ : E.L → ℕ) (F : Site E.fixC.prog → Fault)
    (ε : Site E.fixC.prog → Bool × Bool) :
    recS E σ ((clB E σ F ε).sh 0) =
      crec (ftBasis E.fixC.prog E.fixC.basis false) (clSft E F E.fixC.prog) := by
  sorry

/-- **The trackers on the frame of a classical frame** are the trackers of Lemma 14.5. -/
theorem trk_clB (E : STower.Circuit Out) (σ : E.L → ℕ) (F : Site E.fixC.prog → Fault)
    (ε : Site E.fixC.prog → Bool × Bool) (xs : List (E.L × Op E.Q)) :
    trackS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
        (recS E σ ((clB E σ F ε).sh 0)) (recS E σ ((clB E σ F ε).sh 0)) xs (⟨0, 0⟩, ⟨0, 0⟩) =
      trkC E F xs := by
  rw [recS_clB, trkC]
  refine (trackS_congr E.fixC.had E.fixC.ph E.fixC.basis (fun s hs => ?_) (fun s hs => ?_) xs
    _).symm <;> dsimp only [crec] <;> split
  · exact absurd (hs.symm.trans ‹_›) Bool.false_ne_true
  · rfl
  · rfl
  · exact absurd hs ‹_›

/-- **The decoded record of the frame of a classical frame** is the record decoded by the
trackers of Lemma 14.5 along the program. -/
theorem decP_clB (E : STower.Circuit Out) (σ : E.L → ℕ) (F : Site E.fixC.prog → Fault)
    (ε : Site E.fixC.prog → Bool × Bool) (l : E.L) :
    decP E σ ((clB E σ F ε).sh 0) l =
      if E.fixC.basis l then (trkC E F E.fixC.prog).2.reg l
      else (trkC E F E.fixC.prog).1.reg l := by
  have h := trk_clB E σ F ε E.fixC.prog
  simp only [decP, decRecS]
  rw [← h]
  rfl

-- SKEL unit=g15.ld_read size=M route=unfold Dread, Sread, starFam, liveDec, liveEst, word; trk_clB
/-- **The readings of the blocks of the decoder on the frame of a classical frame**: at a
preparation of `E`, the decoding of its readings `QHam.prepRd` in the frames tracked before it;
at a measurement, the decoded record and the decoding of the classical word of its measured
ancilla in the picture of its sign; at the data block of a qubit, the decoding of the classical
words of the block at the end in the frames tracked along the program. -/
theorem read_clB (E : STower.Circuit Out) (σ : E.L → ℕ) (F : Site E.fixC.prog → Fault)
    (ε : Site E.fixC.prog → Bool × Bool) :
    (∀ (l : E.L) (h : IsLive E l) (q : E.Q), (l, Op.prep q) ∈ E.fixC.prog →
      Dread E σ (clB E σ F ε) (.inl ⟨l, h⟩) = dec (fun i => (prepRd E σ F ε l i).1 +
        (if E.fixC.basis l then (trkC E F (preOf E l)).2 else (trkC E F (preOf E l)).1).est q i) ∧
      Sread E σ (clB E σ F ε) (.inl ⟨l, h⟩) = dec (fun i => (prepRd E σ F ε l i).2 +
        (if E.fixC.basis l then (trkC E F (preOf E l)).1 else (trkC E F (preOf E l)).2).est q i))
      ∧
    (∀ (l : E.L) (h : IsLive E l) (q : E.Q), (l, Op.meas q) ∈ E.fixC.prog →
      Dread E σ (clB E σ F ε) (.inl ⟨l, h⟩) =
        (if E.fixC.basis l then (trkC E F E.fixC.prog).2.reg l
          else (trkC E F E.fixC.prog).1.reg l) ∧
      Sread E σ (clB E σ F ε) (.inl ⟨l, h⟩) = dec fun i =>
        if E.fixC.basis l then (clSft E F E.fixC.prog).1.v (ancQub E σ l i)
        else (clSft E F E.fixC.prog).2.v (ancQub E σ l i)) ∧
    ∀ q : E.Q,
      Dread E σ (clB E σ F ε) (.inr q) =
        dec (CSSTower.bw (clSft E F E.fixC.prog).1 q + (trkC E F E.fixC.prog).1.est q) ∧
      Sread E σ (clB E σ F ε) (.inr q) =
        dec (CSSTower.bw (clSft E F E.fixC.prog).2 q + (trkC E F E.fixC.prog).2.est q) := by
  sorry

-- SKEL unit=g15.ld_read size=M route=Inv at the cut preOf l: Near, Exact if LeadClean; part_excl
/-- **The readings of a good preparation** (the one-fault argument of Lemma 14.5): the
readings of the preparations of the data block of a preparation outside the bad locations,
corrected by the frames tracked before it, decode to the bits of the qubit in the classical
frame of `E` before it. The error bits of the preparations of the data block are supported on
the faulty sites, of which the extended rectangle of a good location has at most one; with one
of them, the leading error correction is fault-free and the data block is a codeword. -/
theorem prepRd_dec (E : STower.Circuit Out) (σ : E.L → ℕ) {Φ : Finset (Site E.fixC.prog)}
    {F : Site E.fixC.prog → Fault} {ε : Site E.fixC.prog → Bool × Bool} {G : E.L → Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) (hε : ∀ s, s ∉ Φ → ε s = (false, false))
    (hG : RunInv E Φ F G) {l : E.L} {q : E.Q} (hl : (l, Op.prep q) ∈ E.fixC.prog)
    (hb : l ∉ badX E.fixC.nodup Φ) :
    dec (fun i => (prepRd E σ F ε l i).1 +
        (if E.fixC.basis l then (trkC E F (preOf E l)).2 else (trkC E F (preOf E l)).1).est q i) =
      (if E.fixC.basis l then (clE E G (preOf E l)).2.v q else (clE E G (preOf E l)).1.v q) ∧
    dec (fun i => (prepRd E σ F ε l i).2 +
        (if E.fixC.basis l then (trkC E F (preOf E l)).1 else (trkC E F (preOf E l)).2).est q i) =
      (if E.fixC.basis l then (clE E G (preOf E l)).1.v q else (clE E G (preOf E l)).2.v q) := by
  sorry

-- SKEL unit=g15.ld_read size=M route=read_clB, prepRd_dec, RunInv at the end (Inv record clause)
/-- **The readings of the frame of a classical frame agree with the classical frame of `E`**
(Lemma 14.5 read by the \*-decoder): if Lemma 14.5 holds at every cut of the run with the faults
`F` on `Φ`, the readings of `QHam.clB` agree with the classical frame of `E` with the faults
`G` outside the bad locations. -/
theorem readOK_clB (E : STower.Circuit Out) (σ : E.L → ℕ) {Φ : Finset (Site E.fixC.prog)}
    {F : Site E.fixC.prog → Fault} {ε : Site E.fixC.prog → Bool × Bool} {G : E.L → Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) (hε : ∀ s, s ∉ Φ → ε s = (false, false))
    (hG : RunInv E Φ F G) :
    ReadOK E (badX E.fixC.nodup Φ) (Dread E σ (clB E σ F ε)) (Sread E σ (clB E σ F ε)) G := by
  sorry

end QHam
