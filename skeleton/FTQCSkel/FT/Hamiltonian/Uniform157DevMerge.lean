/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.Uniform157DevRead

/-!
# Lemma 15.7: a classical frame of `E` as the binary frame of Pauli faults of `E`

Readings of the \*-decoder that agree with a classical frame of `E` outside the locations `B`
(`QHam.ReadOK`) are the decoded configuration and the sign bits of the binary frame of a
pattern of Pauli faults of `E`: trivial outside `B` and on the qubits of the location at every
location.

Outside `B` the classical fault is a gauge fault (Section 14.4.2), and the Pauli fault is
trivial at the location: `Z` (`X` in the basis `X`) after a preparation, and the same Pauli
operator on both sides of a measurement in its basis, chosen so that the sign bit of the
measurement is the gauge bit. In `B` the Pauli fault on the qubits of the location sets the
flip and the sign bit of the cell and the bits of the qubits after it at will; at the last
location of a qubit, to the readings of its data block.

## Main statements

* `QHam.exists_good_step`: a trivial Pauli fault realizes a gauge fault at one location.
* `QHam.exists_bad_step`: a Pauli fault on the qubits of a location realizes any step.
* `QHam.exists_gfr_of_readOK`: the readings are those of the binary frame of a pattern.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.63); Section 14.4.2.
-/

open Finset Matrix

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-- The bits of the two pictures of a classical frame as the `X` and `Z` bits of a binary
frame. -/
def bfv {Q L : Type} (s : PSt Q L × PSt Q L) : (Q → F2) × (Q → F2) :=
  (fun q => bf (s.1.v q), fun q => bf (s.2.v q))

-- SKEL unit=g15.ld_merge size=M route=cases on op and basis; pmat commutes with hkraus prep/meas
/-- **A gauge fault is realized by a trivial Pauli fault** (Section 14.4.2): at a location with
the classical gauge fault of bit `b`, a Pauli fault on its qubits, trivial at the location,
moves the binary frame of the classical frame `s` to that of the classical frame after the
location; the flip of the cell of a preparation or a measurement is the bit of the classical
frame in the picture of its basis, the sign bit of a preparation the bit in the other picture,
and the sign bit of a measurement the gauge bit. -/
theorem exists_good_step {Q L : Type} [Fintype Q] [DecidableEq Q] [DecidableEq L]
    (β h p d : Bool) (l : L) (op : Op Q) (b : Bool) (s : PSt Q L × PSt Q L) :
    ∃ g : GFault Q, IsTrivF (fun m => skraus β h p d op 0 m) g ∧
      g.xb ∈ supF (opSupp op) ∧ g.zb ∈ supF (opSupp op) ∧ g.xa ∈ supF (opSupp op) ∧
      g.za ∈ supF (opSupp op) ∧
      (gStep β h p op g (bfv s)).1 = bfv (fstepS β h p l op (gaugeF β op b) s) ∧
      (∀ q, op = Op.prep q →
        (gStep β h p op g (bfv s)).2.1 = (if β then s.2.v q else s.1.v q) ∧
          (gStep β h p op g (bfv s)).2.2 = (if β then s.1.v q else s.2.v q)) ∧
      (∀ q, op = Op.meas q →
        (gStep β h p op g (bfv s)).2.1 = (if β then s.2.v q else s.1.v q) ∧
          (gStep β h p op g (bfv s)).2.2 = b) ∧
      (isPM op = false →
        (gStep β h p op g (bfv s)).2.1 = false ∧ (gStep β h p op g (bfv s)).2.2 = false) := by
  sorry

-- SKEL unit=g15.ld_merge size=S route=xb/zb on the qubit set the sign bit; flip; xa/za after
/-- **A Pauli fault on the qubits of a location realizes any step**: any flip, any sign bit of a
preparation or a measurement, and any bits after the location that agree off its qubits with
those of the step without fault. -/
theorem exists_bad_step {Q : Type} [Fintype Q] [DecidableEq Q] (β h p : Bool) (op : Op Q)
    (w w' : (Q → F2) × (Q → F2)) (c a : Bool)
    (hw : ∀ q, q ∉ opSupp op → w'.1 q = (gStep β h p op (GFault.one Q) w).1.1 q ∧
      w'.2 q = (gStep β h p op (GFault.one Q) w).1.2 q)
    (ha : isPM op = false → a = false) :
    ∃ g : GFault Q, g.xb ∈ supF (opSupp op) ∧ g.zb ∈ supF (opSupp op) ∧
      g.xa ∈ supF (opSupp op) ∧ g.za ∈ supF (opSupp op) ∧ gStep β h p op g w = (w', c, a) := by
  sorry

-- SKEL unit=g15.ld_merge size=L route=G' along E.prog: exists_good_step off B, exists_bad_step in B
/-- **The readings are those of the binary frame of a pattern of Pauli faults of `E`**:
readings that agree with a classical frame of `E` outside the locations `B` are the decoded
configuration and the sign bits of the binary frame of a pattern of Pauli faults of `E`,
trivial at the locations outside `B` and on the qubits of the location at every location.
Every location of `E`, waits included, acts on prepared qubits (`hW`). -/
theorem exists_gfr_of_readOK (E : STower.Circuit Out) (hW : PrepFirstS ∅ E.prog)
    {B : Finset E.L} {D S : {l : E.L // IsLive E l} ⊕ E.Q → Bool} {G : E.L → Fault}
    (h : ReadOK E B D S G) :
    ∃ G' : E.L → GFault E.Q,
      (∀ x ∈ E.prog, (x.1 ∉ B → IsTrivF (idealK E x) (G' x.1)) ∧
        (G' x.1).xb ∈ supF (opSupp x.2) ∧ (G' x.1).zb ∈ supF (opSupp x.2) ∧
        (G' x.1).xa ∈ supF (opSupp x.2) ∧ (G' x.1).za ∈ supF (opSupp x.2)) ∧
      (gfr E G').sh 0 = (fun l => if h : IsLive E l then D (.inl ⟨l, h⟩) else false,
        fun q => if D (.inr q) then 1 else 0) ∧
      ∀ i, (gfr E G').sBit (live := IsLive E) i = S i := by
  sorry

end QHam
