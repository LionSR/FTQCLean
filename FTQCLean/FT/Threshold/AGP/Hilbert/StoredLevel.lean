/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Hilbert.KeptBlocks
import FTQCLean.FT.Threshold.CSSCircuit.RoutedFrameStore
import FTQCLean.FT.ExRec.Hilbert.Memory.ReMem

/-!
# The levels of the AGP tower with Pauli frames and stored records

The level `k + 1` of the AGP tower is the circuit with classical control of `FT(D)` with attempts
(`AGP.Compile.ftN`, `D` the level `k`), whose memory is the record of its locations. To compare
it with the level `k` as a compiled level with frames (Definition 10.6 with the frames of
Section 12.5.2), its memory is extended:

* a Pauli frame on its qubits, moved location by location (`CSSTower.frLoc`); the last location
  of the EC gadget of a link adds to the frame of the data block the corrections of the syndromes
  of the bits stored by the measurements of its two ancillas (`AGP.Compile.ecCorrQ`), as the
  decoder of `FT(D)` updates its estimate (`AGP.Compile.trEC`);
* the record of `D`, stored when the gadget of a measurement of `D` ends, as the decoding of the
  bits stored by its measurements (`AGP.Compile.measRec`), as the decoder of `FT(D)` decodes the
  measured word with its estimate (`AGP.Compile.trGad`).

The encoded choices of `FT(D)` (`AGP.Compile.encSel`) read the record of `D` decoded from the
whole record of `FT(D)`; in the circuit with the stored record they read the stored record
(`AGP.Compile.encSelSt`). The choices of the attempts (`AGP.Compile.attSel`) read the record of
the verifiers of their attempts, as before.

## Main definitions

* `AGP.Compile.encSelSt`, `AGP.Compile.ftNSt`: the choices on the stored record.
* `AGP.Compile.FMem`: raw records, frame and stored records.
* `AGP.Compile.ecCorrQ`, `AGP.Compile.measRec`: the correction at the end of an EC gadget and the
  stored word of a measurement gadget.
* `AGP.Compile.fLoc`, `AGP.Compile.fUpd`: the location and the update of the memory.
* `AGP.Compile.fC₀`: **the circuit with frames and stored records**, with its view `fView₀`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 10.6, Sections 12.5.2, 14.3.3; P. Aliferis, D. Gottesman and
J. Preskill, arXiv:quant-ph/0504218, §§5, 8.2, 8.3.
-/

open Finset Matrix

namespace AGP

namespace Compile

open CSSTower (SelectCircuit FQ Lnk Select SP RLoc)
open HilbertStrip

variable {Out : Type}

/-! ### The choices on the stored record -/

section Stored

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × CSSTower.Op Q))
  (sel : L → List (Select Q L)) (β : L → Bool) (zf : Lnk P → Bool)

/-- **The encoded choice of `g` made after `x`, on the stored record `d` of `D`**: the blocks of
`encSel`, the attempt `i` accepted when `g` accepts it on `d`. -/
def encSelSt (x : L × CSSTower.Op Q) (d : L → Bool) (g : Select Q L) :
    Select (FQ P) (Site P) where
  N := g.N
  blk i := encBlk P (g.blk i)
  checks := encChecks P β zf x
  acc i _ := g.acc i d
  acc_congr _ _ _ _ := rfl
  slot := encBlk P g.slot

/-- The choices of `FT(D)` made after the site `s`, on the stored record `d`. -/
def ftSelSt (d : L → Bool) (s : Site P) : List (Select (FQ P) (Site P)) :=
  P.flatMap fun x => if ((blockProg P β zf x).getLast?.map Prod.fst) = some s then
    (sel x.1).map (encSelSt P β zf x d) else []

end Stored

/-- **`FT(D)` with attempts, its encoded choices read on the stored record `d` of `D`.** -/
noncomputable def ftNSt (D : SelectCircuit Out) (zf : Lnk D.prog → Bool) (M : ℕ)
    (d : D.L → Bool) : SelectCircuit Out :=
  { ftN D zf M with sel := selN M D.basis (ftSelSt D.prog D.sel D.basis zf d) }

/-! ### The circuit with frames and stored records -/

section Circuit

variable (D : SelectCircuit Out) (zf : Lnk D.prog → Bool) (M : ℕ)

/-- **The memory of the level with frames**: the record of `FT(D)` with attempts, a Pauli frame on
its qubits, and the stored record of `D`. -/
abbrev FMem : Type :=
  ((ftN D zf M).L → Bool) × SP (ftN D zf M).Q × (D.L → Bool)

variable {D M}

/-- The link whose EC gadget ends with the label `l`: its local location `141`. -/
def ecLastOf : LN D.prog M → Option (Lnk D.prog)
  | Sum.inl (Sum.inl (k, p)) => if p.val.1.val = 141 then some k else none
  | _ => none

/-- The measurement of `D` whose gadget ends with the label `l`: its local location `6`. -/
def measLastOf : LN D.prog M → Option (D.L × D.Q)
  | Sum.inl (Sum.inr ⟨j, p⟩) =>
    match D.prog.lookup j with
    | some (.meas q) => if p.val.1.val = 6 then some (j, q) else none
    | _ => none
  | _ => none

/-- The data qubit `i` of the qubit `q` of `D` in `FT(D)` with attempts. -/
abbrev dataQN (q : D.Q) (i : Fin 7) : QN D.prog M :=
  Sum.inl (Sum.inl q, i)

/-- The qubit `i` of the ancilla `h` (`|0̄⟩` for `false`, `|+̄⟩` for `true`) of the EC gadget of
`k` that its data block meets. -/
abbrev ancQ (k : Lnk D.prog) (h : Bool) (i : Fin 7) : QN D.prog M :=
  Sum.inl (CSSTower.eb k h 0, i)

/-- The word of the bits stored in one part of the frame on a block of seven qubits. -/
def wordOf (x : QN D.prog M → F2) (f : Fin 7 → QN D.prog M) : CSSTower.W7 :=
  fun i => decide (x (f i) = 1)

variable (M) in
/-- The correction `w` on the data block of `q`, zero elsewhere. -/
def corrOn (q : D.Q) (w : CSSTower.W7) : QN D.prog M → F2
  | Sum.inl (Sum.inl q', i) => if q' = q then F2.ofBool (w i) else 0
  | _ => 0

/-- **The correction at the end of the EC gadget of `k`**: the `X` part of the frame of the data
block gets the correction of the syndrome of the bits stored by the `Z` measurements of the
`|+̄⟩` ancilla, the `Z` part that of the bits stored by the `X` measurements of the `|0̄⟩` ancilla
(as `AGP.Compile.trEC` in the two pictures). -/
def ecCorrQ (k : Lnk D.prog) (v : SP (QN D.prog M)) : SP (QN D.prog M) :=
  (v.1 + corrOn M k.val.2 (CSSTower.corr (CSSTower.syn (wordOf v.2 (ancQ k true)))),
    v.2 + corrOn M k.val.2 (CSSTower.corr (CSSTower.syn (wordOf v.1 (ancQ k false)))))

/-- **The word stored by the measurement gadget of the basis `b` on `q`**: the bits stored in the
`Z` part of its data block for `Z`, in the `X` part for `X`. -/
def measRec (b : Bool) (q : D.Q) (v : SP (QN D.prog M)) : CSSTower.W7 :=
  wordOf (if b then v.1 else v.2) (dataQN q)

/-- **The frame after the label `l`, corrected**: at the end of the EC gadget of a link, the
correction of its syndromes added (`ecCorrQ`); unchanged otherwise. -/
def corrOf (l : LN D.prog M) (v : SP (QN D.prog M)) : SP (QN D.prog M) :=
  match ecLastOf l with
  | some k => ecCorrQ k v
  | none => v

/-- **The stored record after the label `l`**: at the end of the gadget of a measurement `j` of
`D` on `q`, the decoding of the word stored in the data block of `q` is stored at `j`. -/
def storeOf (l : LN D.prog M) (v : SP (QN D.prog M)) (d : D.L → Bool) : D.L → Bool :=
  match measLastOf l with
  | some (j, q) => Function.update d j (CSSTower.dec (measRec (D.basis j) q v))
  | none => d

variable (D M) (h2 : 2 ≤ (ftN D zf M).prog.length)

/-- **The location of the level with frames** at `x` from the memory `m`: the routed location of
`FT(D)` with attempts, its encoded choices read on the stored record. -/
noncomputable def fLoc (x : Fin ((ftN D zf M).prog.length - 2 + 2)) (m : FMem D zf M) :
    RLoc (ftN D zf M).Q :=
  (ftNSt D zf M m.2.2).rloc h2 x m.1

/-- The outcome bit of an outcome of `x`. -/
noncomputable def fBit (x : Fin ((ftN D zf M).prog.length - 2 + 2)) :
    ((ftN D zf M).routedCM (Out := Out) h2).O x → Bool :=
  ((ftN D zf M).rview h2).bit x

/-- **The update of the memory** at `x` with the outcome `o`: the record as in `routedCM`; the
frame moved through the location (`CSSTower.frLoc`) and corrected (`corrOf`); the record of `D`
stored at the end of the gadget of a measurement (`storeOf`). -/
noncomputable def fUpd (x : Fin ((ftN D zf M).prog.length - 2 + 2)) (m : FMem D zf M)
    (o : ((ftN D zf M).routedCM (Out := Out) h2).O x) : FMem D zf M :=
  let l := ((ftN D zf M).locAt h2 x).1
  let v := corrOf l (CSSTower.frLoc (fLoc D zf M h2 x m) (fBit D zf M h2 x o) m.2.1)
  (((ftN D zf M).routedCM h2).upd x m.1 o, v, storeOf l v m.2.2)

theorem swMat_conjTranspose_mul {Q : Type} [Fintype Q] [DecidableEq Q] (sw : Option (Q × Q)) :
    (CSSTower.swMat sw)ᴴ * CSSTower.swMat sw = 1 := by
  cases sw with
  | none => rw [CSSTower.swMat, Matrix.conjTranspose_one, Matrix.one_mul]
  | some p => exact CSSTower.swap_conjTranspose_mul p.1 p.2

/-- **The level with frames and stored records**: the locations of `FT(D)` with attempts, the
memory `FMem`, the readout of `D` on the stored record. -/
noncomputable def fC₀ : CMCircuit ((ftN D zf M).prog.length - 2) ((ftN D zf M).Q → F2)
    (FMem D zf M) Out :=
  ((ftN D zf M).routedCM h2).reMem (fun x m o => (fLoc D zf M h2 x m).kraus (fBit D zf M h2 x o))
    (fun _ _ => CSSTower.KFam.isProj_mul_unitary (CSSTower.isProj_baseKraus _ _)
      (swMat_conjTranspose_mul _))
    (fUpd D zf M h2) (0, 0, 0) fun m _ => D.readout m.2.2

/-- **The view of the level with frames**: its locations are `fLoc`. -/
noncomputable def fView₀ : (fC₀ D zf M h2 (Out := Out)).RView where
  loc := fLoc D zf M h2
  bit := fBit D zf M h2
  gate_eq _ _ _ := rfl

end Circuit

end Compile

end AGP
