/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Attempts.CSSAttempts
import FTQCLean.FT.Threshold.CSSCircuit.SelectFixedEnds
import FTQCLean.FT.Threshold.Postselection.PostSelectTransport

/-!
# The simulation of a circuit with selected attempts at fixed choices: sites and qubits

At fixed choices `c` a circuit `D` with selected attempts is a circuit `D^c` without choices
(`CSSTower.SelectCircuit.fix`): the same locations, acting on renamed qubits, with links that
correspond to those of `D` (`CSSTower.SelectCircuit.fixLink`). This file names the
correspondences between the simulation `FT(D)` with encoded choices (`AGP.Compile.ftS`) and the
simulation `FT(D^c)` (`AGP.Compile.ft`), which the level reduction of a circuit with selected
attempts compares (P. Aliferis, D. Gottesman and J. Preskill, §8.3):

* the sites (`AGP.Compile.fixSiteEquiv`) and the ancilla instances
  (`AGP.Compile.fixInstEquiv`): the EC gadget of a link of `D` is that of the corresponding link
  of `D^c`, and the gadget of a location is the gadget of the same location;
* the qubits (`AGP.Compile.fixQEquiv`): the data block of a qubit is the data block of the same
  qubit, and the ancilla blocks of an EC gadget are those of the corresponding link;
* the renaming of the data blocks along a renaming of the qubits of `D`
  (`AGP.Compile.encPerm`), which the encoded moves of `FT(D)` make;
* the decoder of `FT(D)` at fixed choices (`AGP.Compile.decRSWith`): its moves are those of the
  choices `c`, rather than those made on the decoded records;
* encoded choices of `FT(D)` agreeing with `c` (`AGP.Compile.EncCompat`).

## Main definitions

* `AGP.Compile.encPerm`, `AGP.Compile.fixSiteEquiv`, `AGP.Compile.fixInstEquiv`,
  `AGP.Compile.fixQEquiv`: the correspondences.
* `AGP.Compile.trackSWith`, `AGP.Compile.decRSWith`: the decoder at fixed choices.
* `AGP.Compile.EncCompat`: encoded choices agreeing with choices of `D`.

## Main statements

* `AGP.Compile.exists_lookup_fixAux`: a location of `D^c` is the location of `D` on renamed
  qubits.
* `AGP.Compile.gadLen_lookup_fix`, `AGP.Compile.isPrepAt_fix`: the gadgets of `FT(D)` and
  `FT(D^c)` have the same shape.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6, Section 12.3.
-/

namespace AGP

namespace Compile

open CSSTower (FQ Lnk SelectCircuit Select Choice TrSt)

/-! ### Renaming the data blocks -/

section Enc

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × CSSTower.Op Q))

/-- **The renaming of the data blocks of `FT(D)` along a renaming `π` of the qubits of `D`**: the
data block of `q` becomes that of `π q`, and the ancilla blocks stay. -/
def encPerm (π : Equiv.Perm Q) : Equiv.Perm (FQ P) :=
  Equiv.prodCongr (Equiv.sumCongr π (Equiv.refl _)) (Equiv.refl _)

@[simp]
theorem encPerm_data (π : Equiv.Perm Q) (q : Q) (i : Fin 7) :
    encPerm P π (Sum.inl q, i) = (Sum.inl (π q), i) :=
  rfl

@[simp]
theorem encPerm_anc (π : Equiv.Perm Q) (b : (L × Fin 3) ⊕ (Lnk P × Bool × Fin 3)) (i : Fin 7) :
    encPerm P π (Sum.inr b, i) = (Sum.inr b, i) :=
  rfl

end Enc

/-! ### The decoder at fixed choices -/

section Decoder

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × CSSTower.Op Q))
  (sel : L → List (Select Q L)) (β : L → Bool) (c : Choice Q L)

/-- **The decoders after the move of the fixed choice `c`** of `g`: the estimated frames of its
slot become those of the attempt `c g`, in both pictures. -/
def trMoveWith (t : TrSt Q L × TrSt Q L) (g : Select Q L) : TrSt Q L × TrSt Q L :=
  let ps := g.slot.zip (g.blk (c g))
  (⟨Select.moveV ps t.1.est t.1.est, t.1.reg⟩, ⟨Select.moveV ps t.2.est t.2.est, t.2.reg⟩)

/-- The decoders of both pictures through the part of `FT(D)` replacing a location, followed by
the moves of the fixed choices made after it. -/
def trStepSWith (r : Site P → Bool) (t : TrSt Q L × TrSt Q L) (x : L × CSSTower.Op Q) :
    TrSt Q L × TrSt Q L :=
  (sel x.1).foldl (trMoveWith c) (trStep P .X β r t.1 x, trStep P .Z β r t.2 x)

/-- **The decoder of `FT(D)` at the fixed choices `c`**, in both pictures, on the record `r` of
`FT(D)`. -/
def trackSWith (r : Site P → Bool) : TrSt Q L × TrSt Q L :=
  P.foldl (trStepSWith P sel β c r) (⟨0, 0⟩, ⟨0, 0⟩)

/-- **The record of `D` decoded from the record `r` of `FT(D)` at the fixed choices `c`.** -/
def decRSWith (r : Site P → Bool) : L → Bool :=
  regOf β (trackSWith P sel β c r).1 (trackSWith P sel β c r).2

end Decoder

/-! ### Sites, instances and qubits at fixed choices -/

section Fix

variable {Out : Type} {D : SelectCircuit Out} (c : Choice D.Q D.L)

/-- **A location of `D` at fixed choices is the location of `D` on renamed qubits.** -/
theorem exists_lookup_fixAux (xs : List (D.L × CSSTower.Op D.Q)) (j : D.L) :
    ∃ π : Equiv.Perm D.Q, (D.fixAux c xs).lookup j =
      (xs.lookup j).map fun op => op.map π π.injective := by
  induction xs with
  | nil => exact ⟨Equiv.refl _, rfl⟩
  | cons x xs ih =>
    obtain ⟨π, hπ⟩ := ih
    by_cases h : j = x.1
    · refine ⟨CSSTower.renSwaps (D.movesOf c (x :: xs)), ?_⟩
      simp only [SelectCircuit.fixAux, List.lookup, h, beq_self_eq_true, Option.map_some]
    · refine ⟨π, ?_⟩
      simp only [SelectCircuit.fixAux, List.lookup, beq_false_of_ne h]
      exact hπ

/-- The gadgets of `FT(D)` and `FT(D^c)` at a location have the same length. -/
theorem gadLen_lookup_fix (j : D.L) :
    gadLen (D.prog.lookup j) = gadLen ((D.fix c).prog.lookup j) := by
  obtain ⟨π, hπ⟩ := exists_lookup_fixAux c D.prog j
  change gadLen (D.prog.lookup j) = gadLen ((D.fixAux c D.prog).lookup j)
  rw [hπ]
  rcases D.prog.lookup j with _ | (_ | _ | _ | _) <;> rfl

/-- A location of `D^c` is a preparation exactly when the location of `D` is. -/
theorem isPrepAt_fix (j : D.L) : isPrepAt (D.fix c).prog j = isPrepAt D.prog j := by
  obtain ⟨π, hπ⟩ := exists_lookup_fixAux c D.prog j
  change isPrepAt (D.fixAux c D.prog) j = isPrepAt D.prog j
  unfold isPrepAt
  rw [hπ]
  rcases D.prog.lookup j with _ | (_ | _ | _ | _) <;> rfl

variable (hS : D.IsSwitched) (hG : D.ChoiceGap)

/-- **The sites of `FT(D)` and `FT(D^c)`**: the EC gadget of a link of `D` is that of the
corresponding link of `D^c`, and the gadget of a location is the gadget of the same location. -/
def fixSiteEquiv : Site D.prog ≃ Site (D.fix c).prog :=
  PSDag.siteEquiv (SelectCircuit.fixLink c hS hG) fun j => finCongr (gadLen_lookup_fix c j)

@[simp]
theorem fixSiteEquiv_ec (k : Lnk D.prog) (e : Fin 142) :
    fixSiteEquiv c hS hG (DagExRec.Site.ec k e) =
      DagExRec.Site.ec (SelectCircuit.fixLink c hS hG k) e :=
  rfl

@[simp]
theorem fixSiteEquiv_gad (j : D.L) (g : Fin (gadLen (D.prog.lookup j))) :
    fixSiteEquiv c hS hG (DagExRec.Site.gad j g) =
      DagExRec.Site.gad j (finCongr (gadLen_lookup_fix c j) g) :=
  rfl

/-- **The ancilla instances of `FT(D)` and `FT(D^c)`**: the ancillas of the EC gadget of a link of
`D` are those of the corresponding link of `D^c`, and the ancilla of the gadget of a preparation
that of the same preparation. -/
def fixInstEquiv : AInst D.prog ≃ AInst (D.fix c).prog :=
  PSDag.instEquiv (SelectCircuit.fixLink c hS hG) fun j =>
    Equiv.subtypeEquivProp (by rw [isPrepAt_fix c j])

/-- **The qubits of `FT(D)` and `FT(D^c)`**: the data block of a qubit is the data block of the
same qubit, the blocks of the gadget of a location those of the same location, and the ancilla
blocks of the EC gadget of a link of `D` those of the corresponding link of `D^c`. -/
def fixQEquiv : FQ D.prog ≃ FQ (D.fix c).prog :=
  Equiv.prodCongr (Equiv.sumCongr (Equiv.refl D.Q) (Equiv.sumCongr (Equiv.refl _)
    (Equiv.prodCongr (SelectCircuit.fixLink c hS hG) (Equiv.refl _)))) (Equiv.refl _)

@[simp]
theorem fixQEquiv_data (q : D.Q) (i : Fin 7) :
    fixQEquiv c hS hG (Sum.inl q, i) = (Sum.inl q, i) :=
  rfl

@[simp]
theorem fixQEquiv_gadBlk (l : D.L) (n : Fin 3) (i : Fin 7) :
    fixQEquiv c hS hG (Sum.inr (Sum.inl (l, n)), i) = (Sum.inr (Sum.inl (l, n)), i) :=
  rfl

@[simp]
theorem fixQEquiv_ecBlk (k : Lnk D.prog) (h : Bool) (n : Fin 3) (i : Fin 7) :
    fixQEquiv c hS hG (Sum.inr (Sum.inr (k, h, n)), i) =
      (Sum.inr (Sum.inr (SelectCircuit.fixLink c hS hG k, h, n)), i) :=
  rfl

variable (zf : Lnk D.prog → Bool) in
/-- **Encoded choices agreeing with the choices `c` of `D`**: the encoded choice of every choice
of `D` (`AGP.Compile.encSel`) takes the attempt that `c` takes. -/
def EncCompat (c' : Choice (FQ D.prog) (Site D.prog)) : Prop :=
  ∀ x ∈ D.prog, ∀ g ∈ D.sel x.1, (c' (encSel D.prog D.sel D.basis zf x g)).val = (c g).val

end Fix

end Compile

end AGP
