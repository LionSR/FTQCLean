/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.RandomEC
import FTQCSkel.FT.LineCP5.RandomChoice
import FTQCSkel.FT.LineCP5.RandomConv
import FTQCSkel.FT.LineCP5.RandomRecord

/-!
# The lift of a spacetime stabilizer to the compact `FT(C)` of the `[[25, 1, 5]]` code

Gottesman, Section 15.8.3 (Lemma 15.7), in the Gram form needed for random outcomes, for the
distance-5 Bacon–Shor code of Section 15.2.2. A binary symplectic path of a CSS circuit `C`
avoiding a set `Ψ` of locations is lifted to a path of the compact `FT(C)` (`BS5Line.ftC`)
avoiding two fault paths whose bad locations lie in `Ψ`. Each block carries the bare logical
operator of the bits of its qubit, on the column and the row chosen for the next location
acting on it (`BS5Line.LineOK`); the gadgets act transversally, the EC gadgets change the
column and the row in a round without faults, and the blocks of the qubits of a location of
`Ψ` carry the trivial frame. The record flip of the lifted path has bare shape over the record
flip of the path of `C` (`BS5Line.BareFlip`), so that the decoder shifts by the latter.

The lifted path is trivial on every ancilla site before every location of a transversal
gadget: this is the condition under which it passes through the SWAP conversion of the line
(`CSSLine.spath_conv`).

## Main definitions

* `BS5Line.ancZ C`: the ancilla sites, before the locations of the transversal gadgets.

## Main statements

* `BS5Line.spath_zero_init`: for qubits prepared first the initial `Z` bits are irrelevant.
* `BS5Line.spath_ftC_zero`, `BS5Line.spath_ftC` (**the lift**).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Lemma 15.7), Section 14.1, Section 15.2.2 (p. 284).
-/

open Finset QCoh BS5Tower BS5Inj CSSLine
open CSSTower (Op Lnk Circuit wir)

namespace BS5Line

section Init

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

-- SKEL unit=g15.lr_walk size=M route=induction on P generalizing the set of untouched qubits
/-- **For qubits prepared first the initial `Z` bits are irrelevant**: a binary symplectic path
from bits without `X` part, along a program whose qubits are prepared first, gives a path from
the trivial bits with the same flips of the measurement records. -/
theorem spath_zero_init (β : L → Bool) (A : Finset L) (P : List (L × Op Q))
    (hP : ∀ q, FirstPrep P q) {z₀ : Q → F2} {w : Fr Q} {F : L → Bool}
    (h : SPath β (fun _ => false) (fun _ => false) A P (0, z₀) w F) :
    ∃ (w' : Fr Q) (F' : L → Bool),
      SPath β (fun _ => false) (fun _ => false) A P (0, 0) w' F' ∧ regRec P F' = regRec P F := by
  sorry

end Init

variable {Out : Type}

/-- **The ancilla sites before the transversal gadgets**: for a location of the gadget of a
location of `C`, the ancilla sites of all blocks; for a location of an EC gadget, no site. -/
def ancZ (C : Circuit Out) (y : Site C.prog × Op (C.Q × Fin 26)) : Finset (C.Q × Fin 26) :=
  match y.1 with
  | Sum.inl _ => ∅
  | Sum.inr _ => univ.image fun q => (q, (0 : Fin 26))

-- SKEL unit=g15.lr_walk size=L route=exists_lineOK; induction on C.prog with EncAt on each block
/-- **The lift of a path to the compact `FT(C)`, from the trivial bits.** Let `C` be a CSS
circuit whose qubits are prepared first, `Ψ` a set of its locations, and `A`, `A'` two fault
paths of `FT(C)` whose bad locations (Procedure 14.1 with `t = 2`) lie in `Ψ`. A binary
symplectic path of `C` from the trivial bits avoiding `Ψ` lifts to a path of the compact
`FT(C)` from the trivial bits avoiding `A ∪ A'`, trivial on the ancilla sites before every
location of a transversal gadget, whose record flip has bare shape over that of the path of
`C`. -/
theorem spath_ftC_zero (C : Circuit Out) (hC : ∀ q, FirstPrep C.prog q) (Ψ : Finset C.L)
    (A A' : Finset (ftC false C).L)
    (hΨ : (wir C.nodup).bad (Le := ELab) (Lg := fun _ => Pos) 2 A ∪
      (wir C.nodup).bad (Le := ELab) (Lg := fun _ => Pos) 2 A' ⊆ Ψ)
    {w : Fr C.Q} {F : C.L → Bool}
    (h : SPath C.basis (fun _ => false) (fun _ => false) Ψ C.prog (0, 0) w F) :
    ∃ (w' : Fr (C.Q × Fin 26)) (F' : (ftC false C).L → Bool),
      SPathZ (ftC false C).basis (fun _ => false) (fun _ => false)
        (A ∪ A' : Finset (ftC false C).L) (ancZ C) (ftC false C).prog (0, 0) w' F' ∧
        BareFlip C (regRec (L := (ftC false C).L) (ftC false C).prog F') (regRec C.prog F) := by
  sorry

-- SKEL unit=g15.lr_walk size=S route=spath_zero_init, then spath_ftC_zero
/-- **The lift of a path to the compact `FT(C)`** (Lemma 15.7 in Gram form for the
`[[25, 1, 5]]` code): as `BS5Line.spath_ftC_zero`, for a path of `C` from bits without `X`
part. -/
theorem spath_ftC (C : Circuit Out) (hC : ∀ q, FirstPrep C.prog q) (Ψ : Finset C.L)
    (A A' : Finset (ftC false C).L)
    (hΨ : (wir C.nodup).bad (Le := ELab) (Lg := fun _ => Pos) 2 A ∪
      (wir C.nodup).bad (Le := ELab) (Lg := fun _ => Pos) 2 A' ⊆ Ψ)
    {z₀ : C.Q → F2} {w : Fr C.Q} {F : C.L → Bool}
    (h : SPath C.basis (fun _ => false) (fun _ => false) Ψ C.prog (0, z₀) w F) :
    ∃ (w' : Fr (C.Q × Fin 26)) (F' : (ftC false C).L → Bool),
      SPathZ (ftC false C).basis (fun _ => false) (fun _ => false)
        (A ∪ A' : Finset (ftC false C).L) (ancZ C) (ftC false C).prog (0, 0) w' F' ∧
        BareFlip C (regRec (L := (ftC false C).L) (ftC false C).prog F') (regRec C.prog F) := by
  sorry

end BS5Line
