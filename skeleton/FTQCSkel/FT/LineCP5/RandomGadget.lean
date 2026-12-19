/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BaconShor5Line
import FTQCLean.FT.Tower.CoherentCliffordLiftPieces

/-!
# Bare logical operators through the transversal gadgets of the `[[25, 1, 5]]` code

Gottesman, Section 15.8.3 (Lemma 15.7) for the distance-5 Bacon–Shor code of Section 15.2.2.
The lifting step of Lemma 15.7 in Gram form carries a spacetime stabilizer of a circuit `C`
through `FT(C)`. For the `[[25, 1, 5]]` Bacon–Shor code the lift uses the **bare** logical
operators: `X` on a column of the block and `Z` on a row. They commute with every gauge
operator, so they pass through the gauge checks of the EC gadgets without flipping a record,
and each faulty location excludes at most one column and one row.

This file defines the encoded frames and proves that the transversal gadget of a location maps
encoded frames to encoded frames, in binary symplectic form (`QCoh.SPath`), on the compact
`FT(C)` of `BS5Line.ftC` (blocks of 26 sites: the ancilla site `0` and the data sites).

## Main definitions

* `BS5Line.lineX c`, `BS5Line.lineZ r`: the sites of a block in the column `c`, in the row `r`.
* `BS5Line.Off p cr`: the position `p` lies neither in the column nor in the row of `cr`.
* `BS5Line.EncAt W q c r u`: the block `q` of the frame `W` carries the bare logical operator
  with bits `u = (x, z)`: `X` on the column `c` if `x`, `Z` on the row `r` if `z`, and nothing
  on the ancilla site.

## Main statements

* `BS5Line.gad_spath_prep`, `BS5Line.gad_spath_meas`, `BS5Line.gad_spath_cnot`,
  `BS5Line.gad_spath_wait`, `BS5Line.gad_spath` (**the transversal gadgets on encoded
  frames**): a symplectic step of a location of `C` lifts to a path through its gadget
  avoiding any set of locations that miss the column and the row; a measurement flips the
  outcomes of a column (of a row) if the step flips its record.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Lemma 15.7), Section 15.2.2 (p. 284), Section 18.3 (Bacon–Shor codes).
-/

open Finset QCoh BS5Tower CSSLine
open CSSTower (Op)

namespace BS5Line

/-- The sites of a block in the column `c`: the indicator of the data sites `(i, c)`. -/
def lineX (c : Fin 5) (i : Fin 26) : F2 :=
  Fin.cases 0 (fun j => if (idx.symm j).2 = c then 1 else 0) i

/-- The sites of a block in the row `r`: the indicator of the data sites `(r, j)`. -/
def lineZ (r : Fin 5) (i : Fin 26) : F2 :=
  Fin.cases 0 (fun j => if (idx.symm j).1 = r then 1 else 0) i

theorem lineX_zero (c : Fin 5) : lineX c 0 = 0 := rfl

theorem lineZ_zero (r : Fin 5) : lineZ r 0 = 0 := rfl

theorem lineX_succ (c : Fin 5) (p : Pos) : lineX c (idx p).succ = if p.2 = c then 1 else 0 := by
  simp [lineX]

theorem lineZ_succ (r : Fin 5) (p : Pos) : lineZ r (idx p).succ = if p.1 = r then 1 else 0 := by
  simp [lineZ]

/-- **The position `p` lies off the column and the row `cr`**: neither in the column `cr.1`
nor in the row `cr.2`. A fault at a location of `FT(C)` acting on the data qubit at `p` leaves
the bare logical operators of such a column and row untouched. -/
def Off (p : Pos) (cr : Fin 5 × Fin 5) : Prop :=
  p.2 ≠ cr.1 ∧ p.1 ≠ cr.2

instance (p : Pos) (cr : Fin 5 × Fin 5) : Decidable (Off p cr) :=
  inferInstanceAs (Decidable (_ ∧ _))

section Gadget

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **The block `q` of the frame `W` carries a bare logical operator** with the bits
`u = (x, z)` on the column `c` and the row `r`: its `X` bits are `x` on the column `c` and its
`Z` bits are `z` on the row `r`; the ancilla site carries nothing. -/
def EncAt (W : Fr (Q × Fin 26)) (q : Q) (c r : Fin 5) (u : F2 × F2) : Prop :=
  ∀ i, W.1 (q, i) = u.1 * lineX c i ∧ W.2 (q, i) = u.2 * lineZ r i

variable (P : List (L × Op Q)) (β : L → Bool) [DecidableEq (Site P)]

-- SKEL unit=g15.lr_gadget size=M route=spath_par over posList; free bit on the row or column
/-- **The transversal preparation on encoded frames.** The block of `q` carries any bare
logical operator on the column `c` and the row `r`, and no location of `S` in the gadget lies
on that column or row. A symplectic step of the preparation of `q` lifts to a path through its
transversal gadget avoiding `S`, to the encoded frame of the bits after the step. -/
theorem gad_spath_prep (l : L) (q : Q) (S : Finset (Site P)) (c r : Fin 5)
    (hS : ∀ p, gs P l p ∈ S → p.2 ≠ c ∧ p.1 ≠ r) {w w₁ : Fr Q} {a : Bool}
    (hs : SStep (β l) false false (.prep q) w w₁ a) (W : Fr (Q × Fin 26)) (u : F2 × F2)
    (hW : EncAt W q c r u) :
    ∃ (W' : Fr (Q × Fin 26)) (F' : Site P → Bool),
      SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S
        ((gadProg P l (.prep q)).map (gC P)) W W' F' ∧ EncAt W' q c r (w₁.1 q, w₁.2 q) ∧
        ∀ s : Q × Fin 26, s.1 ≠ q → W'.1 s = W.1 s ∧ W'.2 s = W.2 s := by
  sorry

-- SKEL unit=g15.lr_gadget size=M route=spath_par over posList; the record flips are a line
/-- **The transversal measurement on encoded frames.** A symplectic step of the measurement of
`q` flipping its record by `a` lifts to a path through the transversal gadget avoiding `S`
which flips, if `a` holds, the outcomes of the column `c` (a `Z` measurement) or of the row
`r` (an `X` measurement): every line parity of the direction of the basis moves by `a`. -/
theorem gad_spath_meas (l : L) (q : Q) (S : Finset (Site P)) (c r : Fin 5)
    (hS : ∀ p, gs P l p ∈ S → p.2 ≠ c ∧ p.1 ≠ r) {w w₁ : Fr Q} {a : Bool}
    (hs : SStep (β l) false false (.meas q) w w₁ a) (W : Fr (Q × Fin 26))
    (hW : EncAt W q c r (w.1 q, w.2 q)) :
    ∃ (W' : Fr (Q × Fin 26)) (F' : Site P → Bool),
      SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S
        ((gadProg P l (.meas q)).map (gC P)) W W' F' ∧ EncAt W' q c r (w₁.1 q, w₁.2 q) ∧
        (∀ s : Q × Fin 26, s.1 ≠ q → W'.1 s = W.1 s ∧ W'.2 s = W.2 s) ∧
        lp (β l) (fun p => F' (gs P l p)) = fun _ => a := by
  sorry

-- SKEL unit=g15.lr_gadget size=M route=spath_par over posList; cxz acts site by site
/-- **The transversal `CNOT` on encoded frames**: a symplectic step of a `CNOT` lifts to a path
through its transversal gadget avoiding `S`, without record flips, when both blocks carry
their bare logical operators on the same column and the same row. -/
theorem gad_spath_cnot (l : L) (a b : Q) (hab : a ≠ b) (S : Finset (Site P)) (c r : Fin 5)
    (hS : ∀ p, gs P l p ∈ S → p.2 ≠ c ∧ p.1 ≠ r) {w w₁ : Fr Q} {f : Bool}
    (hs : SStep (β l) false false (.cnot a b hab) w w₁ f) (W : Fr (Q × Fin 26))
    (hWa : EncAt W a c r (w.1 a, w.2 a)) (hWb : EncAt W b c r (w.1 b, w.2 b)) :
    ∃ W' : Fr (Q × Fin 26),
      SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S
        ((gadProg P l (.cnot a b hab)).map (gC P)) W W' (fun _ => false) ∧
        EncAt W' a c r (w₁.1 a, w₁.2 a) ∧ EncAt W' b c r (w₁.1 b, w₁.2 b) ∧
        ∀ s : Q × Fin 26, s.1 ≠ a → s.1 ≠ b → W'.1 s = W.1 s ∧ W'.2 s = W.2 s := by
  sorry

-- SKEL unit=g15.lr_gadget size=S route=spath_par over posList; every wait passes
/-- **The transversal wait on encoded frames**: every frame passes through the transversal
wait of `q` avoiding `S`, without record flips, if the block of `q` carries a bare logical
operator on a column and a row that the locations of `S` in the gadget miss. -/
theorem gad_spath_wait (l : L) (q : Q) (S : Finset (Site P)) (c r : Fin 5)
    (hS : ∀ p, gs P l p ∈ S → p.2 ≠ c ∧ p.1 ≠ r) (W : Fr (Q × Fin 26)) (u : F2 × F2)
    (hW : EncAt W q c r u) :
    SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S
      ((gadProg P l (.wait q)).map (gC P)) W W (fun _ => false) := by
  sorry

-- SKEL unit=g15.lr_gadget size=S route=spath_of_zero: no location of the gadget meets a frame
/-- **A gadget on trivial blocks**: a frame that vanishes on the blocks of the qubits of a
location passes through its transversal gadget unchanged, whatever locations are avoided. -/
theorem gad_spath_zero (l : L) (op : Op Q) (S : Finset (Site P)) (W : Fr (Q × Fin 26))
    (hW : ∀ q ∈ opSupp op, ∀ i, W.1 (q, i) = 0 ∧ W.2 (q, i) = 0) :
    SPath (ftBasis P β false) (fun _ => false) (fun _ => false) S
      ((gadProg P l op).map (gC P)) W W (fun _ => false) := by
  sorry

end Gadget

end BS5Line
