/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Malignant.Rows

/-!
# The certificate of the count of malignant pairs of the AGP `CNOT` exRec

This file computes, for every location of the AGP `CNOT` exRec and each Pauli-frame picture, the
signatures (`FTQCLean.FT.Threshold.AGP.Malignant.Signature`) of its fault components by one backward
sweep in signature space (`AGP.sigSweep`), turns them into two bit masks (`AGP.masks`), and states
the certificate `AGP.check`: the input errors on the data blocks have signature `0`, every signature
is in the lists of `FTQCLean.FT.Threshold.AGP.Malignant.Rows`, no single location passes the mask
test, and exactly `35 235` pairs of locations do. The kernel evaluates it in pieces, in
`FTQCLean.FT.Threshold.AGP.Malignant.SweepX`, `FTQCLean.FT.Threshold.AGP.Malignant.SweepZ` and
`FTQCLean.FT.Threshold.AGP.Malignant.Pairs` (`AGP.check_eq_true`). Its meaning is drawn in
`FTQCLean.FT.Threshold.AGP.Malignant.Count`.

## Main definitions

* `AGP.check`: the certificate.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3.
-/

namespace AGP

open FrameCircuit MaskCount

/-! ### The sweep in signature space -/

/-- The signatures of the unit errors at the end of the exRec. -/
def sigBasis (p : Pic) : List ℕ :=
  (List.range 140).map fun b => sig p (2 ^ b)

/-- **The sweep of the exRec in signature space**: the signature of the effect of every bit at
the start, and the signatures of the effects of the fault components at every location. -/
def sigSweep (p : Pic) : List ℕ × List (ℕ × List ℕ) :=
  sweepWith (sigBasis p) (steps p)

/-! ### Masks -/

/-- The list of signatures of the picture `p`. -/
def sigsOf : Pic → List ℕ
  | .X => sigsX
  | .Z => sigsZ

/-- The pair masks of a location with the signature vectors `eX` and `eZ`: the union of the rows
of its signatures, and the mask of their indices, with the `Z` picture above the bit `128`. -/
def masks (eX eZ : List ℕ) : ℕ × ℕ :=
  (rowsOr rowsX sigsX (span eX) ||| rowsOr rowsZ sigsZ (span eZ) <<< 128,
    bitsOf sigsX (span eX) ||| bitsOf sigsZ (span eZ) <<< 128)

/-- The test of a pair of locations on their masks. -/
def maskTest (x y : ℕ × ℕ) : Bool :=
  x.1 &&& y.2 != 0

/-- The masks of all locations of the exRec. -/
def maskList : List (ℕ × ℕ) :=
  ((sigSweep .X).2.zip (sigSweep .Z).2).map fun e => masks e.1.2 e.2.2

/-! ### The certificate -/

/-- The input errors on the data blocks have signature `0`. -/
def inputsOK (p : Pic) : Bool :=
  (List.range 14).all fun b => getE (sigSweep p).1 b == 0

/-- Every signature of every location is in the list `sigsOf p`. -/
def membersOK (p : Pic) : Bool :=
  (sigSweep p).2.all fun e => (span e.2).all fun v => (sigsOf p).contains v

/-- **The certificate**: input errors are irrelevant, the signature lists are complete, no single
location passes the mask test, and `35 235` pairs do. -/
def check : Bool :=
  inputsOK .X && inputsOK .Z && membersOK .X && membersOK .Z &&
    maskList.all (fun x => !maskTest x x) && pairCount maskTest maskList == 35235

end AGP
