/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Concrete.ECProof

/-!
# Concrete gadgets for the Steane code

A concrete family of gadget fragments (`FTQCLean.Tower.Gadgets`) for the Steane `[[7, 1, 3]]`
code, which corrects one error (distance `3`, so `t = 1`).

**Choice of code.** The Steane code is the smallest CSS code of distance `3` with a transversal
Clifford group: `H`, `S` (up to the inverse, hence `S³` on every qubit) and `CNOT` are
transversal, and so are the measurements of `Z` and `X`. Every gate gadget is then a single
layer of single-qubit or two-qubit operations, and a fault in it leaves an error on one qubit of
each block. Its CSS structure makes every syndrome a pair of Hamming syndromes, which the
kernel handles as bit masks (`FTQCLean.FT.Tower.Concrete.Steane`). Source: Steane,
*Multiple particle interference and quantum error correction*, Proc. R. Soc. A 452 (1996);
Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 12.3 and 13.1;
Aliferis–Gottesman–Preskill, quant-ph/0504218.

**Fragments.** The qubits of the gate fragment of a kind `k` are `k.arity` data blocks of
seven qubits, numbered `7 j + i`, and fourteen ancillas, numbered `7 k.arity + a`.

* `prep0` (76 locations): encode `|0̄⟩` on the data block and on two check blocks, copy the
  data block onto each check block by a transversal `CNOT` and measure the check blocks in the
  `Z` basis. When the classes of the two outcomes agree, the tracked frame corrects the `X`
  error they reveal (the scheme of the checks of `B` in `Concrete.ecFrag`).
* `prepPlus` (76 locations): the same in the conjugate basis.
* `wait`, `H` (7 locations each): the operation on every qubit.
* `S` (21 locations): `S` three times on every qubit, the transversal logical `S`.
* `cnot` (7 locations): the transversal `CNOT`.
* `measZ`, `measX` (7 locations each): the transversal measurement; the readout decodes the
  outcome string, corrected by the tracked frame, with the Hamming decoder and returns its
  parity.
* error correction (150 locations): `Concrete.ecFrag`.

The tracked frame of a gate fragment is the propagation of the tracked frame through the
fault-free fragment, plus the correction of the checks for a preparation; the checks are read
from the record corrected by the flips of the tracked frame, so the rule is frame-aware.

**Size of an extended rectangle.** The largest rectangle is the one of `cnot`: `7` locations
and two error corrections of `150`; with the two leading error corrections the bound is
`7 + 2 · 150 + 2 · 150 = 607` (`steane_exRecBound`), so the threshold of the counting argument
is `1 / C(607, 2) = 1 / 183921 ≈ 5.4 · 10⁻⁶`.

## Main statements

* `FTQCLean.Tower.Concrete.steane`: the gadgets.
* `FTQCLean.Tower.Concrete.steane_ec`: ECRP and ECCP of its error correction for `t = 1`.
* `FTQCLean.Tower.Concrete.steane_exRecBound`: `exRecBound = 607`.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Concrete

/-! ### The gate fragments -/

/-- The numbering of the qubits of the gate fragment of the kind `k`: the data blocks first. -/
def numG (k : Kind) : Num (Fin k.arity × Fin 7 ⊕ Fin 14) where
  ι q := match q with
    | .inl p => 7 * p.1.val + p.2.val
    | .inr a => 7 * k.arity + a.val
  dq n := if h : n < 7 * k.arity then .inl (⟨n / 7, by omega⟩, ⟨n % 7, Nat.mod_lt _ (by norm_num)⟩)
    else .inr ⟨(n - 7 * k.arity) % 14, Nat.mod_lt _ (by norm_num)⟩
  dq_ι q := by
    rcases q with ⟨j, b⟩ | a
    · have hj := j.isLt
      have hb := b.isLt
      simp only
      split_ifs with h
      · congr 1
        ext
        · simp only; omega
        · simp
      · exfalso; exact h (by nlinarith)
    · simp only
      split_ifs with h
      · exfalso; omega
      · congr 1
        ext
        simp only [Nat.add_sub_cancel_left]
        exact Nat.mod_eq_of_lt a.isLt

/-- The instructions of the gate fragment of a kind. -/
def gateOps : Kind → List RawOp
  | .prep0 => encZero 0 ++ encZero 7 ++ encZero 14 ++ transv 0 7 ++ measAll .measZ 7 ++
      transv 0 14 ++ measAll .measZ 14
  | .prepPlus => encPlus 0 ++ encPlus 7 ++ encPlus 14 ++ transv 7 0 ++ measAll .measX 7 ++
      transv 14 0 ++ measAll .measX 14
  | .wait => measAll .wait 0
  | .H => measAll .H 0
  | .S => (List.range 21).map fun i => ⟨.S, i / 3, i / 3⟩
  | .cnot => transv 0 7
  | .measZ => measAll .measZ 0
  | .measX => measAll .measX 0

theorem valid_gateOps (k : Kind) : ∀ o ∈ gateOps k, (numG k).Valid o := by
  have : (gateOps k).all (fun o => decide ((numG k).Valid o)) = true := by
    cases k <;> decide +kernel
  simpa using this

theorem length_gateOps (k : Kind) :
    (gateOps k).length = if k.IsPrep then 76 else if k = .S then 21 else 7 := by
  cases k <;> decide +kernel

/-- The gate fragment of a kind. -/
def gateFrag (k : Kind) : Frag (Fin k.arity × Fin 7 ⊕ Fin 14) :=
  (numG k).frag (gateOps k) (valid_gateOps k)

/-! ### Tracked frames and readout -/

/-- The outcomes of seven measurements of a gate fragment, from the position `start` on. -/
def strG (k : Kind) (ρ : (gateFrag k).Loc → F2) (start : ℕ) : Fin 7 → F2 := fun i =>
  if h : start + i.val < (gateOps k).length then ρ ⟨start + i.val, h⟩ else 0

/-- The correction of a preparation computed from the outcomes of its two check blocks: the
word of the class of the outcomes when the two classes agree. -/
def checkCorr (k : Kind) (ρ : (gateFrag k).Loc → F2) : ℕ :=
  if cls (strG k ρ 55) = cls (strG k ρ 69) then repC (cls (strG k ρ 55)) else 0

/-- The correction of the tracked frame by the checks of a preparation: `X` for `prep0`, `Z`
for `prepPlus`. -/
def prepCorr (k : Kind) (ρ : (gateFrag k).Loc → F2) : Symp (Fin k.arity × Fin 7) F2 :=
  match k with
  | .prep0 => restrictInl ((numG .prep0).dec (checkCorr .prep0 ρ, 0))
  | .prepPlus => restrictInl ((numG .prepPlus).dec (0, checkCorr .prepPlus ρ))
  | _ => 0

/-- The tracked frame after a gate fragment: the tracked frame before it propagated through the
fault-free fragment, corrected by the checks of a preparation read from the record as the record
of the tracked frame plus the physical error. -/
def gateTrack (k : Kind) (f : Symp (Fin k.arity × Fin 7) F2) (ρ : (gateFrag k).Loc → F2) :
    Symp (Fin k.arity × Fin 7) F2 :=
  restrictInl ((gateFrag k).outFrame (extendInl f) 0) +
    prepCorr k (ρ + (gateFrag k).flipIn (extendInl f) 0)

/-- The logical value of a string of outcomes of a transversal measurement: the parity of the
string corrected by the Hamming decoder. -/
def logicalValue (w : Fin 7 → F2) : F2 :=
  b2f ((cls w ^^^ clsOf (decN (cls w)).testBit).testBit 3)

/-- The readout of a measurement: the logical value of the outcomes corrected by the tracked
frame (its `X` part for `measZ`, its `Z` part for `measX`). -/
def readout (k : Kind) (f : Symp (Fin k.arity × Fin 7) F2) (ρ : (gateFrag k).Loc → F2) : F2 :=
  match k with
  | .measZ => logicalValue (strG .measZ ρ 0 + fun b => Symp.x f (⟨0, by decide⟩, b))
  | .measX => logicalValue (strG .measX ρ 0 + fun b => Symp.z f (⟨0, by decide⟩, b))
  | _ => 0

/-- The ideal outcome of a measurement on the record `ρ` of its fragment when the logical frame
of its block is `l`: the readout with tracked frame `l`. -/
def ideal (k : Kind) (ρ : (gateFrag k).Loc → F2) (l : Symp (Fin k.arity × Fin 7) F2) : F2 :=
  readout k l ρ

/-! ### The gadgets -/

/-- **The concrete gadgets for the Steane code.** -/
def steane : Gadgets where
  B := Fin 7
  GAnc := Fin 14
  EAnc := Fin 35
  gate := gateFrag
  ec := ecFrag
  track := gateTrack
  ecTrack := ecTrack
  readout := readout

theorem steane_ecGadget : steane.ecGadget = ecG := rfl

/-- **ECRP and ECCP of the error correction of the concrete gadgets** for `t = 1`: the field
`Gadgets.IsFT.ec`. -/
theorem steane_ec : steane.ecGadget.IsFTEC V 1 := by
  rw [steane_ecGadget]; exact ecG_isFTEC

/-- **The bound on the size of an extended rectangle**: the rectangle of `cnot` (`7` locations
and two error corrections of `150`) and two leading error corrections. -/
theorem steane_exRecBound : steane.exRecBound = 607 := by
  decide +kernel

end FTQCLean.Tower.Concrete
