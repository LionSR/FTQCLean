/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Steane.Tracked
import FTQCLean.FT.Tower.CSS.Certificate

/-!
# The finite checks of the fault-free fragments of the Steane code

The data of the generic certificate of the fault-free fragments (`CSS.Checks.cert`) for the
Steane code: the three checks of the Hamming code and the logical operator on all seven qubits,
the numbered copies of the fragments (`Steane.steaneNum`), and the parities of the records read
by the rules (`Steane.dPrepS`, `Steane.dECS`: the rows of the class vectors of the blocks read by
`Steane.gateRule` and `Steane.ecRule`). The finite checks are kernel decisions
(`Steane.kindOK_steane`, `Steane.ecOK_steane`).

**Scope restriction:** the Steane code `[[7, 1, 3]]`, `t = 1`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 12.3 and
Section 13.1 (the Steane code, its syndrome measurements and verifications); Delfosse and
Paetznick, *Spacetime codes of Clifford circuits*, `2304.05943v2` (detectors).

## Main definitions

* `FTQCLean.Tower.Steane.steaneNum`: the numbered copies of the fragments.

## Main statements

* `FTQCLean.Tower.Steane.kindOK_steane`, `FTQCLean.Tower.Steane.ecOK_steane`: the checks.
-/

open Finset Matrix

namespace FTQCLean.Tower.Steane

open Reflect Noiseless _root_.FTQCLean.Tower.Tableau

/-! ### The code -/

/-- The checks of the Steane code: the rows of the Hamming matrix. -/
def stChecks : List (List (Fin 7)) := [[0, 2, 4, 6], [0, 1, 4, 5], [0, 1, 2, 3]]

/-- The logical operator of the Steane code: all seven qubits. -/
def stLg : List (Fin 7) := [0, 1, 2, 3, 4, 5, 6]

theorem enc_checks (y : Fin 7 → F2) (w : F2) : y + w • (1 : Fin 7 → F2) ∈ Steane713.css.C_X ↔
    (∀ ch ∈ stChecks, (ch.map y).sum = 0) ∧ (stLg.map y).sum + w = 0 := by
  rw [Steane713.css_C_X, mem_C3_iff]
  revert y w
  decide +kernel

theorem synVec_eq_zero (u : Fin 7 → F2) (h : ∀ ch ∈ stChecks, (ch.map u).sum = 0) :
    synVec u = 0 := by
  revert u
  decide +kernel

/-! ### The numbered copies -/

/-- The numbered copies of the gate fragments: the preparations are numbered fragments, the
other kinds are carried to theirs by `Steane.isoG`. -/
def isoAll : (k : Kind) → Frag.Iso (numFrag k) (steaneData.gate k)
  | .prep0 => Frag.Iso.refl (numFrag .prep0)
  | .prepPlus => Frag.Iso.refl (numFrag .prepPlus)
  | .wait => isoG .wait id
  | .H => isoG .H id
  | .S => isoG .S id
  | .cnot => isoG .cnot id
  | .measZ => isoG .measZ id
  | .measX => isoG .measX id

/-- **The numbered copies of the fragments of the Steane code.** -/
def steaneNum : CSS.Numbering steaneData where
  nG := numG
  gBase k := 7 * k.arity + 14
  nG_lt k q := by
    rcases q with ⟨j, b⟩ | a
    · have := j.isLt
      have := b.isLt
      change 7 * j.val + b.val < _
      omega
    · have := a.isLt
      change 7 * k.arity + a.val < _
      omega
  nG_cover k := by cases k <;> decide +kernel
  gOps := gateOps
  valid_g := valid_gateOps
  isoG := isoAll
  as := List.finRange 14
  mem_as := List.mem_finRange
  nE := numE
  eBase := 42
  nE_lt q := by
    rcases q with b | a
    · exact lt_of_lt_of_le b.isLt (by norm_num)
    · change 7 + a.val < 42
      have := a.isLt
      omega
  nE_cover := by decide +kernel
  eOps := ecOps
  valid_e := valid_ecOps
  isoE := Frag.Iso.refl ecFrag
  es := List.finRange 35
  mem_es := List.mem_finRange

/-! ### The parities read by the rules -/

/-- The qubits of a block read by the rows of `colMat`. -/
def rowL : Fin 4 → List (Fin 7)
  | 0 => [0, 2, 4, 6]
  | 1 => [0, 1, 4, 5]
  | 2 => [0, 1, 2, 3]
  | 3 => [0, 1, 2, 3, 4, 5, 6]

theorem clsVec_apply (w : Fin 7 → F2) (i : Fin 4) : clsVec w i = ((rowL i).map w).sum := by
  revert w i
  decide +kernel

/-- The positions read by the row `i` of the class of the block measured from the position
`s`. -/
def rowPos (s : ℕ) (i : Fin 4) : List ℕ := (rowL i).map fun b => s + b.val

/-- The parities read by the rule of a preparation: the classes of its two verification
blocks. -/
def dPrepS : List (List ℕ) := [55, 69].flatMap fun s => (List.finRange 4).map (rowPos s)

/-- The parities read by the rule of error correction: the syndromes of the two syndrome blocks
and the classes of the three verification blocks. -/
def dECS : List (List ℕ) :=
  ([39, 99, 129].flatMap fun s => (List.finRange 4).map (rowPos s)) ++
    [53, 143].flatMap fun s => [0, 1, 2].map (rowPos s)

theorem clsVec_strG (k : Kind) (t : (numFrag k).Loc → F2) (s : ℕ) (i : Fin 4) :
    clsVec (strG k t s) i = sgnBit (rowPos s i) (Frag.posOfLoc (numFrag k) t) := by
  rw [clsVec_apply, sgnBit, rowPos, List.map_map]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  exact (posRec_frag (numG k) (gateOps k) (valid_gateOps k) t (s + b.val)).symm

set_option maxRecDepth 4000 in
theorem clsVec_strV (t : ecFrag.Loc → F2) (s : ℕ) (i : Fin 4) :
    clsVec (strV t s) i = sgnBit (rowPos s i) (Frag.posOfLoc ecFrag t) := by
  rw [clsVec_apply, sgnBit, rowPos, List.map_map]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  exact (posRec_frag numE ecOps valid_ecOps t (s + b.val)).symm

theorem gateRule_syn (k : Kind) (t : (numFrag k).Loc → F2)
    (h : ∀ d ∈ dPrepS, sgnBit d (Frag.posOfLoc (numFrag k) t) = 0) : (gateRule k).syn t = 0 := by
  change (clsVec (strG k t 55), clsVec (strG k t 69)) = 0
  have h' : ∀ s ∈ [55, 69], ∀ i, clsVec (strG k t s) i = 0 := fun s hs i => by
    rw [clsVec_strG]
    exact h _ (List.mem_flatMap.2 ⟨s, hs, List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩⟩)
  exact Prod.ext (funext (h' 55 (by simp))) (funext (h' 69 (by simp)))

set_option maxRecDepth 4000 in
theorem ecRule_syn (t : ecFrag.Loc → F2) (h : ∀ d ∈ dECS, sgnBit d (Frag.posOfLoc ecFrag t) = 0) :
    ecRule.syn t = 0 := by
  have h4 : ∀ s ∈ [39, 99, 129], ∀ i, clsVec (strV t s) i = 0 := fun s hs i => by
    rw [clsVec_strV]
    exact h _ (List.mem_append_left _
      (List.mem_flatMap.2 ⟨s, hs, List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩⟩))
  have h3 : ∀ s ∈ [53, 143], ∀ i : Fin 3, synVec (strV t s) i = 0 := fun s hs i => by
    change clsVec (strV t s) i.castSucc = 0
    rw [clsVec_strV]
    refine h _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨s, hs, List.mem_map.2
      ⟨i.castSucc, ?_, rfl⟩⟩))
    fin_cases i <;> simp
  change (synVec (strV t 53), clsVec (strV t 39), synVec (strV t 143), clsVec (strV t 99),
    clsVec (strV t 129)) = 0
  exact Prod.ext (funext (h3 53 (by simp))) (Prod.ext (funext (h4 39 (by simp)))
    (Prod.ext (funext (h3 143 (by simp))) (Prod.ext (funext (h4 99 (by simp)))
      (funext (h4 129 (by simp))))))

/-! ### The checks -/

set_option maxRecDepth 8000 in
theorem kindOK_steane (k : Kind) : steaneNum.kindOK stChecks stLg dPrepS dPrepS k = true := by
  cases k <;> decide +kernel

set_option maxRecDepth 8000 in
theorem ecOK_steane : steaneNum.ecOK stChecks stLg dECS = true := by
  decide +kernel

end FTQCLean.Tower.Steane
