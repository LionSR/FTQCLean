/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Steane.CertInput

/-!
# Detectors of the fragments of the Steane code

Every syndrome bit read by the tracking rules of the Steane gadgets (`Steane.recR`,
`Steane.recEC`) is a parity of outcomes that is the sign bit of a product of elements of the
tableau run of its fragment from the initial tableau with Pauli part `1`: a detector. It
vanishes on the detector-consistent records (`Reflect.sgnBit_eq_zero_of_detCheck`), so these
records have trivial syndromes. The products are found by an elimination over `F₂` and checked
by the kernel (`Reflect.detCheck`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 12.3 and
Section 13.1 (the syndrome measurements and verifications of the Steane code); Delfosse and
Paetznick, *Spacetime codes of Clifford circuits*, `2304.05943v2` (detectors).

## Main statements

* `FTQCLean.Tower.Steane.detRecords_subset_recR`, `FTQCLean.Tower.Steane.detRecords_subset_recEC`:
  the detector-consistent records have trivial syndromes.
-/

open Finset Matrix FTQCLean.Semantics

namespace FTQCLean.Tower.Steane

open Reflect Noiseless _root_.FTQCLean.Tower.Tableau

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

theorem clsVec_strG (k : Kind) (t : (gateFrag k).Loc → F2) (s : ℕ) (i : Fin 4) :
    clsVec (strG k t s) i = sgnBit (rowPos s i) (posRec (gateFrag k) t) := by
  rw [clsVec_apply, sgnBit, rowPos, List.map_map]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  exact (posRec_frag (numG k) (gateOps k) (valid_gateOps k) t (s + b.val)).symm

set_option maxRecDepth 4000 in
theorem clsVec_strV (t : ecFrag.Loc → F2) (s : ℕ) (i : Fin 4) :
    clsVec (strV t s) i = sgnBit (rowPos s i) (posRec ecFrag t) := by
  rw [clsVec_apply, sgnBit, rowPos, List.map_map]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  exact (posRec_frag numE ecOps valid_ecOps t (s + b.val)).symm

/-- The mirrored run of the gate fragment of a kind from its initial tableau. -/
def runG (k : Kind) : List MP := runM (gpos k) (gateOps k) 0 (S0m k)

/-- The mirrored run of error correction from its initial tableau. -/
def runE : List MP := runM epos ecOps 0 ecS0m

theorem detCheck_prep (k : Kind) (hk : k.IsPrep) : ∀ s ∈ [55, 69], ∀ i : Fin 4,
    detCheck (gpos k) (runG k) (rowPos s i) (detSearch (runG k) (rowPos s i)) = true := by
  cases k <;> first | exact absurd hk id | decide +kernel

theorem detCheck_meas (k : Kind) (hk : k.IsMeas) : ∀ i : Fin 4, i.val < 3 →
    detCheck (gpos k) (runG k) (rowPos 0 i) (detSearch (runG k) (rowPos 0 i)) = true := by
  cases k <;> first | exact absurd hk id | decide +kernel

theorem detCheck_ec : ∀ s ∈ [39, 53, 99, 129, 143], ∀ i : Fin 4,
    (s = 53 ∨ s = 143 → i.val < 3) →
    detCheck epos runE (rowPos s i) (detSearch runE (rowPos s i)) = true := by
  decide +kernel

theorem sgnBit_rowPos_eq_zero (k : Kind) {t : (gateFrag k).Loc → F2}
    (ht : t ∈ detRecords (gateFrag k) (Fin k.arity) ((S0m k).map (decP (NG k)))) (s : ℕ)
    (i : Fin 4) (h : detCheck (gpos k) (runG k) (rowPos s i) (detSearch (runG k) (rowPos s i)) =
      true) :
    sgnBit (rowPos s i) (posRec (gateFrag k) t) = 0 :=
  sgnBit_eq_zero_of_detCheck (numG k) (NG k) (enum_NG k) (fun _ => rfl) (gateOps k)
    (valid_gateOps k) (S0m k) ht _ _ h

theorem strG_eq_zero_of_le (k : Kind) (t : (gateFrag k).Loc → F2) (s : ℕ)
    (hs : (gateOps k).length ≤ s) : strG k t s = 0 := by
  funext i
  unfold strG
  split_ifs with h
  · omega
  · rfl

/-- **The detector-consistent records of a gate fragment have trivial syndromes.** -/
theorem detRecords_subset_recR (k : Kind) :
    detRecords (gateFrag k) (Fin k.arity) ((S0m k).map (decP (NG k))) ⊆ recR k := by
  intro t ht
  refine ⟨?_, fun hk => ?_⟩
  · change (clsVec (strG k t 55), clsVec (strG k t 69)) = 0
    by_cases hk : k.IsPrep
    · have h := detCheck_prep k hk
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · change clsVec (strG k t 55) i = 0
        rw [clsVec_strG]
        exact sgnBit_rowPos_eq_zero k ht 55 i (h 55 (by simp) i)
      · change clsVec (strG k t 69) i = 0
        rw [clsVec_strG]
        exact sgnBit_rowPos_eq_zero k ht 69 i (h 69 (by simp) i)
    · have hl : (gateOps k).length ≤ 55 := by
        rw [length_gateOps]
        split_ifs <;> norm_num
      rw [strG_eq_zero_of_le k t 55 hl, strG_eq_zero_of_le k t 69 (by omega), map_zero]
      rfl
  · change synVec (strG k t 0) = 0
    funext i
    change clsVec (strG k t 0) i.castSucc = 0
    rw [clsVec_strG]
    exact sgnBit_rowPos_eq_zero k ht 0 _ (detCheck_meas k hk _ i.isLt)

set_option maxRecDepth 4000 in
/-- **The detector-consistent records of error correction have trivial syndromes.** -/
theorem detRecords_subset_recEC :
    detRecords ecFrag Unit (ecS0m.map (decP NE)) ⊆ recEC := by
  intro t ht
  have h0 : ∀ s ∈ [39, 53, 99, 129, 143], ∀ i : Fin 4, (s = 53 ∨ s = 143 → i.val < 3) →
      clsVec (strV t s) i = 0 := by
    intro s hs i hi
    rw [clsVec_strV]
    exact sgnBit_eq_zero_of_detCheck numE NE enum_NE (fun _ => rfl) ecOps valid_ecOps ecS0m ht
      _ _ (detCheck_ec s hs i hi)
  change (synVec (strV t 53), clsVec (strV t 39), synVec (strV t 143), clsVec (strV t 99),
    clsVec (strV t 129)) = 0
  refine Prod.ext (funext fun i => h0 53 (by simp) _ fun _ => i.isLt)
    (Prod.ext (funext fun i => h0 39 (by simp) i (by simp))
    (Prod.ext (funext fun i => h0 143 (by simp) _ fun _ => i.isLt)
    (Prod.ext (funext fun i => h0 99 (by simp) i (by simp))
      (funext fun i => h0 129 (by simp) i (by simp)))))

end FTQCLean.Tower.Steane
