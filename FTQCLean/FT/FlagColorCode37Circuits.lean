/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagColorCode37
import FTQCLean.Cert.FastDecide

/-!
# Flag fault-tolerant error correction of the `[[37, 1, 7]]` color code: the circuits

The circuits, their flagged errors and the protocol for `ColorCode2D.tri37`; the code, its
tables and the finite conditions are in `FTQCLean.FT.FlagColorCode37`. The hexagons are measured
with three flags (`PauliFrame.threeFlagSix`), the squares with the two-ancilla circuit.

## Main statements

* `PauliFrame.Tri37Flag.flagDistinguishable`: flag distinguishability for three faults.
* `PauliFrame.Tri37Flag.flagShorEC_isFTEC`: flag FT error correction for three faults.
-/

open Finset

namespace PauliFrame

namespace Tri37Flag

open ColorCode2D Matrix
open scoped FastDecide

/-! ### The circuits -/

/-- The hexagons. -/
def isHex : ℕ → Bool
  | 4 | 5 | 6 | 7 | 9 | 10 | 12 | 13 | 15 => true
  | _ => false

/-- The qubits of the hexagons, in the order of the gates. -/
def hexPos : ℕ → Fin 6 → Fin 37
  | 4 => ![2, 3, 8, 9, 14, 15]
  | 5 => ![4, 5, 10, 11, 16, 17]
  | 6 => ![7, 8, 13, 14, 18, 19]
  | 7 => ![9, 10, 15, 16, 20, 21]
  | 9 => ![14, 15, 19, 20, 23, 24]
  | 10 => ![16, 17, 21, 22, 25, 26]
  | 12 => ![20, 21, 24, 25, 28, 29]
  | 13 => ![23, 24, 27, 28, 30, 31]
  | _ => ![28, 29, 31, 32, 33, 34]

/-- The qubits of the squares, in the order of the gates. -/
def sqPos : ℕ → Fin 4 → Fin 37
  | 0 => ![1, 2, 7, 8]
  | 1 => ![3, 4, 9, 10]
  | 2 => ![5, 6, 11, 12]
  | 3 => ![0, 1, 7, 13]
  | 8 => ![11, 12, 17, 22]
  | 11 => ![18, 19, 23, 27]
  | 14 => ![25, 26, 29, 32]
  | 16 => ![30, 31, 33, 35]
  | _ => ![33, 34, 35, 36]

theorem hexPos_injective (f : ℕ) : Function.Injective (hexPos f) := by
  unfold hexPos
  split <;> decide

theorem sqPos_injective (f : ℕ) : Function.Injective (sqPos f) := by
  unfold sqPos
  split <;> decide

/-- The measurement circuit data of hexagon `f`. -/
def hexCirc (f : ℕ) (isX : Bool) : FlagCircuit (Fin 37) 6 :=
  ⟨hexPos f, hexPos_injective f, Tri19Flag.ctrlOf 6 isX⟩

/-- The measurement circuit data of square `f`. -/
def sqCirc (f : ℕ) (isX : Bool) : FlagCircuit (Fin 37) 4 :=
  ⟨sqPos f, sqPos_injective f, Tri19Flag.ctrlOf 4 isX⟩

/-! ### The flagged patterns of one fault on a hexagon -/

set_option maxHeartbeats 0 in
-- The kernel enumerates every fault configuration of one location.
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 4096 in
/-- **The flagged patterns of one fault** on six gates with three flags. -/
theorem core_masks1 : ∀ S : Finset (Fin 6), S.card ≤ 1 → ∀ T ∈ S.powerset,
    ∀ R : Finset (Fin 6), S.card + R.card ≤ 1 →
    ∀ P Q : Finset (Fin 3), S.card + R.card + P.card + Q.card ≤ 1 →
    ∀ A ∈ R.powerset, ∀ B ∈ R.powerset, A ∪ B = R →
    threeFlagSix.flagOf (FlagSchedule.ind T) (FlagSchedule.ind A) (FlagSchedule.ind B)
      (FlagSchedule.ind P) (FlagSchedule.ind Q) ≠ 0 → ∀ D ∈ S.powerset,
    (hookMask1 (ThreeFlag.fcode3 (threeFlagSix.flagOf (FlagSchedule.ind T)
      (FlagSchedule.ind A) (FlagSchedule.ind B) (FlagSchedule.ind P)
      (FlagSchedule.ind Q)))).testBit
        (encW (threeFlagSix.hookPatOf (FlagSchedule.ind T) (FlagSchedule.ind A) +
          indPat D)) = true ∧
    (dataMask1 (ThreeFlag.fcode3 (threeFlagSix.flagOf (FlagSchedule.ind T)
      (FlagSchedule.ind A) (FlagSchedule.ind B) (FlagSchedule.ind P)
      (FlagSchedule.ind Q)))).testBit (encW (indPat D)) = true := by
  decide +kernel

/-- The parts of the flagged errors of one fault of the hexagon circuit, as patterns. -/
theorem patterns_one (φ : SchedFaults 6 3 6) (h1 : φ.count ≤ 1)
    (hfl : FlagCircuit.schedFlag threeFlagSix φ ≠ 0) :
    (hookMask1 (ThreeFlag.fcode3 (FlagCircuit.schedFlag threeFlagSix φ))).testBit
        (encW (FlagCircuit.schedHook threeFlagSix φ + Symp.x φ.gateData)) ∧
      (hookMask1 (ThreeFlag.fcode3 (FlagCircuit.schedFlag threeFlagSix φ))).testBit
        (encW (FlagCircuit.schedHook threeFlagSix φ + Symp.z φ.gateData)) ∧
      (dataMask1 (ThreeFlag.fcode3 (FlagCircuit.schedFlag threeFlagSix φ))).testBit
        (encW (Symp.x φ.gateData)) ∧
      (dataMask1 (ThreeFlag.fcode3 (FlagCircuit.schedFlag threeFlagSix φ))).testBit
        (encW (Symp.z φ.gateData)) := by
  set S := Symp.support φ.gateA ∪ Symp.support φ.gateData with hS
  have hcount : φ.count = hammingNorm ![φ.prepA, φ.flipA] + hammingNorm φ.prepF +
      hammingNorm φ.flipF + S.card + (Symp.support φ.cnotA ∪ Symp.support φ.cnotF).card := rfl
  have h3 := SchedFaults.nzc_le φ
  rw [FlagSchedule.nzc_eq] at h3
  have hP : (univ.filter fun j => φ.prepF j ≠ 0).card = hammingNorm φ.prepF := rfl
  have hQ : (univ.filter fun j => φ.flipF j ≠ 0).card = hammingNorm φ.flipF := rfl
  have hT : (univ.filter fun k => Symp.x φ.gateA k ≠ 0) ∈ S.powerset :=
    Finset.mem_powerset.2 fun k hk => Finset.mem_union_left _
      (Symp.mem_support.2 (Or.inl (Finset.mem_filter.1 hk).2))
  have hcore := core_masks1 S (by omega) _ hT _ (by omega)
    (univ.filter fun j => φ.prepF j ≠ 0) (univ.filter fun j => φ.flipF j ≠ 0) (by omega)
    (univ.filter fun c => Symp.x φ.cnotA c ≠ 0) (Finset.mem_powerset.2 Finset.subset_union_left)
    (univ.filter fun c => Symp.x φ.cnotF c ≠ 0) (Finset.mem_powerset.2 Finset.subset_union_right)
    rfl
  simp only [FlagSchedule.ind_support] at hcore
  have hcore := hcore hfl
  have hDx : (univ.filter fun k => Symp.x φ.gateData k ≠ 0) ∈ S.powerset :=
    Finset.mem_powerset.2 fun k hk => Finset.mem_union_right _
      (Symp.mem_support.2 (Or.inl (Finset.mem_filter.1 hk).2))
  have hDz : (univ.filter fun k => Symp.z φ.gateData k ≠ 0) ∈ S.powerset :=
    Finset.mem_powerset.2 fun k hk => Finset.mem_union_right _
      (Symp.mem_support.2 (Or.inr (Finset.mem_filter.1 hk).2))
  obtain ⟨h1', h2⟩ := hcore _ hDx
  obtain ⟨h3', h4⟩ := hcore _ hDz
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eq_indPat (Symp.x φ.gateData)]
    exact h1'
  · rw [eq_indPat (Symp.z φ.gateData)]
    exact h3'
  · rw [eq_indPat (Symp.x φ.gateData)]
    exact h2
  · rw [eq_indPat (Symp.z φ.gateData)]
    exact h4

/-! ### The tables -/

theorem hex_hook_table : ∀ f : Fin 18, isHex f = true → ∀ fc : Fin 8, ∀ n : Fin 64,
    (hookMask1 fc).testBit n = true → patCode (hexPos f) n ∈ hookTab f fc := by
  decide +kernel

theorem hex_data_table : ∀ f : Fin 18, isHex f = true → ∀ fc : Fin 8, ∀ n : Fin 64,
    (dataMask1 fc).testBit n = true → patCode (hexPos f) n ∈ dataTab f fc := by
  decide +kernel

theorem sq_hook_table : ∀ f : Fin 18, isHex f = false → ∀ n : Fin 16,
    (FlagCircuit.sqHookMask 1).testBit n = true → patCode (sqPos f) n ∈ hookTab f 1 := by
  decide +kernel

theorem sq_data_table : ∀ f : Fin 18, isHex f = false → ∀ n : Fin 16,
    (FlagCircuit.sqDataMask 1).testBit n = true → patCode (sqPos f) n ∈ dataTab f 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel computes the code of every pattern on the hexagon.
theorem hex_faceCodes_4 : ∀ n : Fin 64, patCode (hexPos 4) n ∈ faceCodes := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel computes the code of every pattern on the hexagon.
theorem hex_faceCodes_5 : ∀ n : Fin 64, patCode (hexPos 5) n ∈ faceCodes := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel computes the code of every pattern on the hexagon.
theorem hex_faceCodes_6 : ∀ n : Fin 64, patCode (hexPos 6) n ∈ faceCodes := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel computes the code of every pattern on the hexagon.
theorem hex_faceCodes_7 : ∀ n : Fin 64, patCode (hexPos 7) n ∈ faceCodes := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel computes the code of every pattern on the hexagon.
theorem hex_faceCodes_9 : ∀ n : Fin 64, patCode (hexPos 9) n ∈ faceCodes := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel computes the code of every pattern on the hexagon.
theorem hex_faceCodes_10 : ∀ n : Fin 64, patCode (hexPos 10) n ∈ faceCodes := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel computes the code of every pattern on the hexagon.
theorem hex_faceCodes_12 : ∀ n : Fin 64, patCode (hexPos 12) n ∈ faceCodes := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel computes the code of every pattern on the hexagon.
theorem hex_faceCodes_13 : ∀ n : Fin 64, patCode (hexPos 13) n ∈ faceCodes := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel computes the code of every pattern on the hexagon.
theorem hex_faceCodes_15 : ∀ n : Fin 64, patCode (hexPos 15) n ∈ faceCodes := by
  decide +kernel

theorem hex_faceCodes : ∀ f : Fin 18, isHex f = true → ∀ n : Fin 64,
    patCode (hexPos f) n ∈ faceCodes
  | ⟨0, _⟩, h => Bool.noConfusion h
  | ⟨1, _⟩, h => Bool.noConfusion h
  | ⟨2, _⟩, h => Bool.noConfusion h
  | ⟨3, _⟩, h => Bool.noConfusion h
  | ⟨4, _⟩, _ => hex_faceCodes_4
  | ⟨5, _⟩, _ => hex_faceCodes_5
  | ⟨6, _⟩, _ => hex_faceCodes_6
  | ⟨7, _⟩, _ => hex_faceCodes_7
  | ⟨8, _⟩, h => Bool.noConfusion h
  | ⟨9, _⟩, _ => hex_faceCodes_9
  | ⟨10, _⟩, _ => hex_faceCodes_10
  | ⟨11, _⟩, h => Bool.noConfusion h
  | ⟨12, _⟩, _ => hex_faceCodes_12
  | ⟨13, _⟩, _ => hex_faceCodes_13
  | ⟨14, _⟩, h => Bool.noConfusion h
  | ⟨15, _⟩, _ => hex_faceCodes_15
  | ⟨16, _⟩, h => Bool.noConfusion h
  | ⟨17, _⟩, h => Bool.noConfusion h

theorem sq_faceCodes : ∀ f : Fin 18, isHex f = false → ∀ n : Fin 16,
    patCode (sqPos f) n ∈ faceCodes := by
  decide +kernel

theorem tab_closed : ∀ f : Fin 18, ∀ k : Fin 8,
    (∀ a ∈ hookTab f k, ∀ b ∈ hookTab f k, a ^^^ b ∈ oneCodes) ∧
    (∀ a ∈ dataTab f k, ∀ b ∈ dataTab f k, a ^^^ b ∈ oneCodes) := by
  decide +kernel

/-! ### The protocol data -/

/-- The fault types: generators `j` and `j + 18` measure face `j`. -/
def Ψ (j : ℕ) : Type := if isHex (j % 18) then SchedFaults 6 3 6 else FlagFaults 4

/-- Generator `j`: an `X`-type check for `j < 18`, a `Z`-type check for `18 ≤ j < 36`, of
face `j % 18`. -/
def isX (j : ℕ) : Bool := decide (j < 18)

/-- The flag gadget of generator `j`: three flags on a hexagon, one flag on a square. -/
def gadget (j : ℕ) : FlagGadget (Fin 37) (Ψ j) (Fin 3 → F2) :=
  if h : isHex (j % 18) = true then
    _root_.cast (congrArg (fun T => FlagGadget (Fin 37) T (Fin 3 → F2))
      (show SchedFaults 6 3 6 = Ψ j by simp only [Ψ, h, ↓reduceIte]))
      ((hexCirc (j % 18) (isX j)).schedGadget threeFlagSix)
  else
    _root_.cast (congrArg (fun T => FlagGadget (Fin 37) T (Fin 3 → F2))
      (show FlagFaults 4 = Ψ j by simp only [Ψ, h, ↓reduceIte, Bool.false_eq_true]))
      ((sqCirc (j % 18) (isX j)).flagGadget.mapFlag Tri17Flag.emb3)

/-- The measured Pauli of generator `j`. -/
def pauliOf (j : ℕ) : Symp (Fin 37) F2 :=
  if isHex (j % 18) then (hexCirc (j % 18) (isX j)).pauli else (sqCirc (j % 18) (isX j)).pauli

/-- The flagged errors of generator `j`, for nontrivial flags and at most three faults. -/
def flagged (j : ℕ) (c : Fin 3 → F2) (v : ℕ) : Set (Symp (Fin 37) F2) :=
  if j < 36 ∧ c ≠ 0 ∧ v ≤ 3 then
    (if isHex (j % 18) then (hexCirc (j % 18) (isX j)).schedErrors threeFlagSix c v
      else {h | ∃ b, Tri17Flag.emb3 b = c ∧ h ∈ (sqCirc (j % 18) (isX j)).flaggedErrors b v})
  else ∅

/-! ### The gadgets -/

theorem gadget_isTFlag {j : ℕ} (hj : j < 36) :
    (gadget j).IsTFlag (pauliOf j) 3 (flagged j) := by
  unfold gadget pauliOf
  by_cases h : isHex (j % 18) = true
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    refine FlagGadget.IsTFlag.cast (by simp only [Ψ, h, ↓reduceIte])
      (((hexCirc (j % 18) (isX j)).schedGadget_isTFlag threeFlagSix threeFlagSix_core).mono
        fun c v hc hv x hx => ?_)
    simp only [flagged, hj, ne_eq, hc, not_false_eq_true, hv, and_self, ↓reduceIte, h]
    exact hx
  · simp only [h, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
    refine FlagGadget.IsTFlag.cast (by simp only [Ψ, h, ↓reduceIte, Bool.false_eq_true])
      ((((sqCirc (j % 18) (isX j)).flagGadget_isTFlag_of_le_four le_rfl 3).mapFlag
        Tri17Flag.emb3_eq_zero).mono fun c v hc hv x hx => ?_)
    simp only [flagged, hj, ne_eq, hc, not_false_eq_true, hv, and_self, ↓reduceIte, h,
      Bool.false_eq_true]
    exact hx

/-! ### The codes of the parts of the flagged errors -/

theorem mod_lt (j : ℕ) : j % 18 < 18 := Nat.mod_lt _ (by norm_num)

/-- A flagged error is supported on the face of its generator. -/
theorem flagged_face {j : ℕ} {c : Fin 3 → F2} {v : ℕ} {h : Symp (Fin 37) F2}
    (hh : h ∈ flagged j c v) :
    (isHex (j % 18) = true ∧ ∃ A, h = push (hexPos (j % 18)) A) ∨
      (isHex (j % 18) = false ∧ ∃ A, h = push (sqPos (j % 18)) A) := by
  unfold flagged at hh
  split_ifs at hh with hcond hhex
  · obtain ⟨φ, -, -, rfl⟩ := hh
    exact Or.inl ⟨hhex, _, rfl⟩
  · obtain ⟨b, -, φ, -, -, rfl⟩ := hh
    exact Or.inr ⟨by simpa using hhex, _, rfl⟩
  · exact absurd hh (Set.notMem_empty _)

/-- **The sum of the parts of two flagged errors of the same event lies on one face.** -/
theorem face_mem {j : ℕ} {c : Fin 3 → F2} {v v' : ℕ} {h h' : Symp (Fin 37) F2}
    (hh : h ∈ flagged j c v) (hh' : h' ∈ flagged j c v') :
    code (Symp.x h) ^^^ code (Symp.x h') ∈ faceCodes ∧
      code (Symp.z h) ^^^ code (Symp.z h') ∈ faceCodes := by
  rw [← code_add, ← code_add, ← map_add, ← map_add]
  rcases flagged_face hh with ⟨hx, A, rfl⟩ | ⟨hx, A, rfl⟩ <;>
    rcases flagged_face hh' with ⟨hx', B, rfl⟩ | ⟨hx', B, rfl⟩
  · rw [← map_add, code_x_push, code_z_push]
    exact ⟨hex_faceCodes ⟨j % 18, mod_lt j⟩ hx ⟨_, encW_lt (w := 6) _⟩,
      hex_faceCodes ⟨j % 18, mod_lt j⟩ hx ⟨_, encW_lt (w := 6) _⟩⟩
  · simp [hx] at hx'
  · simp [hx] at hx'
  · rw [← map_add, code_x_push, code_z_push]
    exact ⟨sq_faceCodes ⟨j % 18, mod_lt j⟩ hx ⟨_, encW_lt (w := 4) _⟩,
      sq_faceCodes ⟨j % 18, mod_lt j⟩ hx ⟨_, encW_lt (w := 4) _⟩⟩

/-- The table of the codes of the `X` parts of the flagged errors of one fault. -/
def QX (j : ℕ) (c : Fin 3 → F2) : List ℕ :=
  if j < 18 then hookTab (j % 18) (ThreeFlag.fcode3 c) else dataTab (j % 18) (ThreeFlag.fcode3 c)

/-- The table of the codes of the `Z` parts of the flagged errors of one fault. -/
def QZ (j : ℕ) (c : Fin 3 → F2) : List ℕ :=
  if j < 18 then dataTab (j % 18) (ThreeFlag.fcode3 c) else hookTab (j % 18) (ThreeFlag.fcode3 c)

/-- **The parts of the flagged errors of one fault lie in the tables.** -/
theorem codes1_mem {j : ℕ} {c : Fin 3 → F2} {h : Symp (Fin 37) F2}
    (hh : h ∈ flagged j c 1) : code (Symp.x h) ∈ QX j c ∧ code (Symp.z h) ∈ QZ j c := by
  unfold flagged at hh
  split_ifs at hh with hcond hhex
  · obtain ⟨hj, hc, -⟩ := hcond
    obtain ⟨φ, hcount, rfl, rfl⟩ := hh
    obtain ⟨hx1, hz1, hx2, hz2⟩ := patterns_one φ hcount.le hc
    rw [code_x_push, code_z_push]
    have tH := hex_hook_table ⟨j % 18, mod_lt j⟩ hhex
      ⟨_, ThreeFlag.fcode3_lt (FlagCircuit.schedFlag threeFlagSix φ)⟩
    have tD := hex_data_table ⟨j % 18, mod_lt j⟩ hhex
      ⟨_, ThreeFlag.fcode3_lt (FlagCircuit.schedFlag threeFlagSix φ)⟩
    by_cases hjX : j < 18
    · have hX : isX j = true := by simp [isX, hjX]
      simp only [hexCirc, hX, Tri19Flag.mask_ctrlOf_true, map_add, Symp.x_mk, Symp.z_mk,
        zero_add, QX, QZ, hjX, ↓reduceIte]
      exact ⟨tH ⟨_, encW_lt (w := 6) _⟩ hx1, tD ⟨_, encW_lt (w := 6) _⟩ hz2⟩
    · have hX : isX j = false := by simp [isX, hjX]
      simp only [hexCirc, hX, Tri19Flag.mask_ctrlOf_false, map_add, Symp.x_mk, Symp.z_mk,
        zero_add, QX, QZ, hjX, ↓reduceIte]
      exact ⟨tD ⟨_, encW_lt (w := 6) _⟩ hx2, tH ⟨_, encW_lt (w := 6) _⟩ hz1⟩
  · obtain ⟨hj, hc, -⟩ := hcond
    obtain ⟨b, rfl, φ, hcount, hflag, rfl⟩ := hh
    have hb : b = 1 := by
      rcases F2.eq_zero_or_eq_one b with rfl | h1
      · exact absurd ((Tri17Flag.emb3_eq_zero 0).2 rfl) hc
      · exact h1
    subst hb
    obtain ⟨m, hm1, hmv, hx1, hz1, hx2, hz2⟩ :=
      FlagFaults.patterns_four φ (by omega) (by rw [hflag]; exact one_ne_zero)
    have hm : m = 1 := by omega
    subst hm
    have hfc : ThreeFlag.fcode3 (Tri17Flag.emb3 1) = 1 := rfl
    have hsq : isHex (j % 18) = false := by simpa using hhex
    have hH := sq_hook_table ⟨j % 18, mod_lt j⟩ hsq
    have hD := sq_data_table ⟨j % 18, mod_lt j⟩ hsq
    rw [code_x_push, code_z_push]
    by_cases hjX : j < 18
    · have hX : isX j = true := by simp [isX, hjX]
      simp only [sqCirc, hX, Tri19Flag.mask_ctrlOf_true, map_add, Symp.x_mk, Symp.z_mk,
        zero_add, QX, QZ, hjX, ↓reduceIte, hfc]
      exact ⟨hH ⟨_, encW_lt (w := 4) _⟩ hx1, hD ⟨_, encW_lt (w := 4) _⟩ hz2⟩
    · have hX : isX j = false := by simp [isX, hjX]
      simp only [sqCirc, hX, Tri19Flag.mask_ctrlOf_false, map_add, Symp.x_mk, Symp.z_mk,
        zero_add, QX, QZ, hjX, ↓reduceIte, hfc]
      exact ⟨hD ⟨_, encW_lt (w := 4) _⟩ hx2, hH ⟨_, encW_lt (w := 4) _⟩ hz1⟩
  · exact absurd hh (Set.notMem_empty _)

theorem QX_closed (j : ℕ) (c : Fin 3 → F2) : ∀ a ∈ QX j c, ∀ b ∈ QX j c, a ^^^ b ∈ oneCodes := by
  have h := tab_closed ⟨j % 18, mod_lt j⟩ ⟨_, ThreeFlag.fcode3_lt c⟩
  unfold QX
  split_ifs
  · exact h.1
  · exact h.2

theorem QZ_closed (j : ℕ) (c : Fin 3 → F2) : ∀ a ∈ QZ j c, ∀ b ∈ QZ j c, a ^^^ b ∈ oneCodes := by
  have h := tab_closed ⟨j % 18, mod_lt j⟩ ⟨_, ThreeFlag.fcode3_lt c⟩
  unfold QZ
  split_ifs
  · exact h.2
  · exact h.1

/-- **The flagged errors of the circuits are distinguishable for three faults** on the
`[[37, 1, 7]]` color code. -/
theorem flagDistinguishable : FlagDistinguishable tri37.toStabCode.hat flagged 3 :=
  flagDistinguishable_three_of_codes tri37.toCSSCode.isCSSSplit code_add code_add
    (fun _ _ _ _ _ _ hh hh' => (face_mem hh hh').1)
    (fun j c _ _ hh hh' => QX_closed j c _ (codes1_mem hh).1 _ (codes1_mem hh').1)
    (fun _ _ _ _ _ _ hh hh' => (face_mem hh hh').2)
    (fun j c _ _ hh hh' => QZ_closed j c _ (codes1_mem hh).2 _ (codes1_mem hh').2)
    codeConditions codeConditions mem_x_of_code_ne mem_z_of_code_ne

/-! ### The measured Paulis -/

theorem pauliOf_rows : ∀ f : Fin 18, pauliOf f = Symp.mk (tri37.checkMatrix.row f) 0 ∧
    pauliOf (f + 18) = Symp.mk 0 (tri37.checkMatrix.row f) := by
  decide +kernel

theorem span_pauliOf :
    Submodule.span F2 (Set.range fun j : Fin 36 => pauliOf j) = tri37.toStabCode.hat := by
  refine span_eq_hat_ofCheck tri37.checkMatrix tri37.checkMatrix
    tri37.checkMatrix_mul_transpose_eq_zero _ ?_ (fun k => ⟨⟨k, by omega⟩, (pauliOf_rows k).1⟩)
    (fun k => ⟨⟨k + 18, by omega⟩, (pauliOf_rows k).2⟩)
  rintro _ ⟨j, rfl⟩
  change pauliOf j ∈ (CSSCode.ofCheck _ _ _).toStabCode.hat
  rw [CSSCode.mem_hat_toStabCode]
  by_cases hj : j.val < 18
  · rw [(pauliOf_rows ⟨j, hj⟩).1, Symp.x_mk, Symp.z_mk]
    exact ⟨LinearCode.row_mem_ofGenerator _ _, Submodule.zero_mem _⟩
  · have h := (pauliOf_rows ⟨j - 18, by omega⟩).2
    rw [show ((⟨j - 18, by omega⟩ : Fin 18) : ℕ) + 18 = j by simp; omega] at h
    rw [h, Symp.x_mk, Symp.z_mk]
    exact ⟨Submodule.zero_mem _, LinearCode.row_mem_ofGenerator _ _⟩

/-! ### Fault-tolerant error correction -/

/-- **Flag fault-tolerant error correction of the `[[37, 1, 7]]` color code for three faults.**
The thirty-six checks are measured with three flag qubits on the hexagons (`X`- and `Z`-type)
and one flag qubit on the squares; the block-restart protocol with blocks of sixteen rounds and
at most four blocks satisfies ECRP and ECCP for three faults. -/
theorem flagShorEC_isFTEC :
    (flagShorEC gadget 36 pauliOf flagged 3 16 4).IsFTEC tri37.toStabCode.hat 3 :=
  PauliFrame.flagShorEC_isFTEC (tri37.toStabCode.hat_le_dual) span_pauliOf
    (fun _ hj => gadget_isTFlag hj) flagDistinguishable le_rfl le_rfl

end Tri37Flag

end PauliFrame
