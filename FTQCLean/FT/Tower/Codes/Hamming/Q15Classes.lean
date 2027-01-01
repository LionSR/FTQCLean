/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Hamming.Q15Parities
import FTQCLean.FT.Tower.Certificates.CosetTable

/-!
# Classes of strings of `Q_4` and their encodings as numbers

The class of a string of fifteen bits (`Q15.clsV`: its Hamming syndrome and its seven logical
parities) determines it up to the stabilizers of the `[[15, 7, 3]]` quantum Hamming code `Q_4`
(Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 5.2): a string of
class `0` is a stabilizer vector, the class of `Q15.repc u` is `u`, and the class of the qubit
`j` is the column `Q15.colV j` of the class matrix. A Pauli error whose two classes are `0` or
the column of one qubit is a stabilizer up to one error.

Binary vectors are encoded as numbers bitwise (`Q15.natV`), additively for the exclusive or, so
that the single-fault tests of the preparations and of error correction run on numbers
(Yamasaki–Koashi, arXiv:2207.08826v3, Section "Gadgets").

## Main statements

* `FTQCLean.Tower.Hamming.Q15.clsV_repc`, `FTQCLean.Tower.Hamming.Q15.mem_C_X_of_clsV`: the
  classes.
* `FTQCLean.Tower.Hamming.Q15.exists_hat_of_cls`,
  `FTQCLean.Tower.Hamming.Q15.exists_zeroSpace_of_cls`,
  `FTQCLean.Tower.Hamming.Q15.exists_plusSpace_of_cls`: errors at most one error away from the
  stabilizer spaces.
* `FTQCLean.Tower.Hamming.Q15.natV_add`, `FTQCLean.Tower.Hamming.Q15.natV_colV`,
  `FTQCLean.Tower.Hamming.Q15.natV_clsV_rep1`: the encodings.
-/

open Matrix PauliFrame

namespace FTQCLean.Tower.Hamming.Q15

open Reflect FTQCLean.Tower.CSS _root_.FTQCLean.Tower.Hamming.Gadgets

/-! ### Classes -/

/-- The first four entries of the class of a string are its Hamming syndrome. -/
theorem synOf_clsV (w : Fin 15 → F2) : synOf (clsV w) = hmat *ᵥ w :=
  funext fun i => (synV_apply w i).symm

theorem clsMat_natAdd : ∀ (a : Fin 7) (j : Fin 15), clsMat (Fin.natAdd 4 a) j = lvec a j := by
  decide

/-- The last seven entries of the class of a string are its logical parities. -/
theorem clsV_natAdd (w : Fin 15 → F2) (a : Fin 7) : clsV w (Fin.natAdd 4 a) = lvec a ⬝ᵥ w := by
  change (fun j => clsMat (Fin.natAdd 4 a) j) ⬝ᵥ w = _
  rw [show (fun j => clsMat (Fin.natAdd 4 a) j) = lvec a from funext (clsMat_natAdd a)]

/-- A class is determined by its syndrome and its logical parities. -/
theorem cls_ext {u v : Fin 11 → F2} (hs : synOf u = synOf v)
    (hl : ∀ a : Fin 7, u (Fin.natAdd 4 a) = v (Fin.natAdd 4 a)) : u = v := by
  funext i
  by_cases h : i.val < 4
  · simpa [synOf] using congrFun hs ⟨i.val, h⟩
  · have := hl ⟨i.val - 4, by omega⟩
    have e : Fin.natAdd 4 (⟨i.val - 4, by omega⟩ : Fin 7) = i := Fin.ext (by simp; omega)
    rwa [e] at this

theorem lword_eq_mulVec (c : Fin 7 → F2) : lword lvec c = (lmat lvec)ᵀ *ᵥ c := by
  rw [lword_eq_vecMul, ← vecMul_transpose, transpose_transpose]

theorem hmat_mulVec_lword (c : Fin 7 → F2) : hmat *ᵥ lword lvec c = 0 := by
  rw [lword_eq_mulVec, mulVec_mulVec, hmat_mul_lmat_transpose, zero_mulVec]

theorem lvec_dotProduct_lword (a : Fin 7) (c : Fin 7 → F2) : lvec a ⬝ᵥ lword lvec c = c a := by
  have h : lmat lvec *ᵥ lword lvec c = c := by
    rw [lword_eq_mulVec, mulVec_mulVec, lmat_mul_transpose, one_mulVec]
  exact congrFun h a

/-- The word `Q15.repc u` has the syndrome of the class `u`. -/
theorem hmat_mulVec_repc (u : Fin 11 → F2) : hmat *ᵥ repc u = synOf u := by
  rw [repc, mulVec_add, hmat_mulVec_rep1, hmat_mulVec_lword, add_zero]

/-- **The class of `Q15.repc u` is `u`.** -/
theorem clsV_repc (u : Fin 11 → F2) : clsV (repc u) = u := by
  refine cls_ext (by rw [synOf_clsV, hmat_mulVec_repc]) fun a => ?_
  rw [clsV_natAdd, repc, dotProduct_add, lvec_dotProduct_lword, dotProduct_comm (lvec a),
    add_comm (u _), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- **A string of class `0` is a stabilizer vector** of `Q_4` (Gottesman, Section 5.2). -/
theorem mem_C_X_of_clsV {w : Fin 15 → F2} (h : clsV w = 0) : w ∈ code.C_X := by
  have hw := (add_lword_mem_iff w 0).2 ⟨by rw [← synOf_clsV, h]; rfl, ?_⟩
  · have h0 : lword lvec (0 : Fin 7 → F2) = 0 := by funext b; simp [lword]
    rwa [h0, add_zero] at hw
  · funext a
    have := congrFun h (Fin.natAdd 4 a)
    rw [clsV_natAdd] at this
    simpa [lmat, mulVec, dotProduct_comm] using this

/-- A string with trivial Hamming syndrome commutes with the stabilizers of `Q_4`. -/
theorem mem_dual_of_hmat_mulVec {v : Fin 15 → F2} (h : hmat *ᵥ v = 0) : v ∈ code.C_X.dual := by
  rw [LinearCode.mem_dual]
  intro x hx
  obtain ⟨c, rfl⟩ := (mem_C_X x).1 hx
  rw [← dotProduct_mulVec, h, dotProduct_zero]

/-- The class of the qubit `j`: the column `j` of the class matrix. -/
def colV (j : Fin 15) : Fin 11 → F2 := fun i => clsMat i j

theorem clsV_single (j : Fin 15) : clsV (Pi.single j 1) = colV j :=
  mulVec_single_one clsMat j

theorem hmat_mulVec_single (j : Fin 15) : hmat *ᵥ Pi.single j 1 = synOf (colV j) := by
  rw [← clsV_single, synOf_clsV]

/-! ### Errors at most one error away from the stabilizer spaces -/

theorem weight_single_le (j : Fin 15) (a b : F2) :
    Symp.weight (Symp.mk (Pi.single j a) (Pi.single j b)) ≤ 1 :=
  (weight_mk_le_card {j} fun i hi => by
    have hij : i ≠ j := by simpa using hi
    exact ⟨Pi.single_eq_of_ne hij _, Pi.single_eq_of_ne hij _⟩).trans (by simp)

theorem add_self_vec {n : ℕ} (u : Fin n → F2) : u + u = 0 :=
  funext fun i => CharTwo.add_self_eq_zero (u i)

theorem exists_clsV_add_single {w : Fin 15 → F2} {j : Fin 15}
    (h : clsV w = 0 ∨ clsV w = colV j) : ∃ a : F2, clsV (w + Pi.single j a) = 0 := by
  rcases h with h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by rw [map_add, h, clsV_single, add_self_vec]⟩

theorem exists_hmat_add_single {w : Fin 15 → F2} {j : Fin 15}
    (h : hmat *ᵥ w = 0 ∨ hmat *ᵥ w = synOf (colV j)) :
    ∃ a : F2, hmat *ᵥ (w + Pi.single j a) = 0 := by
  rcases h with h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by rw [mulVec_add, h, hmat_mulVec_single, add_self_vec]⟩

/-- **An error whose two classes are `0` or the class of the qubit `j` is a stabilizer up to an
error of weight at most one** (Gottesman, Section 5.2). -/
theorem exists_hat_of_cls {v : Symp (Fin 15) F2} (j : Fin 15)
    (hx : clsV (Symp.x v) = 0 ∨ clsV (Symp.x v) = colV j)
    (hz : clsV (Symp.z v) = 0 ∨ clsV (Symp.z v) = colV j) :
    ∃ g, Symp.weight g ≤ 1 ∧ v + g ∈ code.toStabCode.hat := by
  obtain ⟨a, ha⟩ := exists_clsV_add_single hx
  obtain ⟨b, hb⟩ := exists_clsV_add_single hz
  refine ⟨Symp.mk (Pi.single j a) (Pi.single j b), weight_single_le j a b,
    CSSCode.mem_hat_toStabCode.2 ⟨?_, ?_⟩⟩
  · rw [map_add, Symp.x_mk]
    exact mem_C_X_of_clsV ha
  · rw [C_Z_eq, map_add, Symp.z_mk]
    exact mem_C_X_of_clsV hb

/-- **An error whose `X` class is `0` or the class of the qubit `j`, and whose `Z` syndrome is
`0` or the syndrome of `j`, is in the stabilizer space of `|0̄…0̄⟩` up to one error.** -/
theorem exists_zeroSpace_of_cls {v : Symp (Fin 15) F2} (j : Fin 15)
    (hx : clsV (Symp.x v) = 0 ∨ clsV (Symp.x v) = colV j)
    (hz : hmat *ᵥ Symp.z v = 0 ∨ hmat *ᵥ Symp.z v = synOf (colV j)) :
    ∃ g, Symp.weight g ≤ 1 ∧ v + g ∈ zeroSpace code := by
  obtain ⟨a, ha⟩ := exists_clsV_add_single hx
  obtain ⟨b, hb⟩ := exists_hmat_add_single hz
  refine ⟨Symp.mk (Pi.single j a) (Pi.single j b), weight_single_le j a b,
    (mem_zeroSpace code).2 ⟨?_, ?_⟩⟩
  · rw [map_add, Symp.x_mk]
    exact mem_C_X_of_clsV ha
  · rw [map_add, Symp.z_mk]
    exact mem_dual_of_hmat_mulVec hb

/-- **An error whose `Z` class is `0` or the class of the qubit `j`, and whose `X` syndrome is
`0` or the syndrome of `j`, is in the stabilizer space of `|+̄…+̄⟩` up to one error.** -/
theorem exists_plusSpace_of_cls {v : Symp (Fin 15) F2} (j : Fin 15)
    (hz : clsV (Symp.z v) = 0 ∨ clsV (Symp.z v) = colV j)
    (hx : hmat *ᵥ Symp.x v = 0 ∨ hmat *ᵥ Symp.x v = synOf (colV j)) :
    ∃ g, Symp.weight g ≤ 1 ∧ v + g ∈ plusSpace code := by
  obtain ⟨a, ha⟩ := exists_clsV_add_single hz
  obtain ⟨b, hb⟩ := exists_hmat_add_single hx
  refine ⟨Symp.mk (Pi.single j b) (Pi.single j a), weight_single_le j b a,
    (mem_plusSpace code).2 ⟨?_, ?_⟩⟩
  · rw [C_Z_eq, map_add, Symp.x_mk]
    exact mem_dual_of_hmat_mulVec hb
  · rw [C_Z_eq, map_add, Symp.z_mk]
    exact mem_C_X_of_clsV ha

/-! ### Encodings as numbers -/

/-- The bits of a binary vector. -/
def bitL {n : ℕ} (u : Fin n → F2) : List Bool := (List.finRange n).map fun i => decide (u i = 1)

/-- **The number of a binary vector**: the entry `i` is the bit `i`. -/
def natV {n : ℕ} (u : Fin n → F2) : ℕ := bitsOf (bitL u)

theorem natV_lt {n : ℕ} (u : Fin n → F2) : natV u < 2 ^ n := by
  have := bitsOf_lt (bitL u)
  rwa [bitL, List.length_map, List.length_finRange] at this

theorem testBit_natV {n : ℕ} (u : Fin n → F2) (i : ℕ) :
    (natV u).testBit i = if h : i < n then decide (u ⟨i, h⟩ = 1) else false := by
  rw [natV, testBit_bitsOf, bitL]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp
  · rw [List.getD_eq_default _ _ (by simpa using h)]

/-- The number of a sum is the exclusive or of the numbers. -/
theorem natV_add {n : ℕ} (u v : Fin n → F2) : natV (u + v) = natV u ^^^ natV v := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor, testBit_natV, testBit_natV, testBit_natV]
  split_ifs
  · exact Num.decide_add_eq_one _ _
  · rfl

@[simp] theorem natV_zero {n : ℕ} : natV (0 : Fin n → F2) = 0 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_natV]
  split_ifs <;> simp

theorem natV_injective {n : ℕ} : Function.Injective (natV (n := n)) := by
  intro u v h
  funext i
  have := congrArg (fun m => m.testBit i.val) h
  simp only [testBit_natV, i.isLt, ↓reduceDIte] at this
  revert this
  generalize u i = a
  generalize v i = b
  revert a b
  decide

theorem natV_eq_zero {n : ℕ} {u : Fin n → F2} : natV u = 0 ↔ u = 0 :=
  ⟨fun h => natV_injective (h.trans natV_zero.symm), fun h => h ▸ natV_zero⟩

/-- The number of the syndrome of a class is the number of the class modulo `16`. -/
theorem natV_synOf (u : Fin 11 → F2) : natV (synOf u) = natV u % 16 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.testBit_mod_two_pow, testBit_natV, testBit_natV]
  by_cases h : i < 4
  · rw [dite_eq_left h, dite_eq_left (by omega)]
    simp only [h, decide_true, Bool.true_and]
    rfl
  · rw [dite_eq_right h]
    simp [h]

/-- **The encoded values of a block of functionals are the number of their vector of values.** -/
theorem bitsOf_map_finRange {α : Type*} {n : ℕ} (fn : Fin n → α) (A : α → F2) (u : Fin n → F2)
    (h : ∀ i, A (fn i) = u i) :
    bitsOf (((List.finRange n).map fn).map fun f => decide (A f = 1)) = natV u := by
  rw [List.map_map, natV, bitL]
  exact congrArg bitsOf (List.map_congr_left fun i _ => by simp [h])

theorem natV_ite {n : ℕ} (a b : Fin n → F2) :
    natV (if a = b then a else 0) = if natV a = natV b then natV a else 0 := by
  by_cases h : a = b
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (natV_injective.ne h), natV_zero]

/-- The numbers of the classes of the fifteen qubits. -/
def colT : List ℕ := [801, 450, 659, 596, 229, 310, 1031, 1208, 1369, 1642, 11, 1932, 13, 14, 15]

/-- The number of the class of the word of weight at most one with the syndrome of number `k`. -/
def r1N (k : ℕ) : ℕ := if k = 0 then 0 else colT.getD (k - 1) 0

theorem natV_colV : ∀ j : Fin 15, natV (colV j) = colT.getD j.val 0 := by
  decide +kernel

theorem natV_clsV_rep1 : ∀ s : Fin 4 → F2, natV (clsV (rep1 s)) = r1N (natV s) := by
  decide +kernel

/-- **A listed class is the class of a qubit.** -/
theorem exists_colV_of_mem {c : ℕ} (hc : c ∈ colT) : ∃ j : Fin 15, natV (colV j) = c := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  exact ⟨⟨j, hj⟩, by rw [natV_colV, List.getD_eq_getElem]⟩

/-- The functionals reading the class of the outcomes of the block measured from `s`. -/
def clsF (s : ℕ) : List Fn := (List.finRange 11).map fun i => ((0, 0), rowP s (clsL i))

end FTQCLean.Tower.Hamming.Q15
