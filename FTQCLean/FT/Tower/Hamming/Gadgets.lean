/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Reflect.Num

/-!
# The gadgets of the quantum Hamming code `Q_r`, uniformly in `r`

Instruction lists, for every number `r` of checks, of the gadgets of the quantum Hamming code
`Q_r` on `n = 2^r - 1` qubits (Yamasaki–Koashi, arXiv:2207.08826v3, Section "Gadgets", with
Steane's error correction and verified ancilla preparation; Gottesman, *Surviving as a Quantum
Computer in a Classical World*, Sections 12.1–12.4). Qubit `j` of a block of `n` qubits starting
at `b` is the number `b + j`; it carries the column `j + 1` of the binary Hamming matrix. The
pivots are the qubits `2^i - 1`, the columns of weight one.

* `encZero r b` prepares `|0̄⟩^{⊗K_r}` on the block at `b`: `|+⟩` on the pivots, `|0⟩` elsewhere,
  then a controlled-NOT from the pivot `2^i - 1` to every other qubit `j` with bit `i` of `j + 1`
  set (the encoder of the code `C_r^⊥` spanned by the rows of the Hamming matrix).
* `encPlus r b` prepares `|+̄⟩^{⊗K_r}`: the same circuit in the conjugate basis.
* `prepZero r`, `prepPlus r`: three encoded blocks, the second and third used to verify the
  first by a transversal controlled-NOT and a transversal measurement.
* `ecList r`: Steane's error correction of the data block `0` with an `X`-syndrome ancilla
  `|+̄⟩` at `n` verified by two ancillas at `2n` and `3n`, and a `Z`-syndrome ancilla `|0̄⟩` at
  `4n` verified by two ancillas at `5n` and `6n`.

The main results are the size bounds: `prepZero r` and `prepPlus r` have at most
`(3r + 7)(2^r - 1) ≤ 10 · 4^r` instructions and `ecList r` at most `(6r + 18)(2^r - 1) ≤
24 · 4^r`, and they use only the qubits below `3n`, respectively `7n`. For `r = 4` the lists have
`189` and `438` instructions; these are the lists of `tools/hamming_design/design.py`, whose
single-fault check (by frame simulation) passes for `r = 4`.

**Scope restriction (no single-fault certificate):** the fault tolerance of these gadgets is not
proved here, neither uniformly in `r` nor for `r = 4`; it is checked for `r = 4` only by the
Python script. Documented in `docs/paper-gaps/yamasaki_koashi_registers.tex`.

## Main definitions and results

* `FTQCLean.Tower.Hamming.Gadgets.encZero`, `encPlus`, `prepZero`, `prepPlus`, `ecList`.
* `length_prepZero_le`, `length_prepPlus_le`, `length_ecList_le`: the size bounds.
* `prepZero_lt`, `prepPlus_lt`, `ecList_lt`: the qubits used.
-/

namespace FTQCLean.Tower.Hamming.Gadgets

open FTQCLean.Tower.Reflect

/-- The number `n = 2^r - 1` of qubits of `Q_r` (Yamasaki–Koashi, arXiv:2207.08826v3, eq.
`N_r`). -/
def blockLen (r : ℕ) : ℕ := 2 ^ r - 1

/-- Whether qubit `j` is a pivot: `j + 1` is a power of two below `2^r`. -/
def isPiv (r j : ℕ) : Bool := (List.range r).any fun i => j == 2 ^ i - 1

/-- The controlled-NOTs of the encoder: from the pivot `2^i - 1` to every other qubit `j` with
bit `i` of `j + 1` set (Gottesman, Section 12.4, the encoder of a CSS code from a generator
matrix in standard form). -/
def encPairs (r : ℕ) : List (ℕ × ℕ) :=
  (List.range r).flatMap fun i =>
    ((List.range (blockLen r)).filter fun j => j != 2 ^ i - 1 && (j + 1).testBit i).map
      fun j => (2 ^ i - 1, j)

/-- The encoder of `|0̄⟩^{⊗K_r}` on the block starting at `b` (Gottesman, Section 12.4). -/
def encZero (r b : ℕ) : List RawOp :=
  (List.range (blockLen r)).map (fun j =>
      if isPiv r j then ⟨.prepPlus, b + j, b + j⟩ else ⟨.prep0, b + j, b + j⟩) ++
    (encPairs r).map fun p => ⟨.cnot, b + p.1, b + p.2⟩

/-- The encoder of `|+̄⟩^{⊗K_r}` on the block starting at `b`: `encZero` in the conjugate
basis (Gottesman, Section 12.4). -/
def encPlus (r b : ℕ) : List RawOp :=
  (List.range (blockLen r)).map (fun j =>
      if isPiv r j then ⟨.prep0, b + j, b + j⟩ else ⟨.prepPlus, b + j, b + j⟩) ++
    (encPairs r).map fun p => ⟨.cnot, b + p.2, b + p.1⟩

/-- The transversal controlled-NOT from the block at `c` to the block at `t` (Gottesman,
Section 12.1). -/
def transv (r c t : ℕ) : List RawOp :=
  (List.range (blockLen r)).map fun j => ⟨.cnot, c + j, t + j⟩

/-- The transversal destructive measurement of kind `k` of the block at `b`. -/
def measAll (r : ℕ) (k : Kind) (b : ℕ) : List RawOp :=
  (List.range (blockLen r)).map fun j => ⟨k, b + j, b + j⟩

/-- The verified preparation of `|0̄⟩^{⊗K_r}`: three encoded blocks, the first verified against
the second and the third by a transversal controlled-NOT and a transversal measurement of `Z`
(Gottesman, Section 12.3; Yamasaki–Koashi, arXiv:2207.08826v3, Section "Gadgets"). -/
def prepZero (r : ℕ) : List RawOp :=
  let n := blockLen r
  encZero r 0 ++ encZero r n ++ encZero r (2 * n) ++ transv r 0 n ++ measAll r .measZ n ++
    transv r 0 (2 * n) ++ measAll r .measZ (2 * n)

/-- The verified preparation of `|+̄⟩^{⊗K_r}`, the conjugate of `prepZero` (Gottesman,
Section 12.3). -/
def prepPlus (r : ℕ) : List RawOp :=
  let n := blockLen r
  encPlus r 0 ++ encPlus r n ++ encPlus r (2 * n) ++ transv r n 0 ++ measAll r .measX n ++
    transv r (2 * n) 0 ++ measAll r .measX (2 * n)

/-- Steane's error correction of the data block `0` with verified ancillas (Gottesman, Section
12.4; Yamasaki–Koashi, arXiv:2207.08826v3, Section "Gadgets"): the ancilla `|+̄⟩` at `n`,
verified by the blocks at `2n` and `3n`, takes the `Z`-syndrome of the data by a transversal
controlled-NOT and a measurement of `Z`; the ancilla `|0̄⟩` at `4n`, verified by the blocks at
`5n` and `6n`, takes the `X`-syndrome by a transversal controlled-NOT and a measurement of `X`. -/
def ecList (r : ℕ) : List RawOp :=
  let n := blockLen r
  encPlus r n ++ encPlus r (2 * n) ++ transv r (2 * n) n ++ measAll r .measX (2 * n) ++
    encPlus r (3 * n) ++ transv r (3 * n) n ++ measAll r .measX (3 * n) ++ transv r 0 n ++
    measAll r .measZ n ++ encZero r (4 * n) ++ encZero r (5 * n) ++ transv r (4 * n) (5 * n) ++
    measAll r .measZ (5 * n) ++ encZero r (6 * n) ++ transv r (4 * n) (6 * n) ++
    measAll r .measZ (6 * n) ++ transv r (4 * n) 0 ++ measAll r .measX (4 * n)

/-! ### Sizes -/

theorem length_encPairs_le (r : ℕ) : (encPairs r).length ≤ r * blockLen r := by
  rw [encPairs, List.length_flatMap]
  have h : ∀ x ∈ (List.range r).map (fun i =>
      (((List.range (blockLen r)).filter fun j => j != 2 ^ i - 1 && (j + 1).testBit i).map
        fun j => (2 ^ i - 1, j)).length), x ≤ blockLen r := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (List.length_range ▸ le_rfl)
  have := List.sum_le_length_nsmul _ _ h
  simpa [List.length_map, List.length_range, smul_eq_mul] using this

theorem length_encZero_le (r b : ℕ) : (encZero r b).length ≤ (r + 1) * blockLen r := by
  have := length_encPairs_le r
  simp only [encZero, List.length_append, List.length_map, List.length_range]
  nlinarith

theorem length_encPlus_le (r b : ℕ) : (encPlus r b).length ≤ (r + 1) * blockLen r := by
  have := length_encPairs_le r
  simp only [encPlus, List.length_append, List.length_map, List.length_range]
  nlinarith

theorem blockLen_le_four_pow (r : ℕ) : blockLen r ≤ 4 ^ r := by
  rw [blockLen]
  exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (by norm_num) r)

theorem mul_blockLen_le (r : ℕ) : r * blockLen r ≤ 4 ^ r := by
  have h1 : r ≤ 2 ^ r := Nat.lt_two_pow_self.le
  have h2 : (4 : ℕ) ^ r = 2 ^ r * 2 ^ r := by rw [← mul_pow]; norm_num
  have h3 : blockLen r ≤ 2 ^ r := Nat.sub_le _ _
  rw [h2]
  exact Nat.mul_le_mul h1 h3

/-- **The size of the verified preparation of `|0̄⟩^{⊗K_r}`**: at most `(3r + 7)(2^r - 1)`
instructions (Yamasaki–Koashi, arXiv:2207.08826v3, Section "Gadgets": the gadgets of `Q_r` have
size polynomial in `N_r`). -/
theorem length_prepZero_le (r : ℕ) : (prepZero r).length ≤ (3 * r + 7) * blockLen r := by
  have h := length_encZero_le r
  simp only [prepZero, transv, measAll, List.length_append, List.length_map,
    List.length_range]
  nlinarith [h 0, h (blockLen r), h (2 * blockLen r)]

/-- **The size of the verified preparation of `|+̄⟩^{⊗K_r}`**: at most `(3r + 7)(2^r - 1)`
instructions. -/
theorem length_prepPlus_le (r : ℕ) : (prepPlus r).length ≤ (3 * r + 7) * blockLen r := by
  have h := length_encPlus_le r
  simp only [prepPlus, transv, measAll, List.length_append, List.length_map,
    List.length_range]
  nlinarith [h 0, h (blockLen r), h (2 * blockLen r)]

/-- **The size of Steane's error correction of `Q_r`**: at most `(6r + 18)(2^r - 1)`
instructions. -/
theorem length_ecList_le (r : ℕ) : (ecList r).length ≤ (6 * r + 18) * blockLen r := by
  have h := length_encZero_le r
  have h' := length_encPlus_le r
  simp only [ecList, transv, measAll, List.length_append, List.length_map, List.length_range]
  nlinarith [h (4 * blockLen r), h (5 * blockLen r), h (6 * blockLen r), h' (blockLen r),
    h' (2 * blockLen r), h' (3 * blockLen r)]

/-- The size bound `c · 4^r` for the preparations, with `c = 10`. -/
theorem length_prepZero_le_four_pow (r : ℕ) : (prepZero r).length ≤ 10 * 4 ^ r := by
  have h := length_prepZero_le r
  have h1 := mul_blockLen_le r
  have h2 := blockLen_le_four_pow r
  nlinarith

/-- The size bound `c · 4^r` for the preparation of `|+̄⟩^{⊗K_r}`, with `c = 10`. -/
theorem length_prepPlus_le_four_pow (r : ℕ) : (prepPlus r).length ≤ 10 * 4 ^ r := by
  have h := length_prepPlus_le r
  have h1 := mul_blockLen_le r
  have h2 := blockLen_le_four_pow r
  nlinarith

/-- The size bound `c · 4^r` for error correction, with `c = 24`. -/
theorem length_ecList_le_four_pow (r : ℕ) : (ecList r).length ≤ 24 * 4 ^ r := by
  have h := length_ecList_le r
  have h1 := mul_blockLen_le r
  have h2 := blockLen_le_four_pow r
  nlinarith

/-- For `r = 4` the preparations have `189` instructions and error correction `438`, as in
`tools/hamming_design/design.py`. -/
theorem length_four :
    (prepZero 4).length = 189 ∧ (prepPlus 4).length = 189 ∧ (ecList 4).length = 438 := by
  decide +kernel

/-! ### The qubits used -/

theorem encPairs_lt {r : ℕ} {p : ℕ × ℕ} (hp : p ∈ encPairs r) :
    p.1 < blockLen r ∧ p.2 < blockLen r := by
  simp only [encPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hp
  obtain ⟨i, hi, j, ⟨hj, -⟩, rfl⟩ := hp
  refine ⟨?_, hj⟩
  have : 2 ^ i < 2 ^ r := Nat.pow_lt_pow_right (by norm_num) hi
  have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  simp only [blockLen]
  omega

/-- A list of instructions acting only on the qubits of `[b, b + m)`. -/
def Within (b m : ℕ) (L : List RawOp) : Prop :=
  ∀ o ∈ L, b ≤ o.q0 ∧ o.q0 < b + m ∧ b ≤ o.q1 ∧ o.q1 < b + m

theorem Within.append {b m : ℕ} {L L' : List RawOp} (h : Within b m L) (h' : Within b m L') :
    Within b m (L ++ L') := by
  intro o ho
  rcases List.mem_append.1 ho with ho | ho
  exacts [h o ho, h' o ho]

theorem Within.mono {b m b' m' : ℕ} {L : List RawOp} (h : Within b m L) (hb : b' ≤ b)
    (hm : b + m ≤ b' + m') : Within b' m' L := by
  intro o ho
  have := h o ho
  omega

theorem within_encZero (r b : ℕ) : Within b (blockLen r) (encZero r b) := by
  intro o ho
  simp only [encZero, List.mem_append, List.mem_map, List.mem_range] at ho
  rcases ho with ⟨j, hj, rfl⟩ | ⟨p, hp, rfl⟩
  · split <;> (dsimp only; omega)
  · have := encPairs_lt hp
    dsimp only
    omega

theorem within_encPlus (r b : ℕ) : Within b (blockLen r) (encPlus r b) := by
  intro o ho
  simp only [encPlus, List.mem_append, List.mem_map, List.mem_range] at ho
  rcases ho with ⟨j, hj, rfl⟩ | ⟨p, hp, rfl⟩
  · split <;> (dsimp only; omega)
  · have := encPairs_lt hp
    dsimp only
    omega

theorem within_measAll (r : ℕ) (k : Kind) (b : ℕ) : Within b (blockLen r) (measAll r k b) := by
  intro o ho
  simp only [measAll, List.mem_map, List.mem_range] at ho
  obtain ⟨j, hj, rfl⟩ := ho
  dsimp only
  omega

theorem within_transv (r c t m : ℕ) (hc : c + blockLen r ≤ m) (ht : t + blockLen r ≤ m) :
    Within 0 m (transv r c t) := by
  intro o ho
  simp only [transv, List.mem_map, List.mem_range] at ho
  obtain ⟨j, hj, rfl⟩ := ho
  dsimp only
  omega

/-- The verified preparation of `|0̄⟩^{⊗K_r}` acts on the qubits below `3 (2^r - 1)`. -/
theorem prepZero_lt (r : ℕ) : Within 0 (3 * blockLen r) (prepZero r) := by
  have := within_encZero r
  have hm := within_measAll r .measZ
  refine ((((((this 0).mono le_rfl ?_).append ((this _).mono (Nat.zero_le _) ?_)).append
    ((this _).mono (Nat.zero_le _) ?_)).append (within_transv _ _ _ _ ?_ ?_)).append
    ((hm _).mono (Nat.zero_le _) ?_)).append (within_transv _ _ _ _ ?_ ?_) |>.append
    ((hm _).mono (Nat.zero_le _) ?_) <;> omega

/-- The verified preparation of `|+̄⟩^{⊗K_r}` acts on the qubits below `3 (2^r - 1)`. -/
theorem prepPlus_lt (r : ℕ) : Within 0 (3 * blockLen r) (prepPlus r) := by
  have := within_encPlus r
  have hm := within_measAll r .measX
  refine ((((((this 0).mono le_rfl ?_).append ((this _).mono (Nat.zero_le _) ?_)).append
    ((this _).mono (Nat.zero_le _) ?_)).append (within_transv _ _ _ _ ?_ ?_)).append
    ((hm _).mono (Nat.zero_le _) ?_)).append (within_transv _ _ _ _ ?_ ?_) |>.append
    ((hm _).mono (Nat.zero_le _) ?_) <;> omega

/-- Error correction acts on the qubits below `7 (2^r - 1)`. -/
theorem ecList_lt (r : ℕ) : Within 0 (7 * blockLen r) (ecList r) := by
  intro o ho
  have hZ := within_encZero r
  have hP := within_encPlus r
  have hX := within_measAll r .measX
  have hZm := within_measAll r .measZ
  have hT := fun c t (hc : c + blockLen r ≤ 7 * blockLen r) (ht : t + blockLen r ≤ 7 *
    blockLen r) => within_transv r c t _ hc ht
  simp only [ecList, List.mem_append] at ho
  rcases ho with ((((((((((((((((ho | ho) | ho) | ho) | ho) | ho) | ho) | ho) | ho) | ho) | ho) |
    ho) | ho) | ho) | ho) | ho) | ho) | ho
  all_goals first
    | (have := hZ _ o ho; omega) | (have := hP _ o ho; omega) | (have := hX _ o ho; omega)
    | (have := hZm _ o ho; omega) | (have := hT _ _ (by omega) (by omega) o ho; omega)

end FTQCLean.Tower.Hamming.Gadgets
