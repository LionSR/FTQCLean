/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagCodeCertificateThree
import FTQCLean.Stabilizer.SyndromeSearch
import FTQCLean.FT.FlagColorCode17

/-!
# The `[[37, 1, 7]]` color code and its codes of error parts for three faults

The `6.6.6` triangular color code of distance `7` (`ColorCode2D.tri37`) has nine hexagons and
nine squares; each face carries an `X`-type and a `Z`-type check. The hexagons are measured
with three flags (`PauliFrame.threeFlagSix`), the squares with the two-ancilla circuit of Chao
and Reichardt. With the block-restart protocol of `FTQCLean.FT.FlagShorEC` this gives
fault-tolerant error correction (ECRP and ECCP) for three faults
(`Tri37Flag.flagShorEC_isFTEC` in `FTQCLean.FT.FlagColorCode37Circuits`), without hypotheses.
This file holds the code and the finite conditions on its codes.

Distinguishability uses the certificate of `FTQCLean.FT.FlagCodeCertificateThree`: the codes
(syndrome and parity) of the sums of two flagged errors of the same event lie in the codes of
the patterns on one face (`Tri37Flag.faceCodes`), and for one fault on each side in the
shorter list `Tri37Flag.oneCodes`, read off from the flagged patterns of one fault. The
remaining conditions compare these lists with the codes of the parts of weight at most two.

The gate orders are those of the faces in `ColorCode2D.tri37`, with the qubits in increasing
order.

## Main statements

* `ColorCode2D.tri37_numLogical`: the code encodes one logical qubit.
* `PauliFrame.Tri37Flag.mem_of_code_ne`: the logical criterion.
* `PauliFrame.Tri37Flag.codeConditions`: the finite conditions for three faults; their first
  part says that no logical operator has weight at most six.

Source: C. Chamberland, M. E. Beverland, *Flag fault-tolerant error correction with arbitrary
distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246; the two-ancilla circuit: R. Chao,
B. W. Reichardt, Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329.
-/

open Finset

namespace ColorCode2D

/-- The `[[37, 1, 7]]` `6.6.6` triangular 2D color code on `Fin 37` with nine hexagons and nine
squares. -/
def tri37 : ColorComplex2D (Fin 37) (Fin 18) where
  face := ![
    ({1, 2, 7, 8} : Finset (Fin 37)),
    {3, 4, 9, 10},
    {5, 6, 11, 12},
    {0, 1, 7, 13},
    {2, 3, 8, 9, 14, 15},
    {4, 5, 10, 11, 16, 17},
    {7, 8, 13, 14, 18, 19},
    {9, 10, 15, 16, 20, 21},
    {11, 12, 17, 22},
    {14, 15, 19, 20, 23, 24},
    {16, 17, 21, 22, 25, 26},
    {18, 19, 23, 27},
    {20, 21, 24, 25, 28, 29},
    {23, 24, 27, 28, 30, 31},
    {25, 26, 29, 32},
    {28, 29, 31, 32, 33, 34},
    {30, 31, 33, 35},
    {33, 34, 35, 36}
  ]
  color := ![0, 0, 0, 1, 1, 1, 2, 2, 2, 0, 0, 1, 1, 2, 2, 0, 1, 2]
  disjoint_same_color := by decide +kernel
  even_face := by decide +kernel
  even_inter := by decide +kernel

/-! ### Products of matrices on bits -/

/-- `List.all` by the recursor, which the kernel evaluates faster. -/
private def allR {α : Type} (l : List α) (p : α → Bool) : Bool :=
  List.rec true (fun a _ r => p a && r) l

private theorem of_allR {α : Type} {l : List α} {p : α → Bool} (h : allR l p = true) :
    ∀ a ∈ l, p a = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (p a && allR l p) = true at h
    rw [Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [h.1, ih h.2 x hx]

/-- The number of set bits of `x` below `w`, by the recursor. -/
private def popR (x w : ℕ) : ℕ := Nat.rec 0 (fun k r => r + Nat.land 1 (Nat.shiftRight x k)) w

private theorem sum_testBit (x w : ℕ) :
    ∑ k : Fin w, (if x.testBit k then (1 : F2) else 0) = (popR x w : F2) := by
  induction w with
  | zero => simp [popR]
  | succ w ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    simp only [Nat.testBit_eq_decide_div_mod_eq]
    change _ = ((popR x w + (1 &&& x >>> w) : ℕ) : F2)
    rw [Nat.one_and_eq_mod_two, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ w) with h | h <;> simp [h]

/-- A product of matrices over `F2` from the bits of the rows of the first factor and of the
columns of the second, checked entry by entry. -/
private theorem mul_eq_of_bits {l m n : ℕ} {M : Matrix (Fin l) (Fin n) F2}
    {N : Matrix (Fin n) (Fin m) F2} {T : Matrix (Fin l) (Fin m) F2} (R C : List ℕ)
    (hM : allR (List.finRange l) (fun i => allR (List.finRange n) fun k =>
      decide (M i k = if (R.getD i 0).testBit k then 1 else 0)) = true)
    (hN : allR (List.finRange m) (fun j => allR (List.finRange n) fun k =>
      decide (N k j = if (C.getD j 0).testBit k then 1 else 0)) = true)
    (hT : allR (List.finRange l) (fun i => allR (List.finRange m) fun j =>
      decide (((popR (R.getD i 0 &&& C.getD j 0) n : ℕ) : F2) = T i j)) = true) :
    M * N = T := by
  ext i j
  have hT := of_decide_eq_true
    (of_allR (of_allR hT i (List.mem_finRange i)) j (List.mem_finRange j))
  rw [Matrix.mul_apply, ← hT, ← sum_testBit]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [of_decide_eq_true (of_allR (of_allR hM i (List.mem_finRange i)) k (List.mem_finRange k)),
    of_decide_eq_true (of_allR (of_allR hN j (List.mem_finRange j)) k (List.mem_finRange k)),
    Nat.testBit_and]
  cases (R.getD i 0).testBit k <;> cases (C.getD j 0).testBit k <;> simp

/-- A right inverse of `tri37.checkMatrix`, certifying full rank `18`. -/
def tri37RightInverse : Matrix (Fin 37) (Fin 18) F2 :=
  Matrix.of fun v f =>
    match v.val with
    | 0 => ![1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1] f
    | 1 => ![1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0] f
    | 2 => ![0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1] f
    | 3 => ![0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1] f
    | 4 => ![0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0] f
    | 5 => ![0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] f
    | 7 => ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1] f
    | 9 => ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1] f
    | 11 => ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] f
    | 14 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1] f
    | 16 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0] f
    | 18 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0] f
    | 20 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1] f
    | 23 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0] f
    | 25 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] f
    | 28 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] f
    | 30 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1] f
    | 33 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] f
    | _ => 0

theorem tri37_checkMatrix_mul_rightInverse : tri37.checkMatrix * tri37RightInverse = 1 :=
  mul_eq_of_bits
    [390, 1560, 6240, 8323, 49932, 199728, 811392, 3245568, 4331520, 26787840,
    107151360, 143392768, 858783744, 3649044480, 4932501504, 33017561088, 46170898432,
    128849018880]
    [3, 15, 63, 1, 7, 31, 130, 520, 2080, 16517, 66071, 262274, 1065613, 8667143, 34685082,
    278135434, 1082408967, 9933177485]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tri37_finrank_C_X : Module.finrank F2 tri37.toCSSCode.C_X = 18 :=
  (LinearCode.finrank_ofGenerator_of_mul_eq_one tri37_checkMatrix_mul_rightInverse).trans
    (Fintype.card_fin 18)

/-- `tri37` encodes exactly `1` logical qubit. -/
theorem tri37_numLogical : tri37.toStabCode.numLogical = 1 := by
  have h := tri37.toCSSCode.numLogical_toStabCode_add
  rw [← tri37.isSelfDual, tri37_finrank_C_X, Fintype.card_fin] at h
  change tri37.toStabCode.numLogical + 18 + 18 = 37 at h
  omega

end ColorCode2D

namespace PauliFrame

namespace Tri37Flag

open ColorCode2D Matrix

/-! ### The code of a part: syndrome and parity -/

/-- The eighteen checks and the all-ones row. -/
def rowK : Matrix (Fin 19) (Fin 37) F2 :=
  Matrix.of fun r i => if h : r.val < 18 then tri37.checkMatrix ⟨r.val, h⟩ i else 1

/-- The code of a part: its syndrome (eighteen bits) and its parity (bit `18`), in binary. -/
def code (u : Fin 37 → F2) : ℕ := (SyndromePacking.bitmask 19).enc (rowK *ᵥ u)

theorem code_add (u v : Fin 37 → F2) : code (u + v) = code u ^^^ code v := by
  rw [code, Matrix.mulVec_add, ← (SyndromePacking.bitmask 19).add_enc]
  rfl

theorem code_zero : code 0 = 0 := by
  have h := code_add 0 0
  rwa [add_zero, Nat.xor_self] at h

theorem rowK_mulVec_eq_zero {c : Fin 37 → F2} (hc : c ∈ tri37.toCSSCode.C_X) : rowK *ᵥ c = 0 := by
  have hdual : c ∈ tri37.toCSSCode.C_Z.dual := tri37.toCSSCode.orth hc
  rw [ColorComplex2D.toCSSCode_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hdual
  have hone := tri37.one_mem_dual_C_X
  rw [LinearCode.mem_dual] at hone
  funext r
  by_cases hr : r.val < 18
  · have := congrFun hdual ⟨r.val, hr⟩
    simpa [rowK, mulVec, hr, dotProduct] using this
  · have := hone c hc
    simpa [rowK, mulVec, hr, dotProduct] using this

theorem code_one : code 1 = 262144 := by decide +kernel

/-- **The logical criterion**: a part with trivial syndrome lies in the stabilizer unless its
code is `2 ^ 18` (trivial syndrome, odd parity). -/
theorem mem_of_code_ne (u : Fin 37 → F2) (hu : u ∈ tri37.toCSSCode.C_Z.dual)
    (hc : code u ≠ 262144) : u ∈ tri37.toCSSCode.C_X := by
  rw [tri37.C_Z_dual_eq_sup_one (by decide) tri37_numLogical, Submodule.mem_sup] at hu
  obtain ⟨c, hcX, z, hz, rfl⟩ := hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simpa using hcX
  · exfalso
    apply hc
    have h0 : code c = 0 := by
      rw [code, rowK_mulVec_eq_zero hcX]
      decide
    rw [one_smul, code_add, h0, code_one]
    rfl

theorem mem_x_of_code_ne (u : Fin 37 → F2)
    (hu : Symp.mk u 0 ∈ Symp.dual tri37.toStabCode.hat) (hc : code u ≠ 262144) :
    Symp.mk u 0 ∈ tri37.toStabCode.hat := by
  rw [ColorComplex2D.toStabCode, CSSCode.mem_dual_hat_toStabCode, Symp.x_mk] at hu
  rw [ColorComplex2D.toStabCode, CSSCode.mem_hat_toStabCode, Symp.x_mk, Symp.z_mk]
  exact ⟨mem_of_code_ne u hu.1 hc, Submodule.zero_mem _⟩

theorem mem_z_of_code_ne (u : Fin 37 → F2)
    (hu : Symp.mk 0 u ∈ Symp.dual tri37.toStabCode.hat) (hc : code u ≠ 262144) :
    Symp.mk 0 u ∈ tri37.toStabCode.hat := by
  rw [ColorComplex2D.toStabCode, CSSCode.mem_dual_hat_toStabCode, Symp.z_mk] at hu
  rw [ColorComplex2D.toStabCode, CSSCode.mem_hat_toStabCode, Symp.x_mk, Symp.z_mk]
  refine ⟨Submodule.zero_mem _, ?_⟩
  have hu' : u ∈ tri37.toCSSCode.C_Z.dual := hu.2
  exact mem_of_code_ne u hu' hc

/-! ### The tables of codes -/

/-- The hook patterns of one fault with flags `c` on six gates with three flags. -/
def hookMask1 : ℕ → ℕ
  | 1 => 4611686018427387905
  | 2 => 1
  | 3 => 5764607523034234880
  | 4 => 281479271677953
  | 6 => 1225260573621485568
  | 7 => 1152921504606846976
  | _ => 0

/-- The data-fault patterns of one fault with flags `c` on six gates with three flags. -/
def dataMask1 : ℕ → ℕ
  | 1 => 1
  | 2 => 1
  | 3 => 5
  | 4 => 65537
  | 6 => 273
  | 7 => 1
  | _ => 0

/-- The codes of the parts of the flagged errors of one fault of the circuit of face `f` that
carry its hook, for flags `c`. -/
def hookTab : ℕ → ℕ → List ℕ
  | 0, 1 => [0, 24, 262153, 262225]
  | 1, 1 => [0, 48, 262162, 262306]
  | 2, 1 => [0, 32, 262180, 262404]
  | 3, 1 => [0, 1, 262152, 262216]
  | 4, 1 => [0, 262161]
  | 4, 2 => [0]
  | 4, 3 => [3, 262161]
  | 4, 4 => [0, 192, 262800]
  | 4, 6 => [3, 192, 262226]
  | 4, 7 => [3]
  | 5, 1 => [0, 262178]
  | 5, 2 => [0]
  | 5, 3 => [6, 262178]
  | 5, 4 => [0, 384, 263456]
  | 5, 6 => [6, 384, 262308]
  | 5, 7 => [6]
  | 6, 1 => [0, 262217]
  | 6, 2 => [0]
  | 6, 3 => [24, 262217]
  | 6, 4 => [0, 512, 264768]
  | 6, 6 => [24, 512, 262224]
  | 6, 7 => [24]
  | 7, 1 => [0, 262290]
  | 7, 2 => [0]
  | 7, 3 => [48, 262290]
  | 7, 4 => [0, 1536, 267392]
  | 7, 6 => [48, 1536, 262816]
  | 7, 7 => [48]
  | 8, 1 => [0, 32, 262436, 263424]
  | 9, 1 => [0, 262736]
  | 9, 2 => [0]
  | 9, 3 => [192, 262736]
  | 9, 4 => [0, 6144, 274944]
  | 9, 6 => [192, 6144, 264832]
  | 9, 7 => [192]
  | 10, 1 => [0, 263328]
  | 10, 2 => [0]
  | 10, 3 => [384, 263328]
  | 10, 4 => [0, 4096, 279552]
  | 10, 6 => [384, 4096, 267520]
  | 10, 7 => [384]
  | 11, 1 => [0, 512, 264256, 272384]
  | 12, 1 => [0, 266880]
  | 12, 2 => [0]
  | 12, 3 => [1536, 266880]
  | 12, 4 => [0, 24576, 315392]
  | 12, 6 => [1536, 24576, 275456]
  | 12, 7 => [1536]
  | 13, 1 => [0, 272896]
  | 13, 2 => [0]
  | 13, 3 => [6144, 272896]
  | 13, 4 => [0, 32768, 368640]
  | 13, 6 => [6144, 32768, 274432]
  | 13, 7 => [6144]
  | 14, 1 => [0, 4096, 283648, 311296]
  | 15, 1 => [0, 307200]
  | 15, 2 => [0]
  | 15, 3 => [24576, 307200]
  | 15, 4 => [0, 65536, 425984]
  | 15, 6 => [24576, 65536, 376832]
  | 15, 7 => [24576]
  | 16, 1 => [0, 32768, 335872, 458752]
  | 17, 1 => [0, 65536, 393216, 491520]
  | _, _ => []

/-- The codes of the parts of the flagged errors of one fault of the circuit of face `f` that
carry only data faults, for flags `c`. -/
def dataTab : ℕ → ℕ → List ℕ
  | 0, 1 => [0, 262161, 262217]
  | 1, 1 => [0, 262178, 262290]
  | 2, 1 => [0, 262148, 262436]
  | 3, 1 => [0, 262153, 262217]
  | 4, 1 => [0]
  | 4, 2 => [0]
  | 4, 3 => [0, 262162]
  | 4, 4 => [0, 262736]
  | 4, 6 => [0, 262225, 262290]
  | 4, 7 => [0]
  | 5, 1 => [0]
  | 5, 2 => [0]
  | 5, 3 => [0, 262180]
  | 5, 4 => [0, 263328]
  | 5, 6 => [0, 262306, 262436]
  | 5, 7 => [0]
  | 6, 1 => [0]
  | 6, 2 => [0]
  | 6, 3 => [0, 262225]
  | 6, 4 => [0, 264256]
  | 6, 6 => [0, 262216, 262736]
  | 6, 7 => [0]
  | 7, 1 => [0]
  | 7, 2 => [0]
  | 7, 3 => [0, 262306]
  | 7, 4 => [0, 266880]
  | 7, 6 => [0, 262800, 263328]
  | 7, 7 => [0]
  | 8, 1 => [0, 262404, 263456]
  | 9, 1 => [0]
  | 9, 2 => [0]
  | 9, 3 => [0, 262800]
  | 9, 4 => [0, 272896]
  | 9, 6 => [0, 264768, 266880]
  | 9, 7 => [0]
  | 10, 1 => [0]
  | 10, 2 => [0]
  | 10, 3 => [0, 263456]
  | 10, 4 => [0, 283648]
  | 10, 6 => [0, 263424, 267392]
  | 10, 7 => [0]
  | 11, 1 => [0, 264768, 272896]
  | 12, 1 => [0]
  | 12, 2 => [0]
  | 12, 3 => [0, 267392]
  | 12, 4 => [0, 307200]
  | 12, 6 => [0, 274944, 283648]
  | 12, 7 => [0]
  | 13, 1 => [0]
  | 13, 2 => [0]
  | 13, 3 => [0, 274944]
  | 13, 4 => [0, 335872]
  | 13, 6 => [0, 272384, 307200]
  | 13, 7 => [0]
  | 14, 1 => [0, 279552, 315392]
  | 15, 1 => [0]
  | 15, 2 => [0]
  | 15, 3 => [0, 315392]
  | 15, 4 => [0, 491520]
  | 15, 6 => [0, 311296, 368640]
  | 15, 7 => [0]
  | 16, 1 => [0, 368640, 491520]
  | 17, 1 => [0, 425984, 458752]
  | _, _ => []

/-- The codes of all patterns on one face. -/
def faceCodes : List ℕ :=
  [0, 1, 3, 6, 24, 25, 32, 48, 64, 65, 67, 88, 128, 131, 134, 176, 192,
  195, 256, 262, 288, 384, 390, 416, 512, 513, 514, 536, 537, 562, 577, 578, 641, 642, 705, 706,
  1026, 1028, 1060, 1074, 1154, 1156, 1282, 1284, 1410, 1412, 1536, 1584, 2056, 2057, 2064, 2065,
  2256, 2568, 2569, 2576, 2577, 4096, 4112, 4128, 4304, 4480, 4512, 4626, 4642, 5138, 5154, 5648,
  5664, 6144, 6336, 6656, 8256, 8320, 8768, 9856, 10320, 10384, 12368, 12432, 14400, 14464, 16512,
  16544, 16640, 16672, 18048, 20608, 20640, 20736, 20768, 24576, 26112, 28672, 32768, 33280, 33792,
  37888, 38912, 39424, 41600, 42112, 49792, 50304, 57856, 58368, 65536, 67584, 68096, 69632, 70144,
  90112, 94208, 98304, 100352, 100864, 102400, 102912, 139264, 143360, 147456, 151552, 172032,
  204800, 208896, 212992, 217088, 262148, 262152, 262153, 262161, 262162, 262178, 262180, 262216,
  262217, 262224, 262225, 262226, 262289, 262290, 262306, 262308, 262353, 262354, 262404, 262434,
  262436, 262562, 262564, 262672, 262675, 262728, 262729, 262736, 262737, 262739, 262800, 262803,
  262816, 262864, 262867, 263200, 263206, 263296, 263312, 263328, 263334, 263424, 263456, 263462,
  263584, 263590, 263826, 263842, 264256, 264257, 264280, 264281, 264768, 264769, 264792, 264793,
  264832, 266370, 266418, 266816, 266880, 266928, 267392, 267424, 267440, 267520, 267552, 267906,
  267954, 268880, 268944, 270864, 271056, 272384, 272896, 273088, 274432, 274944, 275136, 275456,
  277008, 277200, 279552, 279584, 279936, 279968, 283136, 283648, 283680, 284032, 284064, 291456,
  291968, 299136, 300672, 303104, 305152, 305664, 307200, 307712, 308736, 311296, 315392, 316928,
  323712, 325248, 335872, 336384, 342016, 342528, 368640, 369152, 372736, 374784, 375296, 376832,
  380928, 393216, 425984, 430080, 450560, 454656, 458752, 491520, 495616, 516096, 520192]

/-- The codes of the sums of the parts of two flagged errors of one fault of the same
event. -/
def oneCodes : List ℕ :=
  [0, 1, 24, 32, 48, 64, 88, 176, 192, 195, 288, 384, 390, 512, 536, 1060,
  1536, 1584, 4096, 4480, 6144, 6336, 8256, 24576, 26112, 32768, 37888, 38912, 65536, 90112, 98304,
  139264, 262148, 262152, 262153, 262161, 262162, 262178, 262180, 262216, 262217, 262225, 262290,
  262306, 262404, 262436, 262736, 262800, 263328, 263424, 263456, 264256, 264768, 266880, 267392,
  272384, 272896, 274944, 279552, 283648, 307200, 311296, 315392, 335872, 368640, 393216, 425984,
  458752, 491520]

/-- The codes of the parts of weight at most one. -/
def yOne : List ℕ :=
  [0, 262148, 262152, 262153, 262161, 262162, 262178, 262180, 262216, 262217,
  262225, 262290, 262306, 262404, 262436, 262736, 262800, 263328, 263424, 263456, 264256, 264768,
  266880, 267392, 272384, 272896, 274944, 279552, 283648, 307200, 311296, 315392, 335872, 368640,
  393216, 425984, 458752, 491520]

/-- Part 0 of the codes of the parts of weight at most two. -/
def yTwo0 : List ℕ :=
  [0, 1, 3, 6, 12, 13, 21, 22, 24, 25, 26, 27, 32, 38, 42, 43, 44, 45, 48, 51,
  53, 54, 64, 65, 67, 76, 77, 85, 88, 89, 90, 91, 106, 107, 108, 109, 115, 117, 128, 131, 134, 150,
  154, 155, 166, 170, 171, 176, 179, 182, 192, 195, 218, 219, 234, 235, 243, 256, 262, 268, 269,
  277, 278, 288, 294, 300, 301, 309, 310, 332, 333, 341, 364, 365, 373, 384, 390, 406, 416, 422,
  438, 512, 513, 514]

/-- Part 1 of the codes of the parts of weight at most two. -/
def yTwo1 : List ℕ :=
  [536, 537, 562, 577, 578, 596, 600, 601, 626, 628, 641, 642, 660, 664, 665,
  690, 692, 705, 706, 728, 729, 754, 852, 884, 916, 948, 1026, 1028, 1060, 1074, 1154, 1156, 1188,
  1192, 1193, 1201, 1202, 1256, 1257, 1265, 1282, 1284, 1288, 1289, 1297, 1298, 1314, 1316, 1320,
  1321, 1329, 1330, 1352, 1353, 1361, 1384, 1385, 1393, 1410, 1412, 1426, 1442, 1444, 1458, 1536,
  1584, 1776, 1872, 1904, 1936, 1968, 2056, 2057, 2064, 2065, 2116, 2120, 2121, 2129, 2130, 2146,
  2148, 2256, 2258]

/-- Part 2 of the codes of the parts of weight at most two. -/
def yTwo2 : List ℕ :=
  [2274, 2372, 2404, 2568, 2569, 2576, 2577, 2628, 2632, 2633, 2641, 2642,
  2658, 2660, 2768, 2770, 2786, 2884, 2916, 3296, 3392, 3424, 3808, 3904, 3936, 4096, 4112, 4128,
  4304, 4480, 4512, 4626, 4642, 4740, 4744, 4745, 4753, 4754, 4770, 4772, 4808, 4809, 4817, 4996,
  5028, 5138, 5154, 5252, 5256, 5257, 5265, 5266, 5282, 5284, 5320, 5321, 5329, 5508, 5540, 5648,
  5664, 5840, 6016, 6048, 6144, 6336, 6656, 6848, 7360, 7872, 8256, 8320, 8768, 9856, 10244, 10248,
  10249, 10257, 10258, 10274, 10276, 10312, 10313, 10320]

/-- Part 3 of the codes of the parts of weight at most two. -/
def yTwo3 : List ℕ :=
  [10321, 10384, 10386, 10402, 10500, 10532, 10756, 10760, 10761, 10769,
  10770, 10786, 10788, 10824, 10825, 10832, 10833, 10896, 10898, 10914, 11012, 11044, 11424, 11520,
  11552, 11936, 12032, 12064, 12368, 12432, 12804, 12808, 12809, 12817, 12818, 12834, 12836, 12872,
  12873, 12881, 12946, 12962, 13060, 13092, 13984, 14080, 14112, 14400, 14464, 14912, 14976, 15488,
  16000, 16512, 16544, 16640, 16672, 17412, 17416, 17417, 17425, 17426, 17442, 17444, 17480, 17481,
  17489, 17554, 17570, 17668, 17700, 18000, 18048, 18064, 19520, 20032, 20608, 20640, 20736, 20768,
  21508, 21512, 21513, 21521]

/-- Part 4 of the codes of the parts of weight at most two. -/
def yTwo4 : List ℕ :=
  [21522, 21538, 21540, 21576, 21577, 21585, 21650, 21666, 21764, 21796,
  22096, 22144, 22160, 23616, 24128, 24576, 26112, 27648, 28160, 28672, 30208, 31744, 32256, 32768,
  33280, 33792, 37888, 38912, 39424, 41600, 42112, 45060, 45064, 45065, 45073, 45074, 45090, 45092,
  45128, 45129, 45137, 45202, 45218, 45316, 45348, 45648, 45712, 46240, 46336, 46368, 47168, 47680,
  49156, 49160, 49161, 49169, 49170, 49186, 49188, 49224, 49225, 49233, 49298, 49314, 49412, 49444,
  49744, 49792, 49808, 50304, 50336, 50432, 50464, 51264, 51776, 53252, 53256, 53257, 53265, 53266,
  53282, 53284, 53320, 53321]

/-- Part 5 of the codes of the parts of weight at most two. -/
def yTwo5 : List ℕ :=
  [53329, 53394, 53410, 53508, 53540, 53840, 53888, 53904, 54400, 54432,
  54528, 54560, 55360, 55872, 57856, 58368, 59392, 59904, 61952, 62464, 63488, 64000, 65536, 67584,
  68096, 69632, 70144, 73732, 73736, 73737, 73745, 73746, 73762, 73764, 73800, 73801, 73809, 73874,
  73890, 73988, 74020, 74320, 74384, 74912, 75008, 75040, 75840, 76352, 78464, 78976, 90112, 91136,
  94208, 95232, 98304, 100352, 100864, 102400, 102912, 106500, 106504, 106505, 106513, 106514,
  106530, 106532, 106568, 106569, 106577, 106642, 106658, 106756, 106788, 107088, 107152, 107680,
  107776, 107808, 108608, 109120, 111232, 111744, 122880, 123904]

/-- Part 6 of the codes of the parts of weight at most two. -/
def yTwo6 : List ℕ :=
  [126976, 128000, 131076, 131080, 131081, 131089, 131090, 131106, 131108,
  131144, 131145, 131153, 131218, 131234, 131332, 131364, 131664, 131728, 132256, 132352, 132384,
  133184, 133696, 135808, 136320, 139264, 141312, 141824, 143360, 143872, 147456, 148480, 151552,
  152576, 163844, 163848, 163849, 163857, 163858, 163874, 163876, 163912, 163913, 163921, 163986,
  164002, 164100, 164132, 164432, 164496, 165024, 165120, 165152, 165952, 166464, 168576, 169088,
  172032, 174080, 174592, 176128, 176640, 180224, 181248, 184320, 185344, 196612, 196616, 196617,
  196625, 196626, 196642, 196644, 196680, 196681, 196689, 196754, 196770, 196868, 196900, 197200,
  197264, 197792, 197888]

/-- Part 7 of the codes of the parts of weight at most two. -/
def yTwo7 : List ℕ :=
  [197920, 198720, 199232, 201344, 201856, 204800, 206848, 207360, 208896,
  209408, 212992, 214016, 217088, 218112, 229380, 229384, 229385, 229393, 229394, 229410, 229412,
  229448, 229449, 229457, 229522, 229538, 229636, 229668, 229968, 230032, 230560, 230656, 230688,
  231488, 232000, 234112, 234624, 237568, 239616, 240128, 241664, 242176, 245760, 246784, 249856,
  250880, 262148, 262152, 262153, 262161, 262162, 262178, 262180, 262216, 262217, 262225, 262290,
  262306, 262404, 262436, 262736, 262800, 263328, 263424, 263456, 264256, 264768, 266880, 267392,
  272384, 272896, 274944, 279552, 283648, 307200, 311296, 315392, 335872, 368640, 393216, 425984,
  458752, 491520]

/-- The codes of the parts of weight at most two. -/
def yTwo : List ℕ :=
  yTwo0 ++ yTwo1 ++ yTwo2 ++ yTwo3 ++ yTwo4 ++ yTwo5 ++ yTwo6 ++ yTwo7

/-- The codes `oneCodes`, as a search tree. -/
def oneTree : NatTree :=
  (.node (.node (.node (.node (.node (.node (.node .leaf 0 .leaf) 1 .leaf)
    24 (.node .leaf 32 .leaf)) 48 (.node (.node .leaf 64 .leaf) 88 (.node .leaf 176 .leaf))) 192
    (.node (.node (.node (.node .leaf 195 .leaf) 288 .leaf) 384 (.node .leaf 390 .leaf)) 512 (.node
    (.node .leaf 536 .leaf) 1060 (.node .leaf 1536 .leaf)))) 1584 (.node (.node (.node (.node (.node
    .leaf 4096 .leaf) 4480 .leaf) 6144 (.node .leaf 6336 .leaf)) 8256 (.node (.node .leaf 24576
    .leaf) 26112 (.node .leaf 32768 .leaf))) 37888 (.node (.node (.node .leaf 38912 .leaf) 65536
    (.node .leaf 90112 .leaf)) 98304 (.node (.node .leaf 139264 .leaf) 262148 (.node .leaf 262152
    .leaf))))) 262153 (.node (.node (.node (.node (.node (.node .leaf 262161 .leaf) 262162 .leaf)
    262178 (.node .leaf 262180 .leaf)) 262216 (.node (.node .leaf 262217 .leaf) 262225 (.node .leaf
    262290 .leaf))) 262306 (.node (.node (.node (.node .leaf 262404 .leaf) 262436 .leaf) 262736
    (.node .leaf 262800 .leaf)) 263328 (.node (.node .leaf 263424 .leaf) 263456 (.node .leaf 264256
    .leaf)))) 264768 (.node (.node (.node (.node (.node .leaf 266880 .leaf) 267392 .leaf) 272384
    (.node .leaf 272896 .leaf)) 274944 (.node (.node .leaf 279552 .leaf) 283648 (.node .leaf 307200
    .leaf))) 311296 (.node (.node (.node .leaf 315392 .leaf) 335872 (.node .leaf 368640 .leaf))
    393216 (.node (.node .leaf 425984 .leaf) 458752 (.node .leaf 491520 .leaf))))))

/-- The codes of the single qubits. -/
def colCode : Fin 37 → ℕ := ![262152, 262153, 262161, 262162, 262178, 262180, 262148, 262217,
  262225, 262290, 262306, 262436, 262404, 262216, 262736, 262800, 263328, 263456, 264256, 264768,
  266880, 267392, 263424, 272896, 274944, 283648, 279552, 272384, 307200, 315392, 335872, 368640,
  311296, 491520, 425984, 458752, 393216]

/-- The codes of the parts of weight at most two, as a search tree. -/
def yTwoTree : NatTree :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node
    .leaf 0 .leaf) 1 .leaf) 3 (.node (.node .leaf 6 .leaf) 12 .leaf)) 13 (.node (.node (.node .leaf
    21 .leaf) 22 .leaf) 24 (.node .leaf 25 .leaf))) 26 (.node (.node (.node (.node .leaf 27 .leaf)
    32 .leaf) 38 (.node .leaf 42 .leaf)) 43 (.node (.node (.node .leaf 44 .leaf) 45 .leaf) 48 (.node
    .leaf 51 .leaf)))) 53 (.node (.node (.node (.node (.node .leaf 54 .leaf) 64 .leaf) 65 (.node
    (.node .leaf 67 .leaf) 76 .leaf)) 77 (.node (.node (.node .leaf 85 .leaf) 88 .leaf) 89 (.node
    .leaf 90 .leaf))) 91 (.node (.node (.node (.node .leaf 106 .leaf) 107 .leaf) 108 (.node .leaf
    109 .leaf)) 115 (.node (.node (.node .leaf 117 .leaf) 128 .leaf) 131 (.node .leaf 134 .leaf)))))
    150 (.node (.node (.node (.node (.node (.node .leaf 154 .leaf) 155 .leaf) 166 (.node (.node
    .leaf 170 .leaf) 171 .leaf)) 176 (.node (.node (.node .leaf 179 .leaf) 182 .leaf) 192 (.node
    .leaf 195 .leaf))) 218 (.node (.node (.node (.node .leaf 219 .leaf) 234 .leaf) 235 (.node .leaf
    243 .leaf)) 256 (.node (.node (.node .leaf 262 .leaf) 268 .leaf) 269 (.node .leaf 277 .leaf))))
    278 (.node (.node (.node (.node (.node .leaf 288 .leaf) 294 .leaf) 300 (.node (.node .leaf 301
    .leaf) 309 .leaf)) 310 (.node (.node (.node .leaf 332 .leaf) 333 .leaf) 341 (.node .leaf 364
    .leaf))) 365 (.node (.node (.node (.node .leaf 373 .leaf) 384 .leaf) 390 (.node .leaf 406
    .leaf)) 416 (.node (.node (.node .leaf 422 .leaf) 438 .leaf) 512 (.node .leaf 513 .leaf))))))
    514 (.node (.node (.node (.node (.node (.node (.node .leaf 536 .leaf) 537 .leaf) 562 (.node
    (.node .leaf 577 .leaf) 578 .leaf)) 596 (.node (.node (.node .leaf 600 .leaf) 601 .leaf) 626
    (.node .leaf 628 .leaf))) 641 (.node (.node (.node (.node .leaf 642 .leaf) 660 .leaf) 664 (.node
    .leaf 665 .leaf)) 690 (.node (.node (.node .leaf 692 .leaf) 705 .leaf) 706 (.node .leaf 728
    .leaf)))) 729 (.node (.node (.node (.node (.node .leaf 754 .leaf) 852 .leaf) 884 (.node (.node
    .leaf 916 .leaf) 948 .leaf)) 1026 (.node (.node (.node .leaf 1028 .leaf) 1060 .leaf) 1074 (.node
    .leaf 1154 .leaf))) 1156 (.node (.node (.node (.node .leaf 1188 .leaf) 1192 .leaf) 1193 (.node
    .leaf 1201 .leaf)) 1202 (.node (.node (.node .leaf 1256 .leaf) 1257 .leaf) 1265 (.node .leaf
    1282 .leaf))))) 1284 (.node (.node (.node (.node (.node (.node .leaf 1288 .leaf) 1289 .leaf)
    1297 (.node (.node .leaf 1298 .leaf) 1314 .leaf)) 1316 (.node (.node (.node .leaf 1320 .leaf)
    1321 .leaf) 1329 (.node .leaf 1330 .leaf))) 1352 (.node (.node (.node (.node .leaf 1353 .leaf)
    1361 .leaf) 1384 (.node .leaf 1385 .leaf)) 1393 (.node (.node (.node .leaf 1410 .leaf) 1412
    .leaf) 1426 (.node .leaf 1442 .leaf)))) 1444 (.node (.node (.node (.node (.node .leaf 1458
    .leaf) 1536 .leaf) 1584 (.node (.node .leaf 1776 .leaf) 1872 .leaf)) 1904 (.node (.node (.node
    .leaf 1936 .leaf) 1968 .leaf) 2056 (.node .leaf 2057 .leaf))) 2064 (.node (.node (.node (.node
    .leaf 2065 .leaf) 2116 .leaf) 2120 (.node .leaf 2121 .leaf)) 2129 (.node (.node (.node .leaf
    2130 .leaf) 2146 .leaf) 2148 (.node .leaf 2256 .leaf))))))) 2258 (.node (.node (.node (.node
    (.node (.node (.node (.node .leaf 2274 .leaf) 2372 .leaf) 2404 (.node (.node .leaf 2568 .leaf)
    2569 .leaf)) 2576 (.node (.node (.node .leaf 2577 .leaf) 2628 .leaf) 2632 (.node .leaf 2633
    .leaf))) 2641 (.node (.node (.node (.node .leaf 2642 .leaf) 2658 .leaf) 2660 (.node .leaf 2768
    .leaf)) 2770 (.node (.node (.node .leaf 2786 .leaf) 2884 .leaf) 2916 (.node .leaf 3296 .leaf))))
    3392 (.node (.node (.node (.node (.node .leaf 3424 .leaf) 3808 .leaf) 3904 (.node (.node .leaf
    3936 .leaf) 4096 .leaf)) 4112 (.node (.node (.node .leaf 4128 .leaf) 4304 .leaf) 4480 (.node
    .leaf 4512 .leaf))) 4626 (.node (.node (.node (.node .leaf 4642 .leaf) 4740 .leaf) 4744 (.node
    .leaf 4745 .leaf)) 4753 (.node (.node (.node .leaf 4754 .leaf) 4770 .leaf) 4772 (.node .leaf
    4808 .leaf))))) 4809 (.node (.node (.node (.node (.node (.node .leaf 4817 .leaf) 4996 .leaf)
    5028 (.node (.node .leaf 5138 .leaf) 5154 .leaf)) 5252 (.node (.node (.node .leaf 5256 .leaf)
    5257 .leaf) 5265 (.node .leaf 5266 .leaf))) 5282 (.node (.node (.node (.node .leaf 5284 .leaf)
    5320 .leaf) 5321 (.node .leaf 5329 .leaf)) 5508 (.node (.node (.node .leaf 5540 .leaf) 5648
    .leaf) 5664 (.node .leaf 5840 .leaf)))) 6016 (.node (.node (.node (.node (.node .leaf 6048
    .leaf) 6144 .leaf) 6336 (.node (.node .leaf 6656 .leaf) 6848 .leaf)) 7360 (.node (.node (.node
    .leaf 7872 .leaf) 8256 .leaf) 8320 (.node .leaf 8768 .leaf))) 9856 (.node (.node (.node (.node
    .leaf 10244 .leaf) 10248 .leaf) 10249 (.node .leaf 10257 .leaf)) 10258 (.node (.node (.node
    .leaf 10274 .leaf) 10276 .leaf) 10312 (.node .leaf 10313 .leaf)))))) 10320 (.node (.node (.node
    (.node (.node (.node (.node .leaf 10321 .leaf) 10384 .leaf) 10386 (.node (.node .leaf 10402
    .leaf) 10500 .leaf)) 10532 (.node (.node (.node .leaf 10756 .leaf) 10760 .leaf) 10761 (.node
    .leaf 10769 .leaf))) 10770 (.node (.node (.node (.node .leaf 10786 .leaf) 10788 .leaf) 10824
    (.node .leaf 10825 .leaf)) 10832 (.node (.node (.node .leaf 10833 .leaf) 10896 .leaf) 10898
    (.node .leaf 10914 .leaf)))) 11012 (.node (.node (.node (.node (.node .leaf 11044 .leaf) 11424
    .leaf) 11520 (.node (.node .leaf 11552 .leaf) 11936 .leaf)) 12032 (.node (.node (.node .leaf
    12064 .leaf) 12368 .leaf) 12432 (.node .leaf 12804 .leaf))) 12808 (.node (.node (.node (.node
    .leaf 12809 .leaf) 12817 .leaf) 12818 (.node .leaf 12834 .leaf)) 12836 (.node (.node (.node
    .leaf 12872 .leaf) 12873 .leaf) 12881 (.node .leaf 12946 .leaf))))) 12962 (.node (.node (.node
    (.node (.node (.node .leaf 13060 .leaf) 13092 .leaf) 13984 (.node (.node .leaf 14080 .leaf)
    14112 .leaf)) 14400 (.node (.node (.node .leaf 14464 .leaf) 14912 .leaf) 14976 (.node .leaf
    15488 .leaf))) 16000 (.node (.node (.node (.node .leaf 16512 .leaf) 16544 .leaf) 16640 (.node
    .leaf 16672 .leaf)) 17412 (.node (.node (.node .leaf 17416 .leaf) 17417 .leaf) 17425 (.node
    .leaf 17426 .leaf)))) 17442 (.node (.node (.node (.node (.node .leaf 17444 .leaf) 17480 .leaf)
    17481 (.node (.node .leaf 17489 .leaf) 17554 .leaf)) 17570 (.node (.node (.node .leaf 17668
    .leaf) 17700 .leaf) 18000 (.node .leaf 18048 .leaf))) 18064 (.node (.node (.node (.node .leaf
    19520 .leaf) 20032 .leaf) 20608 (.node .leaf 20640 .leaf)) 20736 (.node (.node (.node .leaf
    20768 .leaf) 21508 .leaf) 21512 (.node .leaf 21513 .leaf)))))))) 21521 (.node (.node (.node
    (.node (.node (.node (.node (.node (.node .leaf 21522 .leaf) 21538 .leaf) 21540 (.node (.node
    .leaf 21576 .leaf) 21577 .leaf)) 21585 (.node (.node (.node .leaf 21650 .leaf) 21666 .leaf)
    21764 (.node .leaf 21796 .leaf))) 22096 (.node (.node (.node (.node .leaf 22144 .leaf) 22160
    .leaf) 23616 (.node .leaf 24128 .leaf)) 24576 (.node (.node (.node .leaf 26112 .leaf) 27648
    .leaf) 28160 (.node .leaf 28672 .leaf)))) 30208 (.node (.node (.node (.node (.node .leaf 31744
    .leaf) 32256 .leaf) 32768 (.node (.node .leaf 33280 .leaf) 33792 .leaf)) 37888 (.node (.node
    (.node .leaf 38912 .leaf) 39424 .leaf) 41600 (.node .leaf 42112 .leaf))) 45060 (.node (.node
    (.node (.node .leaf 45064 .leaf) 45065 .leaf) 45073 (.node .leaf 45074 .leaf)) 45090 (.node
    (.node (.node .leaf 45092 .leaf) 45128 .leaf) 45129 (.node .leaf 45137 .leaf))))) 45202 (.node
    (.node (.node (.node (.node (.node .leaf 45218 .leaf) 45316 .leaf) 45348 (.node (.node .leaf
    45648 .leaf) 45712 .leaf)) 46240 (.node (.node (.node .leaf 46336 .leaf) 46368 .leaf) 47168
    (.node .leaf 47680 .leaf))) 49156 (.node (.node (.node (.node .leaf 49160 .leaf) 49161 .leaf)
    49169 (.node .leaf 49170 .leaf)) 49186 (.node (.node (.node .leaf 49188 .leaf) 49224 .leaf)
    49225 (.node .leaf 49233 .leaf)))) 49298 (.node (.node (.node (.node (.node .leaf 49314 .leaf)
    49412 .leaf) 49444 (.node (.node .leaf 49744 .leaf) 49792 .leaf)) 49808 (.node (.node (.node
    .leaf 50304 .leaf) 50336 .leaf) 50432 (.node .leaf 50464 .leaf))) 51264 (.node (.node (.node
    (.node .leaf 51776 .leaf) 53252 .leaf) 53256 (.node .leaf 53257 .leaf)) 53265 (.node (.node
    (.node .leaf 53266 .leaf) 53282 .leaf) 53284 (.node .leaf 53320 .leaf)))))) 53321 (.node (.node
    (.node (.node (.node (.node (.node .leaf 53329 .leaf) 53394 .leaf) 53410 (.node (.node .leaf
    53508 .leaf) 53540 .leaf)) 53840 (.node (.node (.node .leaf 53888 .leaf) 53904 .leaf) 54400
    (.node .leaf 54432 .leaf))) 54528 (.node (.node (.node (.node .leaf 54560 .leaf) 55360 .leaf)
    55872 (.node .leaf 57856 .leaf)) 58368 (.node (.node (.node .leaf 59392 .leaf) 59904 .leaf)
    61952 (.node .leaf 62464 .leaf)))) 63488 (.node (.node (.node (.node (.node .leaf 64000 .leaf)
    65536 .leaf) 67584 (.node (.node .leaf 68096 .leaf) 69632 .leaf)) 70144 (.node (.node (.node
    .leaf 73732 .leaf) 73736 .leaf) 73737 (.node .leaf 73745 .leaf))) 73746 (.node (.node (.node
    (.node .leaf 73762 .leaf) 73764 .leaf) 73800 (.node .leaf 73801 .leaf)) 73809 (.node (.node
    (.node .leaf 73874 .leaf) 73890 .leaf) 73988 (.node .leaf 74020 .leaf))))) 74320 (.node (.node
    (.node (.node (.node (.node .leaf 74384 .leaf) 74912 .leaf) 75008 (.node (.node .leaf 75040
    .leaf) 75840 .leaf)) 76352 (.node (.node (.node .leaf 78464 .leaf) 78976 .leaf) 90112 (.node
    .leaf 91136 .leaf))) 94208 (.node (.node (.node (.node .leaf 95232 .leaf) 98304 .leaf) 100352
    (.node .leaf 100864 .leaf)) 102400 (.node (.node (.node .leaf 102912 .leaf) 106500 .leaf) 106504
    (.node .leaf 106505 .leaf)))) 106513 (.node (.node (.node (.node (.node .leaf 106514 .leaf)
    106530 .leaf) 106532 (.node (.node .leaf 106568 .leaf) 106569 .leaf)) 106577 (.node (.node
    (.node .leaf 106642 .leaf) 106658 .leaf) 106756 (.node .leaf 106788 .leaf))) 107088 (.node
    (.node (.node (.node .leaf 107152 .leaf) 107680 .leaf) 107776 (.node .leaf 107808 .leaf)) 108608
    (.node (.node (.node .leaf 109120 .leaf) 111232 .leaf) 111744 (.node .leaf 122880 .leaf)))))))
    123904 (.node (.node (.node (.node (.node (.node (.node (.node .leaf 126976 .leaf) 128000 .leaf)
    131076 (.node (.node .leaf 131080 .leaf) 131081 .leaf)) 131089 (.node (.node (.node .leaf 131090
    .leaf) 131106 .leaf) 131108 (.node .leaf 131144 .leaf))) 131145 (.node (.node (.node (.node
    .leaf 131153 .leaf) 131218 .leaf) 131234 (.node .leaf 131332 .leaf)) 131364 (.node (.node (.node
    .leaf 131664 .leaf) 131728 .leaf) 132256 (.node .leaf 132352 .leaf)))) 132384 (.node (.node
    (.node (.node (.node .leaf 133184 .leaf) 133696 .leaf) 135808 (.node (.node .leaf 136320 .leaf)
    139264 .leaf)) 141312 (.node (.node (.node .leaf 141824 .leaf) 143360 .leaf) 143872 (.node .leaf
    147456 .leaf))) 148480 (.node (.node (.node (.node .leaf 151552 .leaf) 152576 .leaf) 163844
    (.node .leaf 163848 .leaf)) 163849 (.node (.node (.node .leaf 163857 .leaf) 163858 .leaf) 163874
    (.node .leaf 163876 .leaf))))) 163912 (.node (.node (.node (.node (.node (.node .leaf 163913
    .leaf) 163921 .leaf) 163986 (.node (.node .leaf 164002 .leaf) 164100 .leaf)) 164132 (.node
    (.node (.node .leaf 164432 .leaf) 164496 .leaf) 165024 (.node .leaf 165120 .leaf))) 165152
    (.node (.node (.node (.node .leaf 165952 .leaf) 166464 .leaf) 168576 (.node .leaf 169088 .leaf))
    172032 (.node (.node (.node .leaf 174080 .leaf) 174592 .leaf) 176128 (.node .leaf 176640
    .leaf)))) 180224 (.node (.node (.node (.node (.node .leaf 181248 .leaf) 184320 .leaf) 185344
    (.node (.node .leaf 196612 .leaf) 196616 .leaf)) 196617 (.node (.node (.node .leaf 196625 .leaf)
    196626 .leaf) 196642 (.node .leaf 196644 .leaf))) 196680 (.node (.node (.node (.node .leaf
    196681 .leaf) 196689 .leaf) 196754 (.node .leaf 196770 .leaf)) 196868 (.node (.node (.node .leaf
    196900 .leaf) 197200 .leaf) 197264 (.node .leaf 197792 .leaf)))))) 197888 (.node (.node (.node
    (.node (.node (.node (.node .leaf 197920 .leaf) 198720 .leaf) 199232 (.node (.node .leaf 201344
    .leaf) 201856 .leaf)) 204800 (.node (.node (.node .leaf 206848 .leaf) 207360 .leaf) 208896
    (.node .leaf 209408 .leaf))) 212992 (.node (.node (.node (.node .leaf 214016 .leaf) 217088
    .leaf) 218112 (.node .leaf 229380 .leaf)) 229384 (.node (.node (.node .leaf 229385 .leaf) 229393
    .leaf) 229394 (.node .leaf 229410 .leaf)))) 229412 (.node (.node (.node (.node (.node .leaf
    229448 .leaf) 229449 .leaf) 229457 (.node (.node .leaf 229522 .leaf) 229538 .leaf)) 229636
    (.node (.node (.node .leaf 229668 .leaf) 229968 .leaf) 230032 (.node .leaf 230560 .leaf)))
    230656 (.node (.node (.node (.node .leaf 230688 .leaf) 231488 .leaf) 232000 (.node .leaf 234112
    .leaf)) 234624 (.node (.node (.node .leaf 237568 .leaf) 239616 .leaf) 240128 (.node .leaf 241664
    .leaf))))) 242176 (.node (.node (.node (.node (.node (.node .leaf 245760 .leaf) 246784 .leaf)
    249856 (.node (.node .leaf 250880 .leaf) 262148 .leaf)) 262152 (.node (.node (.node .leaf 262153
    .leaf) 262161 .leaf) 262162 (.node .leaf 262178 .leaf))) 262180 (.node (.node (.node (.node
    .leaf 262216 .leaf) 262217 .leaf) 262225 (.node .leaf 262290 .leaf)) 262306 (.node (.node (.node
    .leaf 262404 .leaf) 262436 .leaf) 262736 (.node .leaf 262800 .leaf)))) 263328 (.node (.node
    (.node (.node (.node .leaf 263424 .leaf) 263456 .leaf) 264256 (.node (.node .leaf 264768 .leaf)
    266880 .leaf)) 267392 (.node (.node (.node .leaf 272384 .leaf) 272896 .leaf) 274944 (.node .leaf
    279552 .leaf))) 283648 (.node (.node (.node (.node .leaf 307200 .leaf) 311296 .leaf) 315392
    (.node .leaf 335872 .leaf)) 368640 (.node (.node (.node .leaf 393216 .leaf) 425984 .leaf) 458752
    (.node .leaf 491520 .leaf)))))))))

/-! ### Membership tests on bits -/

/-- A list of numbers as the set bits of one number, for fast membership tests. -/
private def bitsOf (l : List ℕ) : ℕ := List.rec 0 (fun a _ r => Nat.lor (Nat.pow 2 a) r) l

private theorem testBit_bitsOf (l : List ℕ) (x : ℕ) : (bitsOf l).testBit x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [bitsOf]
  | cons a l ih =>
    change (2 ^ a ||| bitsOf l).testBit x = true ↔ _
    rw [Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true, ih, List.mem_cons,
      decide_eq_true_iff, eq_comm]

/-- The bit `x` of `C` is not set, written with operations the kernel evaluates directly. -/
private def bitOff (C x : ℕ) : Bool := Nat.beq (Nat.land 1 (Nat.shiftRight C x)) 0

private theorem bitOff_eq (C x : ℕ) : bitOff C x = !C.testBit x := by
  change Nat.beq (Nat.land 1 (Nat.shiftRight C x)) 0 = !(Nat.land 1 (Nat.shiftRight C x) != 0)
  cases Nat.land 1 (Nat.shiftRight C x) <;> rfl

/-- No code `a ^^^ b ^^^ T`, for `a ∈ A` and `b ∈ B`, is a set bit of `C`. -/
private def bitCheck (T : ℕ) (A B : List ℕ) (C : ℕ) : Bool :=
  allR A fun a => allR B fun b => bitOff C (Nat.xor (Nat.xor a b) T)

private theorem notMem_of_bitCheck {T : ℕ} {A B C : List ℕ}
    (h : bitCheck T A B (bitsOf C) = true) : ∀ a ∈ A, ∀ b ∈ B, a ^^^ b ^^^ T ∉ C := by
  intro a ha b hb hc
  have := of_allR (of_allR h a ha) b hb
  change bitOff _ (a ^^^ b ^^^ T) = true at this
  rw [bitOff_eq, (testBit_bitsOf C _).2 hc] at this
  exact absurd this (by decide)

private theorem ne_of_bitCheck {T : ℕ} {A B : List ℕ} (h : bitCheck T A [0] (bitsOf B) = true) :
    ∀ a ∈ A, ∀ b ∈ B, a ^^^ b ≠ T := by
  intro a ha b hb hab
  refine notMem_of_bitCheck h a ha 0 (List.mem_singleton_self 0) ?_
  rw [Nat.xor_zero, ← hab, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  exact hb

private theorem mem_false_of_notMem {t : NatTree} {L : List ℕ} (hL : t.toList = L) {x : ℕ}
    (h : x ∉ L) : t.mem x = false := by
  cases hx : t.mem x
  · rfl
  · exact absurd (NatTree.mem_of_toList_eq hL hx) h

private theorem mem_false_of_bitCheck {t : NatTree} {T : ℕ} {A B L : List ℕ}
    (hL : t.toList = L) (h : bitCheck T A B (bitsOf L) = true) :
    ∀ a ∈ A, ∀ b ∈ B, t.mem (a ^^^ b ^^^ T) = false :=
  fun a ha b hb => mem_false_of_notMem hL (notMem_of_bitCheck h a ha b hb)

/-! ### Translation of a set of numbers by an exclusive or -/

private theorem two_pow_mul_add_xor {j q r : ℕ} (hr : r < 2 ^ j) :
    (2 ^ j * q + r) ^^^ 2 ^ j = 2 ^ j * (q ^^^ 1) + r := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hr, Nat.testBit_two_pow_mul_add _ hr,
    Nat.testBit_two_pow]
  split_ifs with h
  · rw [show decide (j = i) = false by simp; omega, Bool.xor_false]
  · rw [Nat.testBit_xor, show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
    congr 1
    simp only [decide_eq_decide]
    omega

private theorem xor_one_eq (q : ℕ) : q ^^^ 1 = if q % 2 = 0 then q + 1 else q - 1 := by
  have h : q ^^^ 1 = 2 * (q / 2) + (q % 2 ^^^ 1) := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    have h1 : q % 2 < 2 ^ 1 := Nat.mod_lt _ (by norm_num)
    have h2 : q % 2 ^^^ 1 < 2 ^ 1 := Nat.xor_lt_two_pow h1 (by norm_num)
    conv_lhs => rw [← Nat.div_add_mod q 2]
    rw [Nat.testBit_xor, show 2 * (q / 2) = 2 ^ 1 * (q / 2) by norm_num,
      Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2, Nat.testBit_xor,
      show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
    split_ifs with hi
    · rfl
    · rw [show decide (0 = i) = false by simp; omega, Bool.xor_false]
  rcases Nat.mod_two_eq_zero_or_one q with h0 | h0 <;> rw [h, h0] <;> simp <;> omega

/-- Flipping bit `j` adds `2 ^ j` when the bit is clear and subtracts it when it is set. -/
private theorem xor_two_pow_eq (y j : ℕ) :
    y ^^^ 2 ^ j = if y.testBit j then y - 2 ^ j else y + 2 ^ j := by
  have hy := Nat.div_add_mod y (2 ^ j)
  have hr := Nat.mod_lt y (Nat.two_pow_pos j)
  conv_lhs => rw [← hy]
  rw [two_pow_mul_add_xor hr, xor_one_eq, Nat.testBit_eq_decide_div_mod_eq]
  obtain ⟨q, hq⟩ : ∃ q, y / 2 ^ j = q := ⟨_, rfl⟩
  rw [hq] at hy ⊢
  rcases Nat.mod_two_eq_zero_or_one q with h0 | h0
  · simp only [h0, ↓reduceIte, Nat.zero_ne_one, decide_false, Bool.false_eq_true]
    rw [mul_add, mul_one]
    omega
  · simp only [h0, one_ne_zero, ↓reduceIte, decide_true]
    obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    rw [mul_add, mul_one] at hy
    omega

/-- The positions below `2 ^ (j + 1 + d)` whose bit `j` is clear, as a mask. -/
private def lowMask (j d : ℕ) : ℕ :=
  Nat.rec (2 ^ 2 ^ j - 1) (fun e r => r ||| r <<< 2 ^ (j + 1 + e)) d

private theorem testBit_lowMask (j d q : ℕ) :
    (lowMask j d).testBit q = (decide (q < 2 ^ (j + 1 + d)) && !q.testBit j) := by
  induction d generalizing q with
  | zero =>
    change (2 ^ 2 ^ j - 1).testBit q = _
    rw [Nat.testBit_two_pow_sub_one]
    have h2 : 2 ^ (j + 1 + 0) = 2 * 2 ^ j := by rw [add_zero, pow_succ, mul_comm]
    rw [h2]
    by_cases h1 : q < 2 ^ j
    · rw [Nat.testBit_lt_two_pow h1, decide_eq_true h1, decide_eq_true (by omega)]
      rfl
    · by_cases h3 : q < 2 * 2 ^ j
      · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega)
          (by rw [pow_succ, mul_comm]; exact h3)]
        simp [h1]
      · simp [h1, h3]
  | succ d ih =>
    change (lowMask j d ||| lowMask j d <<< 2 ^ (j + 1 + d)).testBit q = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih]
    have h2 : 2 ^ (j + 1 + (d + 1)) = 2 * 2 ^ (j + 1 + d) := by
      rw [← add_assoc, pow_succ, mul_comm]
    rw [h2]
    set s := 2 ^ (j + 1 + d)
    by_cases hq : q < s
    · rw [decide_eq_true hq, decide_eq_false (show ¬ q ≥ s by omega),
        decide_eq_true (show q < 2 * s by omega)]
      simp
    · have hb : (q - s).testBit j = q.testBit j := by
        have := Nat.testBit_two_pow_add_gt (show j < j + 1 + d by omega) (q - s)
        rwa [Nat.add_sub_cancel' (by omega), eq_comm] at this
      rw [decide_eq_false hq, decide_eq_true (show q ≥ s by omega), hb]
      by_cases h3 : q < 2 * s
      · rw [decide_eq_true (show q - s < s by omega), decide_eq_true h3]
        simp
      · rw [decide_eq_false (show ¬ q - s < s by omega), decide_eq_false h3]
        simp

/-- Exchange of the blocks of size `2 ^ j`: the bit at `y` moves to `y ^^^ 2 ^ j`. -/
private def swapBit (j d X : ℕ) : ℕ :=
  ((X &&& lowMask j d) <<< 2 ^ j) ||| ((X >>> 2 ^ j) &&& lowMask j d)

private theorem testBit_swapBit {j d X y : ℕ} (hy : y < 2 ^ (j + 1 + d))
    (h : X.testBit y = true) : (swapBit j d X).testBit (y ^^^ 2 ^ j) = true := by
  simp only [swapBit, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, testBit_lowMask]
  rw [xor_two_pow_eq]
  cases hj : y.testBit j
  · rw [ite_eq_right (by simp), Nat.add_sub_cancel, decide_eq_true (Nat.le_add_left _ _), h,
      decide_eq_true hy, hj]
    rfl
  · have hle : 2 ^ j ≤ y := Nat.ge_two_pow_of_testBit hj
    have hb : (y - 2 ^ j).testBit j = false := by
      have := congrArg (Nat.testBit · j) (xor_two_pow_eq y j)
      simp only [hj, ↓reduceIte, Nat.testBit_xor, Nat.testBit_two_pow_self, Bool.xor_true,
        Bool.not_true] at this
      exact this.symm
    rw [ite_eq_left rfl, Nat.add_sub_cancel' hle, h, hb,
      decide_eq_true (lt_of_le_of_lt (Nat.sub_le y _) hy)]
    simp

private theorem mod_two_pow_succ_eq (c k : ℕ) :
    c % 2 ^ (k + 1) = if c.testBit k then c % 2 ^ k ^^^ 2 ^ k else c % 2 ^ k := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_mod_two_pow]
  split_ifs with hk
  · rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    rcases lt_trichotomy i k with h | rfl | h
    · simp [h, show i < k + 1 by omega, show k ≠ i by omega]
    · simp [hk]
    · simp [show ¬ i < k + 1 by omega, show ¬ i < k by omega, show k ≠ i by omega]
  · rw [Nat.testBit_mod_two_pow]
    rcases lt_trichotomy i k with h | rfl | h
    · simp [h, show i < k + 1 by omega]
    · simp [hk]
    · simp [show ¬ i < k + 1 by omega, show ¬ i < k by omega]

/-- The bits of `X` translated by the exclusive or with the bits of `c` below `k`; the blocks
are cut below `2 ^ W`. -/
private def xlate (W c X k : ℕ) : ℕ :=
  Nat.rec X (fun j r => cond (c.testBit j) (swapBit j (W - j - 1) r) r) k

private theorem testBit_xlate {W c X y : ℕ} (hy : y < 2 ^ W) (h : X.testBit y = true) :
    ∀ k ≤ W, (xlate W c X k).testBit (y ^^^ c % 2 ^ k) = true := by
  intro k
  induction k with
  | zero => intro _; rw [pow_zero, Nat.mod_one, Nat.xor_zero]; exact h
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    change (cond (c.testBit k) (swapBit k (W - k - 1) (xlate W c X k)) (xlate W c X k)).testBit
      _ = true
    rw [mod_two_pow_succ_eq]
    cases hc : c.testBit k
    · exact ih
    · have hlt : y ^^^ c % 2 ^ k < 2 ^ (k + 1 + (W - k - 1)) := by
        rw [show k + 1 + (W - k - 1) = W by omega]
        exact Nat.xor_lt_two_pow hy (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k))
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have := testBit_swapBit hlt ih
      rwa [Nat.xor_assoc] at this

/-- No `a ^^^ d ^^^ T`, for `a ∈ A` and `d ∈ D`, is in `B`: the bits of `A` translated by
`d ^^^ T` meet no bit of `B`. The numbers of `A` and the `d ^^^ T` lie below `2 ^ W`. -/
private def xorCheck (W T : ℕ) (A D B : List ℕ) : Bool :=
  (allR A fun a => Nat.blt a (2 ^ W)) && (allR D fun d => Nat.blt (d ^^^ T) (2 ^ W)) &&
    allR D fun d => Nat.beq (Nat.land (xlate W (d ^^^ T) (bitsOf A) W) (bitsOf B)) 0

private theorem notMem_of_xorCheck {W T : ℕ} {A D B : List ℕ}
    (h : xorCheck W T A D B = true) : ∀ a ∈ A, ∀ d ∈ D, a ^^^ d ^^^ T ∉ B := by
  simp only [xorCheck, Bool.and_eq_true] at h
  obtain ⟨⟨hA, hD⟩, h⟩ := h
  intro a ha d hd hB
  have ha' := Nat.blt_eq.mp (of_allR hA a ha)
  have hd' := Nat.blt_eq.mp (of_allR hD d hd)
  have h1 := testBit_xlate (c := d ^^^ T) ha' ((testBit_bitsOf A a).2 ha) W le_rfl
  rw [Nat.mod_eq_of_lt hd', ← Nat.xor_assoc] at h1
  have h2 := Nat.eq_of_beq_eq_true (of_allR h d hd)
  have h3 := congrArg (Nat.testBit · (a ^^^ d ^^^ T)) h2
  change Nat.testBit (_ &&& _) _ = Nat.testBit 0 _ at h3
  rw [Nat.testBit_and, h1, (testBit_bitsOf B _).2 hB, Nat.zero_testBit] at h3
  exact absurd h3 (by decide)

private theorem mem_false_of_xorCheck {t : NatTree} {W T : ℕ} {A D L : List ℕ}
    (hL : t.toList = L) (h : xorCheck W T A D L = true) :
    ∀ a ∈ A, ∀ d ∈ D, t.mem (a ^^^ d ^^^ T) = false :=
  fun a ha d hd => mem_false_of_notMem hL (notMem_of_xorCheck h a ha d hd)

private theorem mem_false_of_xorCheck_swap {t : NatTree} {W T : ℕ} {A D L : List ℕ}
    (hL : t.toList = L) (h : xorCheck W T A D L = true) :
    ∀ d ∈ D, ∀ a ∈ A, t.mem (d ^^^ a ^^^ T) = false := fun d hd a ha => by
  rw [Nat.xor_comm d a]
  exact mem_false_of_xorCheck hL h a ha d hd

/-! ### Parts of low weight -/

theorem code_single (i : Fin 37) : code (Pi.single i 1) = colCode i := by
  rw [code, Matrix.mulVec_single_one]
  revert i
  decide +kernel

/-- The code of the pattern with the binary digits of `n` on the qubits `pos`: the exclusive
or of the codes of its qubits. -/
def patCode {w : ℕ} (pos : Fin w → Fin 37) (n : ℕ) : ℕ :=
  FlagSchedule.xorOver n (FlagSchedule.gt fun k => colCode (pos k)) w

theorem gt_code_single {w : ℕ} (pos : Fin w → Fin 37) :
    (FlagSchedule.gt fun k => code (Pi.single (pos k) 1)) =
      FlagSchedule.gt fun k => colCode (pos k) := by
  simp only [code_single]

theorem code_x_push {w : ℕ} (pos : Fin w → Fin 37) (v : Symp (Fin w) F2) :
    code (Symp.x (push pos v)) = patCode pos (encW (Symp.x v)) := by
  rw [x_push_eq_sum, code_sum_eq_xorOver code_add, gt_code_single, patCode]

theorem code_z_push {w : ℕ} (pos : Fin w → Fin 37) (v : Symp (Fin w) F2) :
    code (Symp.z (push pos v)) = patCode pos (encW (Symp.z v)) := by
  rw [z_push_eq_sum, code_sum_eq_xorOver code_add, gt_code_single, patCode]

theorem colCode_mem_yOne : ∀ i : Fin 37, colCode i ∈ yOne := by decide +kernel

theorem colCode_mem_yTwo : ∀ i : Fin 37, colCode i ∈ yTwo := by
  have h : ∀ i : Fin 37, (bitsOf yTwo).testBit (colCode i) = true := by decide +kernel
  exact fun i => (testBit_bitsOf _ _).1 (h i)

theorem forall_mem_yTwo {p : ℕ → Prop} (h0 : ∀ a ∈ yTwo0, p a) (h1 : ∀ a ∈ yTwo1, p a)
    (h2 : ∀ a ∈ yTwo2, p a) (h3 : ∀ a ∈ yTwo3, p a) (h4 : ∀ a ∈ yTwo4, p a)
    (h5 : ∀ a ∈ yTwo5, p a) (h6 : ∀ a ∈ yTwo6, p a) (h7 : ∀ a ∈ yTwo7, p a) :
    ∀ a ∈ yTwo, p a := by
  intro a ha
  simp only [yTwo, List.mem_append] at ha
  rcases ha with ((((((h | h) | h) | h) | h) | h) | h) | h
  exacts [h0 a h, h1 a h, h2 a h, h3 a h, h4 a h, h5 a h, h6 a h, h7 a h]

theorem colCode_mem_tree : ∀ i : Fin 37, yTwoTree.mem (colCode i) = true := by decide +kernel

/-- The codes of the single qubits, as a list. -/
private def colList : List ℕ :=
  [262152, 262153, 262161, 262162, 262178, 262180, 262148, 262217,
  262225, 262290, 262306, 262436, 262404, 262216, 262736, 262800, 263328, 263456, 264256, 264768,
  266880, 267392, 263424, 272896, 274944, 283648, 279552, 272384, 307200, 315392, 335872, 368640,
  311296, 491520, 425984, 458752, 393216]

theorem colCode_pair_mem_tree :
    ∀ i j : Fin 37, yTwoTree.mem (colCode i ^^^ colCode j) = true := by
  have hc : ∀ i : Fin 37, colList.getD i 0 = colCode i := by decide +kernel
  have h : allR (List.range 37) (fun i => allR (List.range 37) fun j =>
      yTwoTree.memR (colList.getD i 0 ^^^ colList.getD j 0)) = true := by
    decide +kernel
  intro i j
  rw [← hc, ← hc, ← NatTree.memR_eq]
  exact of_allR (of_allR h i (List.mem_range.2 i.isLt)) j (List.mem_range.2 j.isLt)

theorem yTwoTree_toList : yTwoTree.toList = yTwo := by decide +kernel

theorem colCode_pair_mem_yTwo (i j : Fin 37) : colCode i ^^^ colCode j ∈ yTwo :=
  NatTree.mem_of_toList_eq yTwoTree_toList (colCode_pair_mem_tree i j)

theorem code_mem_yOne {u : Fin 37 → F2} (hu : hammingNorm u ≤ 1) : code u ∈ yOne := by
  rcases eq_of_hammingNorm_le_one hu with rfl | ⟨i, rfl⟩
  · rw [code_zero]; decide
  · rw [code_single]; exact colCode_mem_yOne i

theorem code_mem_yTwo {u : Fin 37 → F2} (hu : hammingNorm u ≤ 2) : code u ∈ yTwo := by
  rcases eq_of_hammingNorm_le_two hu with rfl | ⟨i, rfl⟩ | ⟨i, j, -, rfl⟩
  · rw [code_zero]; decide
  · rw [code_single]; exact colCode_mem_yTwo i
  · rw [code_add, code_single, code_single]; exact colCode_pair_mem_yTwo i j

theorem code_mem_tree {u : Fin 37 → F2} (hu : hammingNorm u ≤ 2) :
    yTwoTree.mem (code u) = true := by
  rcases eq_of_hammingNorm_le_two hu with rfl | ⟨i, rfl⟩ | ⟨i, j, -, rfl⟩
  · rw [code_zero]; decide
  · rw [code_single]; exact colCode_mem_tree i
  · rw [code_add, code_single, code_single]; exact colCode_pair_mem_tree i j

/-! ### The finite conditions -/

/-- The masks of the search: the checks whose qubits all come before the qubit. -/
def searchMasks : Fin 37 → ℕ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 8, 0, 16, 0, 32, 0, 64, 0, 128, 256, 0, 512, 0, 1024,
    2048, 0, 4096, 0, 8192, 16384, 0, 32768, 65536]

/-- The qubits of the search: masks and codes. -/
def searchList : List (ℕ × ℕ) :=
  [(0, 262152), (0, 262153), (0, 262161), (0, 262162), (0, 262178), (0, 262180), (0, 262148),
    (0, 262217), (0, 262225), (1, 262290), (0, 262306), (2, 262436), (0, 262404), (4, 262216),
    (8, 262736), (0, 262800), (16, 263328), (0, 263456), (32, 264256), (0, 264768), (64, 266880),
    (0, 267392), (128, 263424), (256, 272896), (0, 274944), (512, 283648), (0, 279552),
    (1024, 272384), (2048, 307200), (0, 315392), (4096, 335872), (0, 368640), (8192, 311296),
    (16384, 491520), (0, 425984), (32768, 458752), (65536, 393216)]

theorem searchList_eq :
    searchList = List.ofFn fun i => (searchMasks i, code (Pi.single i 1)) := by
  simp only [code_single]
  decide +kernel

theorem searchList_valid : SyndromeSearch.Valid searchList = true := by decide +kernel

-- The kernel runs the search over the parts of weight at most six.
theorem search_6 : SyndromeSearch.search searchList 0 6 [262144] = true := by
  rw [← SyndromeSearch.searchOne_eq]
  decide +kernel

/-- **No part of weight at most six has the code of the logical operator**, by the search
`SyndromeSearch.search`. -/
theorem nil_lowW : LowW code 6 262144 := fun u hu h =>
  SyndromeSearch.code_notMem_of_search code_add searchList_eq searchList_valid search_6 u hu
    (List.mem_singleton.2 h)

theorem one_one_cross : crossCheck yTwoTree 262144 yTwo oneCodes = true := by
  simp only [crossCheck, List.all_eq_true, Bool.not_eq_true', NatTree.memR_eq]
  exact mem_false_of_xorCheck (W := 19) yTwoTree_toList (by decide +kernel)

theorem one_one_check :
    ∀ d ∈ oneCodes, ∀ a ∈ yTwo, yTwoTree.mem (a ^^^ (d ^^^ 262144)) = false :=
  fun d hd a ha => by
    rw [← Nat.xor_assoc]
    exact mem_false_of_crossCheck one_one_cross a ha d hd

theorem one_cross : crossCheck yTwoTree 262144 yOne faceCodes = true := by
  simp only [crossCheck, List.all_eq_true, Bool.not_eq_true', NatTree.memR_eq]
  exact mem_false_of_xorCheck_swap (W := 19) yTwoTree_toList (by decide +kernel)

theorem one_check :
    ∀ d ∈ faceCodes, ∀ a ∈ yOne, yTwoTree.mem (a ^^^ (d ^^^ 262144)) = false :=
  fun d hd a ha => by
    rw [← Nat.xor_assoc]
    exact mem_false_of_crossCheck one_cross a ha d hd

theorem two_one_one_check :
    ∀ a ∈ oneCodes, ∀ b ∈ oneCodes, yTwoTree.mem (a ^^^ b ^^^ 262144) = false :=
  mem_false_of_bitCheck yTwoTree_toList (by decide +kernel)

theorem two_one_check :
    ∀ a ∈ oneCodes, ∀ b ∈ faceCodes, yTwoTree.mem (a ^^^ b ^^^ 262144) = false :=
  mem_false_of_xorCheck_swap (W := 19) yTwoTree_toList (by decide +kernel)

theorem two_check : ∀ a ∈ faceCodes, ∀ b ∈ faceCodes, a ^^^ b ≠ 262144 :=
  ne_of_bitCheck (by decide +kernel)

theorem oneTree_complete : ∀ c ∈ oneCodes, oneTree.mem c = true := by decide +kernel

private theorem oneTree_toList : oneTree.toList = oneCodes := by decide +kernel

theorem three_tree :
    ∀ a ∈ oneCodes, ∀ b ∈ oneCodes, oneTree.mem (a ^^^ b ^^^ 262144) = false :=
  mem_false_of_bitCheck oneTree_toList (by decide +kernel)

theorem three_check :
    ∀ a ∈ oneCodes, ∀ b ∈ oneCodes, ∀ c ∈ oneCodes, a ^^^ b ^^^ c ≠ 262144 := by
  intro a ha b hb c hc h
  have := oneTree_complete c hc
  rw [eq_xor_of_xor_eq h, three_tree a ha b hb] at this
  exact Bool.false_ne_true this

theorem codeConditions : CodeConditionsThree code 262144 faceCodes oneCodes where
  nil := nil_lowW
  one_one d hd := lowW_four code_add (fun _ => code_mem_yTwo) (fun _ => code_mem_tree)
    (one_one_check d hd)
  one d hd := lowW_three code_add (fun _ => code_mem_yOne) (fun _ => code_mem_tree)
    (one_check d hd)
  two_one_one a ha b hb := lowW_two (fun _ => code_mem_tree) (two_one_one_check a ha b hb)
  two_one a ha b hb := lowW_mono (lowW_two (fun _ => code_mem_tree) (two_one_check a ha b hb))
    (by norm_num)
  two := two_check
  three := three_check

end Tri37Flag

end PauliFrame
