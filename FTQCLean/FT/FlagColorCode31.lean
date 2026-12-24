/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagCodeCertificateThree
import FTQCLean.Stabilizer.SyndromeSearch
import FTQCLean.FT.FlagScheduleCheck
import FTQCLean.FT.FlagColorCode17

/-!
# The `[[31, 1, 7]]` color code and its codes of error parts for three faults

The `4.8.8` triangular color code of distance `7` (`ColorCode2D.tri31`) has three octagons and
twelve faces of weight four; each face carries an `X`-type and a `Z`-type check. The octagons
are measured with four flags (`PauliFrame.fourFlagEight`), the faces of weight four with one
flag. With the block-restart protocol of `FTQCLean.FT.FlagShorEC` this gives fault-tolerant
error correction (ECRP and ECCP) for three faults (`Tri31Flag.flagShorEC_isFTEC` in
`FTQCLean.FT.FlagColorCode31Circuits`), without hypotheses. This file holds the code and the
finite conditions on its codes.

Distinguishability uses the certificate `CodeConditionsThreeW` of
`FTQCLean.FT.FlagCodeCertificateThree`: the codes (syndrome and parity) of the sums of two
flagged errors of the same event lie in the codes of the patterns on one face
(`Tri31Flag.faceCodes`); for one fault on each side they lie in the shorter list
`Tri31Flag.oneCodes`, and for one fault on one side and two on the other in
`Tri31Flag.twoCodes`, both read off from the flagged patterns of the circuits. The remaining
conditions compare these lists with the codes of the parts of weight at most two.

## Main statements

* `ColorCode2D.tri31_numLogical`: the code encodes one logical qubit.
* `PauliFrame.Tri31Flag.mem_of_code_ne`: the logical criterion.
* `PauliFrame.Tri31Flag.codeConditions`: the finite conditions for three faults; their first
  part says that no logical operator has weight at most six.

Source: C. Chamberland, M. E. Beverland, *Flag fault-tolerant error correction with arbitrary
distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246.
-/

open Finset

namespace ColorCode2D

/-- The `[[31, 1, 7]]` `4.8.8` triangular 2D color code on `Fin 31` with three octagons and
twelve faces of weight four. -/
def tri31 : ColorComplex2D (Fin 31) (Fin 15) where
  face := ![
    ({0, 1, 2, 3} : Finset (Fin 31)),
    {4, 5, 8, 9},
    {6, 7, 10, 11},
    {12, 13, 18, 19},
    {14, 15, 20, 21},
    {16, 17, 22, 23},
    {1, 3, 6, 7},
    {4, 8, 12, 13},
    {2, 3, 5, 6, 9, 10, 14, 15},
    {8, 9, 13, 14, 19, 20, 25, 26},
    {10, 11, 15, 16, 21, 22, 27, 28},
    {17, 23, 29, 30},
    {18, 19, 24, 25},
    {20, 21, 26, 27},
    {22, 23, 28, 29}
  ]
  color := ![0, 0, 0, 0, 0, 0, 2, 1, 1, 2, 2, 2, 1, 1, 1]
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

/-- A right inverse of `tri31.checkMatrix`, certifying full rank `15`. -/
def tri31RightInverse : Matrix (Fin 31) (Fin 15) F2 :=
  Matrix.of fun v f =>
    match v.val with
    | 0 => ![1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0] f
    | 1 => ![0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0] f
    | 2 => ![0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0] f
    | 4 => ![0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0] f
    | 5 => ![0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0] f
    | 6 => ![0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0] f
    | 8 => ![0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] f
    | 10 => ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0] f
    | 12 => ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] f
    | 14 => ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] f
    | 16 => ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1] f
    | 17 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] f
    | 18 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] f
    | 20 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] f
    | 22 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] f
    | _ => 0

theorem tri31_checkMatrix_mul_rightInverse : tri31.checkMatrix * tri31RightInverse = 1 :=
  mul_eq_of_bits
    [15, 816, 3264, 798720, 3194880, 12779520, 202, 12560, 50796, 102261504, 409046016,
    1619132416, 51118080, 204472320, 817889280]
    [1, 37, 70, 4149, 16661, 66627, 3, 53, 5, 272, 1091, 197699, 266293, 1064965,
    4259840]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tri31_finrank_C_X : Module.finrank F2 tri31.toCSSCode.C_X = 15 :=
  (LinearCode.finrank_ofGenerator_of_mul_eq_one tri31_checkMatrix_mul_rightInverse).trans
    (Fintype.card_fin 15)

/-- `tri31` encodes exactly `1` logical qubit. -/
theorem tri31_numLogical : tri31.toStabCode.numLogical = 1 := by
  have h := tri31.toCSSCode.numLogical_toStabCode_add
  rw [← tri31.isSelfDual, tri31_finrank_C_X, Fintype.card_fin] at h
  change tri31.toStabCode.numLogical + 15 + 15 = 31 at h
  omega

end ColorCode2D

namespace PauliFrame

namespace Tri31Flag

open ColorCode2D Matrix FlagSchedule

/-! ### The code of a part: syndrome and parity -/

/-- The fifteen checks and the all-ones row. -/
def rowK : Matrix (Fin 16) (Fin 31) F2 :=
  Matrix.of fun r i => if h : r.val < 15 then tri31.checkMatrix ⟨r.val, h⟩ i else 1

/-- The code of a part: its syndrome (fifteen bits) and its parity (bit `15`), in binary. -/
def code (u : Fin 31 → F2) : ℕ := (SyndromePacking.bitmask 16).enc (rowK *ᵥ u)

theorem code_add (u v : Fin 31 → F2) : code (u + v) = code u ^^^ code v := by
  rw [code, Matrix.mulVec_add, ← (SyndromePacking.bitmask 16).add_enc]
  rfl

theorem code_zero : code 0 = 0 := by
  have h := code_add 0 0
  rwa [add_zero, Nat.xor_self] at h

theorem rowK_mulVec_eq_zero {c : Fin 31 → F2} (hc : c ∈ tri31.toCSSCode.C_X) :
    rowK *ᵥ c = 0 := by
  have hdual : c ∈ tri31.toCSSCode.C_Z.dual := tri31.toCSSCode.orth hc
  rw [ColorComplex2D.toCSSCode_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hdual
  have hone := tri31.one_mem_dual_C_X
  rw [LinearCode.mem_dual] at hone
  funext r
  by_cases hr : r.val < 15
  · have := congrFun hdual ⟨r.val, hr⟩
    simpa [rowK, mulVec, hr, dotProduct] using this
  · have := hone c hc
    simpa [rowK, mulVec, hr, dotProduct] using this

theorem code_one : code 1 = 32768 := by decide +kernel

/-- **The logical criterion**: a part with trivial syndrome lies in the stabilizer unless its
code is `2 ^ 15` (trivial syndrome, odd parity). -/
theorem mem_of_code_ne (u : Fin 31 → F2) (hu : u ∈ tri31.toCSSCode.C_Z.dual)
    (hc : code u ≠ 32768) : u ∈ tri31.toCSSCode.C_X := by
  rw [tri31.C_Z_dual_eq_sup_one (by decide) tri31_numLogical, Submodule.mem_sup] at hu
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

theorem mem_x_of_code_ne (u : Fin 31 → F2)
    (hu : Symp.mk u 0 ∈ Symp.dual tri31.toStabCode.hat) (hc : code u ≠ 32768) :
    Symp.mk u 0 ∈ tri31.toStabCode.hat := by
  rw [ColorComplex2D.toStabCode, CSSCode.mem_dual_hat_toStabCode, Symp.x_mk] at hu
  rw [ColorComplex2D.toStabCode, CSSCode.mem_hat_toStabCode, Symp.x_mk, Symp.z_mk]
  exact ⟨mem_of_code_ne u hu.1 hc, Submodule.zero_mem _⟩

theorem mem_z_of_code_ne (u : Fin 31 → F2)
    (hu : Symp.mk 0 u ∈ Symp.dual tri31.toStabCode.hat) (hc : code u ≠ 32768) :
    Symp.mk 0 u ∈ tri31.toStabCode.hat := by
  rw [ColorComplex2D.toStabCode, CSSCode.mem_dual_hat_toStabCode, Symp.z_mk] at hu
  rw [ColorComplex2D.toStabCode, CSSCode.mem_hat_toStabCode, Symp.x_mk, Symp.z_mk]
  refine ⟨Submodule.zero_mem _, ?_⟩
  have hu' : u ∈ tri31.toCSSCode.C_Z.dual := hu.2
  exact mem_of_code_ne u hu' hc

/-! ### Codes of single qubits and of patterns -/

/-- The codes of the single qubits. -/
def colCode : Fin 31 → ℕ := ![32769, 32833, 33025, 33089, 32898, 33026, 33092, 32836, 33410, 33538,
  34052, 33796, 32904, 33416, 33552, 34064, 33824, 34848, 36872, 37384, 41488, 42000, 50208, 51232,
  36864, 37376, 41472, 41984, 50176, 51200, 34816]

theorem code_single (i : Fin 31) : code (Pi.single i 1) = colCode i := by
  rw [code, Matrix.mulVec_single_one]
  revert i
  decide +kernel

/-- The code of the pattern with the binary digits of `n` on the qubits `pos`. -/
def patCode {w : ℕ} (pos : Fin w → Fin 31) (n : ℕ) : ℕ :=
  xorOver n (gt fun k => colCode (pos k)) w

theorem gt_code_single {w : ℕ} (pos : Fin w → Fin 31) :
    (gt fun k => code (Pi.single (pos k) 1)) = gt fun k => colCode (pos k) := by
  simp only [code_single]

theorem code_x_push {w : ℕ} (pos : Fin w → Fin 31) (v : Symp (Fin w) F2) :
    code (Symp.x (push pos v)) = patCode pos (encW (Symp.x v)) := by
  rw [x_push_eq_sum, code_sum_eq_xorOver code_add, gt_code_single, patCode]

theorem code_z_push {w : ℕ} (pos : Fin w → Fin 31) (v : Symp (Fin w) F2) :
    code (Symp.z (push pos v)) = patCode pos (encW (Symp.z v)) := by
  rw [z_push_eq_sum, code_sum_eq_xorOver code_add, gt_code_single, patCode]

/-! ### The lists of codes -/

/-- The codes of all patterns on one face. -/
def faceCodes : List ℕ :=
  [0, 2, 3, 4, 5, 6, 8, 10, 16, 17, 18, 20, 23, 24, 26, 32, 36, 48, 52,
  64, 67, 69, 70, 81, 82, 84, 87, 256, 260, 261, 272, 276, 288, 292, 304, 308, 320, 384, 386, 392,
  394, 400, 402, 408, 410, 512, 515, 517, 518, 520, 522, 529, 530, 532, 535, 576, 579, 581, 582,
  593, 594, 596, 599, 896, 1024, 1027, 1029, 1030, 1041, 1042, 1044, 1047, 1088, 1091, 1093, 1094,
  1105, 1106, 1108, 1111, 1344, 1536, 1539, 1541, 1542, 1552, 1553, 1554, 1556, 1559, 1600, 1603,
  1605, 1606, 1617, 1618, 1620, 1623, 3072, 3104, 4224, 4226, 4232, 4234, 4240, 4242, 4248, 4250,
  4352, 4354, 4360, 4362, 4368, 4370, 4376, 4378, 4736, 8192, 8196, 8208, 8212, 8224, 8228, 8240,
  8244, 8320, 8322, 8328, 8330, 8336, 8338, 8344, 8346, 8448, 8450, 8452, 8456, 8458, 8464, 8466,
  8468, 8472, 8474, 8480, 8484, 8496, 8500, 9984, 12288, 12290, 12296, 12298, 12304, 12306, 12312,
  12314, 12672, 12674, 12680, 12682, 12688, 12690, 12696, 12698, 16384, 16388, 16400, 16404, 16416,
  16420, 16432, 16436, 16640, 16644, 16656, 16660, 16672, 16676, 16688, 16692, 19456, 24576, 24580,
  24592, 24596, 24608, 24612, 24624, 24628, 24832, 24836, 24848, 24852, 24864, 24868, 24880, 24884,
  32769, 32833, 32836, 32898, 32904, 33025, 33026, 33028, 33031, 33040, 33043, 33045, 33046, 33089,
  33090, 33092, 33095, 33104, 33107, 33109, 33110, 33408, 33410, 33416, 33418, 33424, 33426, 33432,
  33434, 33536, 33537, 33538, 33540, 33543, 33544, 33546, 33552, 33554, 33555, 33557, 33558, 33560,
  33562, 33601, 33602, 33604, 33607, 33616, 33619, 33621, 33622, 33792, 33796, 33808, 33812, 33824,
  33828, 33840, 33844, 34048, 34049, 34050, 34052, 34055, 34064, 34067, 34068, 34069, 34070, 34080,
  34084, 34096, 34100, 34113, 34114, 34116, 34119, 34128, 34131, 34133, 34134, 34561, 34562, 34564,
  34567, 34576, 34579, 34581, 34582, 34625, 34626, 34628, 34631, 34640, 34643, 34645, 34646, 34816,
  34848, 36864, 36872, 37376, 37378, 37384, 37386, 37392, 37394, 37400, 37402, 37760, 37762, 37768,
  37770, 37776, 37778, 37784, 37786, 41472, 41474, 41480, 41482, 41488, 41490, 41496, 41498, 41856,
  41858, 41864, 41866, 41872, 41874, 41880, 41882, 41984, 41988, 42000, 42004, 42016, 42020, 42032,
  42036, 42240, 42244, 42256, 42260, 42272, 42276, 42288, 42292, 45696, 45698, 45704, 45706, 45712,
  45714, 45720, 45722, 45824, 45826, 45832, 45834, 45840, 45842, 45848, 45850, 50176, 50180, 50192,
  50196, 50208, 50212, 50224, 50228, 50432, 50436, 50448, 50452, 50464, 50468, 50480, 50484, 51200,
  51232, 58368, 58372, 58384, 58388, 58400, 58404, 58416, 58420, 58624, 58628, 58640, 58644, 58656,
  58660, 58672, 58676]

/-- The codes of the sums of the parts of two flagged errors of one fault of the same event. -/
def oneCodes : List ℕ :=
  [0, 5, 8, 10, 16, 18, 32, 36, 64, 256, 384, 512, 1088, 1536, 3072, 4224,
  8448, 12288, 16384, 24576, 32769, 32833, 32836, 32898, 32904, 33025, 33026, 33089, 33092, 33410,
  33416, 33538, 33552, 33796, 33824, 34052, 34064, 34816, 34848, 36864, 36872, 37376, 37384, 41472,
  41488, 41984, 42000, 50176, 50208, 51200, 51232]

/-- The codes of the sums of the parts of a flagged error of one fault and one of two faults of
the same event. -/
def twoCodes : List ℕ :=
  [0, 3, 5, 8, 10, 16, 18, 20, 32, 36, 64, 67, 69, 70, 256, 261, 276, 292,
  304, 320, 384, 394, 402, 408, 512, 515, 520, 522, 529, 530, 579, 582, 593, 596, 896, 1029, 1030,
  1041, 1042, 1088, 1093, 1105, 1108, 1344, 1536, 1542, 1552, 1554, 1556, 3072, 3104, 4224, 4226,
  4232, 4234, 4354, 4362, 4368, 4376, 4736, 8196, 8212, 8224, 8240, 8322, 8328, 8338, 8344, 8448,
  8450, 8452, 8464, 8466, 8468, 9984, 12288, 12296, 12304, 12312, 16384, 16388, 16416, 16420, 16644,
  16656, 16676, 16688, 19456, 24576, 24592, 24608, 24624, 32769, 32833, 32836, 32898, 32904, 33025,
  33026, 33028, 33031, 33089, 33092, 33410, 33416, 33424, 33434, 33538, 33540, 33543, 33552, 33557,
  33796, 33824, 34049, 34050, 34052, 34064, 34069, 34080, 34100, 34561, 34562, 34625, 34628, 34816,
  34848, 36864, 36872, 37376, 37384, 37392, 37394, 37402, 41472, 41474, 41480, 41488, 41490, 41984,
  42000, 42016, 42020, 42036, 45698, 45704, 45826, 45840, 50176, 50180, 50192, 50208, 50212, 51200,
  51232, 58372, 58400, 58628, 58640]

/-- The codes of the parts of weight at most one. -/
def yOne : List ℕ :=
  [0, 32769, 32833, 32836, 32898, 32904, 33025, 33026, 33089, 33092, 33410,
  33416, 33538, 33552, 33796, 33824, 34052, 34064, 34816, 34848, 36864, 36872, 37376, 37384, 41472,
  41488, 41984, 42000, 50176, 50208, 51200, 51232]

/-- The codes of the parts of weight at most two, part 0. -/
def yTwo0 : List ℕ :=
  [0, 3, 5, 8, 10, 16, 18, 20, 32, 36, 64, 67, 69, 70, 131, 137, 195, 198,
  201, 204, 256, 259, 261, 276, 292, 304, 320, 323, 325, 326, 384, 387, 393, 394, 402, 408, 451,
  454, 457, 460, 512, 515, 520, 522, 529, 530, 579, 582, 593, 596, 643, 649, 707, 710, 713, 716,
  771, 785, 835, 838, 849, 852, 896, 899, 905, 906, 914, 920, 963, 966, 969, 972, 1029, 1030, 1041,
  1042, 1057, 1088, 1093, 1105, 1108, 1121, 1124, 1158, 1164, 1186, 1192, 1285, 1286, 1297, 1313,
  1314, 1344, 1349, 1361, 1364, 1377, 1380, 1414, 1420, 1426, 1432, 1536, 1542, 1552, 1554, 1556,
  1670, 1676]

/-- The codes of the parts of weight at most two, part 1. -/
def yTwo1 : List ℕ :=
  [1698, 1704, 1798, 1812, 1826, 1840, 1926, 1932, 1938, 1944, 2049, 2081,
  2113, 2116, 2145, 2148, 2178, 2184, 2210, 2216, 2305, 2306, 2337, 2338, 2369, 2372, 2401, 2404,
  2690, 2696, 2722, 2728, 2818, 2832, 2850, 2864, 3072, 3076, 3104, 3108, 3332, 3344, 3364, 3376,
  4097, 4105, 4161, 4164, 4169, 4172, 4224, 4226, 4232, 4234, 4353, 4354, 4361, 4362, 4368, 4376,
  4417, 4420, 4425, 4428, 4609, 4617, 4673, 4676, 4681, 4684, 4736, 4738, 4744, 4746, 4865, 4866,
  4873, 4874, 4880, 4888, 4929, 4932, 4937, 4940, 5124, 5132, 5152, 5160, 5380, 5388, 5392, 5400,
  5636, 5644, 5664, 5672, 5892, 5900, 5904, 5912, 6144, 6152, 6176, 6184, 6656, 6664, 6688, 6696,
  8196]

/-- The codes of the parts of weight at most two, part 2. -/
def yTwo2 : List ℕ :=
  [8212, 8224, 8240, 8322, 8328, 8338, 8344, 8448, 8450, 8452, 8464, 8466,
  8468, 8705, 8721, 8769, 8772, 8785, 8788, 8834, 8840, 8850, 8856, 8961, 8962, 8977, 8978, 9025,
  9028, 9041, 9044, 9217, 9233, 9281, 9284, 9297, 9300, 9346, 9352, 9362, 9368, 9473, 9474, 9489,
  9490, 9537, 9540, 9553, 9556, 9732, 9748, 9760, 9776, 9858, 9864, 9874, 9880, 9984, 9986, 9988,
  10000, 10002, 10004, 10752, 10768, 10784, 10800, 11264, 11280, 11296, 11312, 12288, 12296, 12304,
  12312, 12800, 12808, 12816, 12824, 13312, 13320, 13328, 13336, 13824, 13832, 13840, 13848, 16384,
  16388, 16416, 16420, 16644, 16656, 16676, 16688, 17409, 17441, 17473, 17476, 17505, 17508, 17538,
  17544, 17570, 17576, 17665, 17666, 17697, 17698]

/-- The codes of the parts of weight at most two, part 3. -/
def yTwo3 : List ℕ :=
  [17729, 17732, 17761, 17764, 18050, 18056, 18082, 18088, 18178, 18192,
  18210, 18224, 18433, 18465, 18497, 18500, 18529, 18532, 18562, 18568, 18594, 18600, 18689, 18690,
  18721, 18722, 18753, 18756, 18785, 18788, 19074, 19080, 19106, 19112, 19202, 19216, 19234, 19248,
  19456, 19460, 19488, 19492, 19716, 19728, 19748, 19760, 21504, 21512, 21536, 21544, 22016, 22024,
  22048, 22056, 22528, 22536, 22560, 22568, 23040, 23048, 23072, 23080, 24576, 24592, 24608, 24624,
  26112, 26128, 26144, 26160, 27136, 27152, 27168, 27184, 27648, 27664, 27680, 27696, 32769, 32833,
  32836, 32898, 32904, 33025, 33026, 33089, 33092, 33410, 33416, 33538, 33552, 33796, 33824, 34052,
  34064, 34816, 34848, 36864, 36872, 37376, 37384, 41472, 41488, 41984, 42000, 50176, 50208, 51200,
  51232]

/-- The codes of the parts of weight at most two. -/
def yTwo : List ℕ := yTwo0 ++ yTwo1 ++ yTwo2 ++ yTwo3

/-- The codes of the parts of weight at most two, as a search tree. -/
def yTwoTree : NatTree :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf 0
    .leaf) 3 (.node .leaf 5 .leaf)) 8 (.node (.node .leaf 10 .leaf) 16 .leaf)) 18 (.node (.node
    (.node .leaf 20 .leaf) 32 (.node .leaf 36 .leaf)) 64 (.node (.node .leaf 67 .leaf) 69 .leaf)))
    70 (.node (.node (.node (.node .leaf 131 .leaf) 137 (.node .leaf 195 .leaf)) 198 (.node (.node
    .leaf 201 .leaf) 204 .leaf)) 256 (.node (.node (.node .leaf 259 .leaf) 261 (.node .leaf 276
    .leaf)) 292 (.node (.node .leaf 304 .leaf) 320 .leaf)))) 323 (.node (.node (.node (.node (.node
    .leaf 325 .leaf) 326 (.node .leaf 384 .leaf)) 387 (.node (.node .leaf 393 .leaf) 394 .leaf)) 402
    (.node (.node (.node .leaf 408 .leaf) 451 (.node .leaf 454 .leaf)) 457 (.node (.node .leaf 460
    .leaf) 512 .leaf))) 515 (.node (.node (.node (.node .leaf 520 .leaf) 522 (.node .leaf 529
    .leaf)) 530 (.node (.node .leaf 579 .leaf) 582 .leaf)) 593 (.node (.node (.node .leaf 596 .leaf)
    643 .leaf) 649 (.node (.node .leaf 707 .leaf) 710 .leaf))))) 713 (.node (.node (.node (.node
    (.node (.node .leaf 716 .leaf) 771 (.node .leaf 785 .leaf)) 835 (.node (.node .leaf 838 .leaf)
    849 .leaf)) 852 (.node (.node (.node .leaf 896 .leaf) 899 (.node .leaf 905 .leaf)) 906 (.node
    (.node .leaf 914 .leaf) 920 .leaf))) 963 (.node (.node (.node (.node .leaf 966 .leaf) 969 (.node
    .leaf 972 .leaf)) 1029 (.node (.node .leaf 1030 .leaf) 1041 .leaf)) 1042 (.node (.node (.node
    .leaf 1057 .leaf) 1088 (.node .leaf 1093 .leaf)) 1105 (.node (.node .leaf 1108 .leaf) 1121
    .leaf)))) 1124 (.node (.node (.node (.node (.node .leaf 1158 .leaf) 1164 (.node .leaf 1186
    .leaf)) 1192 (.node (.node .leaf 1285 .leaf) 1286 .leaf)) 1297 (.node (.node (.node .leaf 1313
    .leaf) 1314 (.node .leaf 1344 .leaf)) 1349 (.node (.node .leaf 1361 .leaf) 1364 .leaf))) 1377
    (.node (.node (.node (.node .leaf 1380 .leaf) 1414 (.node .leaf 1420 .leaf)) 1426 (.node (.node
    .leaf 1432 .leaf) 1536 .leaf)) 1542 (.node (.node (.node .leaf 1552 .leaf) 1554 .leaf) 1556
    (.node (.node .leaf 1670 .leaf) 1676 .leaf)))))) 1698 (.node (.node (.node (.node (.node (.node
    (.node .leaf 1704 .leaf) 1798 (.node .leaf 1812 .leaf)) 1826 (.node (.node .leaf 1840 .leaf)
    1926 .leaf)) 1932 (.node (.node (.node .leaf 1938 .leaf) 1944 (.node .leaf 2049 .leaf)) 2081
    (.node (.node .leaf 2113 .leaf) 2116 .leaf))) 2145 (.node (.node (.node (.node .leaf 2148 .leaf)
    2178 (.node .leaf 2184 .leaf)) 2210 (.node (.node .leaf 2216 .leaf) 2305 .leaf)) 2306 (.node
    (.node (.node .leaf 2337 .leaf) 2338 (.node .leaf 2369 .leaf)) 2372 (.node (.node .leaf 2401
    .leaf) 2404 .leaf)))) 2690 (.node (.node (.node (.node (.node .leaf 2696 .leaf) 2722 (.node
    .leaf 2728 .leaf)) 2818 (.node (.node .leaf 2832 .leaf) 2850 .leaf)) 2864 (.node (.node (.node
    .leaf 3072 .leaf) 3076 (.node .leaf 3104 .leaf)) 3108 (.node (.node .leaf 3332 .leaf) 3344
    .leaf))) 3364 (.node (.node (.node (.node .leaf 3376 .leaf) 4097 (.node .leaf 4105 .leaf)) 4161
    (.node (.node .leaf 4164 .leaf) 4169 .leaf)) 4172 (.node (.node (.node .leaf 4224 .leaf) 4226
    .leaf) 4232 (.node (.node .leaf 4234 .leaf) 4353 .leaf))))) 4354 (.node (.node (.node (.node
    (.node (.node .leaf 4361 .leaf) 4362 (.node .leaf 4368 .leaf)) 4376 (.node (.node .leaf 4417
    .leaf) 4420 .leaf)) 4425 (.node (.node (.node .leaf 4428 .leaf) 4609 (.node .leaf 4617 .leaf))
    4673 (.node (.node .leaf 4676 .leaf) 4681 .leaf))) 4684 (.node (.node (.node (.node .leaf 4736
    .leaf) 4738 (.node .leaf 4744 .leaf)) 4746 (.node (.node .leaf 4865 .leaf) 4866 .leaf)) 4873
    (.node (.node (.node .leaf 4874 .leaf) 4880 .leaf) 4888 (.node (.node .leaf 4929 .leaf) 4932
    .leaf)))) 4937 (.node (.node (.node (.node (.node .leaf 4940 .leaf) 5124 (.node .leaf 5132
    .leaf)) 5152 (.node (.node .leaf 5160 .leaf) 5380 .leaf)) 5388 (.node (.node (.node .leaf 5392
    .leaf) 5400 (.node .leaf 5636 .leaf)) 5644 (.node (.node .leaf 5664 .leaf) 5672 .leaf))) 5892
    (.node (.node (.node (.node .leaf 5900 .leaf) 5904 (.node .leaf 5912 .leaf)) 6144 (.node (.node
    .leaf 6152 .leaf) 6176 .leaf)) 6184 (.node (.node (.node .leaf 6656 .leaf) 6664 .leaf) 6688
    (.node (.node .leaf 6696 .leaf) 8196 .leaf))))))) 8212 (.node (.node (.node (.node (.node (.node
    (.node (.node .leaf 8224 .leaf) 8240 (.node .leaf 8322 .leaf)) 8328 (.node (.node .leaf 8338
    .leaf) 8344 .leaf)) 8448 (.node (.node (.node .leaf 8450 .leaf) 8452 (.node .leaf 8464 .leaf))
    8466 (.node (.node .leaf 8468 .leaf) 8705 .leaf))) 8721 (.node (.node (.node (.node .leaf 8769
    .leaf) 8772 (.node .leaf 8785 .leaf)) 8788 (.node (.node .leaf 8834 .leaf) 8840 .leaf)) 8850
    (.node (.node (.node .leaf 8856 .leaf) 8961 (.node .leaf 8962 .leaf)) 8977 (.node (.node .leaf
    8978 .leaf) 9025 .leaf)))) 9028 (.node (.node (.node (.node (.node .leaf 9041 .leaf) 9044 (.node
    .leaf 9217 .leaf)) 9233 (.node (.node .leaf 9281 .leaf) 9284 .leaf)) 9297 (.node (.node (.node
    .leaf 9300 .leaf) 9346 (.node .leaf 9352 .leaf)) 9362 (.node (.node .leaf 9368 .leaf) 9473
    .leaf))) 9474 (.node (.node (.node (.node .leaf 9489 .leaf) 9490 (.node .leaf 9537 .leaf)) 9540
    (.node (.node .leaf 9553 .leaf) 9556 .leaf)) 9732 (.node (.node (.node .leaf 9748 .leaf) 9760
    .leaf) 9776 (.node (.node .leaf 9858 .leaf) 9864 .leaf))))) 9874 (.node (.node (.node (.node
    (.node (.node .leaf 9880 .leaf) 9984 (.node .leaf 9986 .leaf)) 9988 (.node (.node .leaf 10000
    .leaf) 10002 .leaf)) 10004 (.node (.node (.node .leaf 10752 .leaf) 10768 (.node .leaf 10784
    .leaf)) 10800 (.node (.node .leaf 11264 .leaf) 11280 .leaf))) 11296 (.node (.node (.node (.node
    .leaf 11312 .leaf) 12288 (.node .leaf 12296 .leaf)) 12304 (.node (.node .leaf 12312 .leaf) 12800
    .leaf)) 12808 (.node (.node (.node .leaf 12816 .leaf) 12824 .leaf) 13312 (.node (.node .leaf
    13320 .leaf) 13328 .leaf)))) 13336 (.node (.node (.node (.node (.node .leaf 13824 .leaf) 13832
    (.node .leaf 13840 .leaf)) 13848 (.node (.node .leaf 16384 .leaf) 16388 .leaf)) 16416 (.node
    (.node (.node .leaf 16420 .leaf) 16644 (.node .leaf 16656 .leaf)) 16676 (.node (.node .leaf
    16688 .leaf) 17409 .leaf))) 17441 (.node (.node (.node (.node .leaf 17473 .leaf) 17476 (.node
    .leaf 17505 .leaf)) 17508 (.node (.node .leaf 17538 .leaf) 17544 .leaf)) 17570 (.node (.node
    (.node .leaf 17576 .leaf) 17665 .leaf) 17666 (.node (.node .leaf 17697 .leaf) 17698 .leaf))))))
    17729 (.node (.node (.node (.node (.node (.node (.node .leaf 17732 .leaf) 17761 (.node .leaf
    17764 .leaf)) 18050 (.node (.node .leaf 18056 .leaf) 18082 .leaf)) 18088 (.node (.node (.node
    .leaf 18178 .leaf) 18192 (.node .leaf 18210 .leaf)) 18224 (.node (.node .leaf 18433 .leaf) 18465
    .leaf))) 18497 (.node (.node (.node (.node .leaf 18500 .leaf) 18529 (.node .leaf 18532 .leaf))
    18562 (.node (.node .leaf 18568 .leaf) 18594 .leaf)) 18600 (.node (.node (.node .leaf 18689
    .leaf) 18690 (.node .leaf 18721 .leaf)) 18722 (.node (.node .leaf 18753 .leaf) 18756 .leaf))))
    18785 (.node (.node (.node (.node (.node .leaf 18788 .leaf) 19074 (.node .leaf 19080 .leaf))
    19106 (.node (.node .leaf 19112 .leaf) 19202 .leaf)) 19216 (.node (.node (.node .leaf 19234
    .leaf) 19248 (.node .leaf 19456 .leaf)) 19460 (.node (.node .leaf 19488 .leaf) 19492 .leaf)))
    19716 (.node (.node (.node (.node .leaf 19728 .leaf) 19748 (.node .leaf 19760 .leaf)) 21504
    (.node (.node .leaf 21512 .leaf) 21536 .leaf)) 21544 (.node (.node (.node .leaf 22016 .leaf)
    22024 .leaf) 22048 (.node (.node .leaf 22056 .leaf) 22528 .leaf))))) 22536 (.node (.node (.node
    (.node (.node (.node .leaf 22560 .leaf) 22568 (.node .leaf 23040 .leaf)) 23048 (.node (.node
    .leaf 23072 .leaf) 23080 .leaf)) 24576 (.node (.node (.node .leaf 24592 .leaf) 24608 (.node
    .leaf 24624 .leaf)) 26112 (.node (.node .leaf 26128 .leaf) 26144 .leaf))) 26160 (.node (.node
    (.node (.node .leaf 27136 .leaf) 27152 (.node .leaf 27168 .leaf)) 27184 (.node (.node .leaf
    27648 .leaf) 27664 .leaf)) 27680 (.node (.node (.node .leaf 27696 .leaf) 32769 .leaf) 32833
    (.node (.node .leaf 32836 .leaf) 32898 .leaf)))) 32904 (.node (.node (.node (.node (.node .leaf
    33025 .leaf) 33026 (.node .leaf 33089 .leaf)) 33092 (.node (.node .leaf 33410 .leaf) 33416
    .leaf)) 33538 (.node (.node (.node .leaf 33552 .leaf) 33796 (.node .leaf 33824 .leaf)) 34052
    (.node (.node .leaf 34064 .leaf) 34816 .leaf))) 34848 (.node (.node (.node (.node .leaf 36864
    .leaf) 36872 (.node .leaf 37376 .leaf)) 37384 (.node (.node .leaf 41472 .leaf) 41488 .leaf))
    41984 (.node (.node (.node .leaf 42000 .leaf) 50176 .leaf) 50208 (.node (.node .leaf 51200
    .leaf) 51232 .leaf))))))))

/-- The codes of `oneCodes`, as a search tree. -/
def oneTree : NatTree :=
  (.node (.node (.node (.node (.node (.node .leaf 0 .leaf) 5 (.node .leaf 8
    .leaf)) 10 (.node (.node .leaf 16 .leaf) 18 .leaf)) 32 (.node (.node (.node .leaf 36 .leaf) 64
    .leaf) 256 (.node (.node .leaf 384 .leaf) 512 .leaf))) 1088 (.node (.node (.node (.node .leaf
    1536 .leaf) 3072 (.node .leaf 4224 .leaf)) 8448 (.node (.node .leaf 12288 .leaf) 16384 .leaf))
    24576 (.node (.node (.node .leaf 32769 .leaf) 32833 .leaf) 32836 (.node (.node .leaf 32898
    .leaf) 32904 .leaf)))) 33025 (.node (.node (.node (.node (.node .leaf 33026 .leaf) 33089 (.node
    .leaf 33092 .leaf)) 33410 (.node (.node .leaf 33416 .leaf) 33538 .leaf)) 33552 (.node (.node
    (.node .leaf 33796 .leaf) 33824 .leaf) 34052 (.node (.node .leaf 34064 .leaf) 34816 .leaf)))
    34848 (.node (.node (.node (.node .leaf 36864 .leaf) 36872 (.node .leaf 37376 .leaf)) 37384
    (.node (.node .leaf 41472 .leaf) 41488 .leaf)) 41984 (.node (.node (.node .leaf 42000 .leaf)
    50176 .leaf) 50208 (.node (.node .leaf 51200 .leaf) 51232 .leaf)))))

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

/-! ### Parts of low weight -/

theorem colCode_mem_yOne : ∀ i : Fin 31, colCode i ∈ yOne := by decide +kernel

theorem colCode_mem_yTwo : ∀ i : Fin 31, colCode i ∈ yTwo := by
  have h : ∀ i : Fin 31, (bitsOf yTwo).testBit (colCode i) = true := by decide +kernel
  exact fun i => (testBit_bitsOf _ _).1 (h i)

theorem forall_mem_yTwo {p : ℕ → Prop} (h0 : ∀ a ∈ yTwo0, p a) (h1 : ∀ a ∈ yTwo1, p a)
    (h2 : ∀ a ∈ yTwo2, p a) (h3 : ∀ a ∈ yTwo3, p a) : ∀ a ∈ yTwo, p a := by
  intro a ha
  simp only [yTwo, List.mem_append] at ha
  rcases ha with ((h | h) | h) | h
  exacts [h0 a h, h1 a h, h2 a h, h3 a h]

theorem colCode_mem_tree : ∀ i : Fin 31, yTwoTree.mem (colCode i) = true := by decide +kernel

/-- The codes of the single qubits, as a list. -/
private def colList : List ℕ :=
  [32769, 32833, 33025, 33089, 32898, 33026, 33092, 32836, 33410, 33538,
  34052, 33796, 32904, 33416, 33552, 34064, 33824, 34848, 36872, 37384, 41488, 42000, 50208, 51232,
  36864, 37376, 41472, 41984, 50176, 51200, 34816]

theorem colCode_pair_mem_tree :
    ∀ i j : Fin 31, yTwoTree.mem (colCode i ^^^ colCode j) = true := by
  have hc : ∀ i : Fin 31, colList.getD i 0 = colCode i := by decide +kernel
  have h : allR (List.range 31) (fun i => allR (List.range 31) fun j =>
      yTwoTree.memR (colList.getD i 0 ^^^ colList.getD j 0)) = true := by
    decide +kernel
  intro i j
  rw [← hc, ← hc, ← NatTree.memR_eq]
  exact of_allR (of_allR h i (List.mem_range.2 i.isLt)) j (List.mem_range.2 j.isLt)

theorem yTwoTree_toList : yTwoTree.toList = yTwo := by decide +kernel

theorem colCode_pair_mem_yTwo (i j : Fin 31) : colCode i ^^^ colCode j ∈ yTwo :=
  NatTree.mem_of_toList_eq yTwoTree_toList (colCode_pair_mem_tree i j)

theorem code_mem_yOne {u : Fin 31 → F2} (hu : hammingNorm u ≤ 1) : code u ∈ yOne := by
  rcases eq_of_hammingNorm_le_one hu with rfl | ⟨i, rfl⟩
  · rw [code_zero]; decide
  · rw [code_single]; exact colCode_mem_yOne i

theorem code_mem_yTwo {u : Fin 31 → F2} (hu : hammingNorm u ≤ 2) : code u ∈ yTwo := by
  rcases eq_of_hammingNorm_le_two hu with rfl | ⟨i, rfl⟩ | ⟨i, j, -, rfl⟩
  · rw [code_zero]; decide
  · rw [code_single]; exact colCode_mem_yTwo i
  · rw [code_add, code_single, code_single]; exact colCode_pair_mem_yTwo i j

theorem code_mem_tree {u : Fin 31 → F2} (hu : hammingNorm u ≤ 2) :
    yTwoTree.mem (code u) = true := by
  rcases eq_of_hammingNorm_le_two hu with rfl | ⟨i, rfl⟩ | ⟨i, j, -, rfl⟩
  · rw [code_zero]; decide
  · rw [code_single]; exact colCode_mem_tree i
  · rw [code_add, code_single, code_single]; exact colCode_pair_mem_tree i j

/-! ### The finite conditions -/

/-- The masks of the search: the checks whose qubits all come before the qubit. -/
def searchMasks : Fin 31 → ℕ :=
  ![0, 0, 0, 0, 1, 0, 0, 0, 64, 0, 2, 0, 4, 0, 128, 0, 256, 0, 0, 0, 8, 0, 16, 0, 32, 0, 4096, 512,
    8192, 1024, 16384]

/-- The qubits of the search: masks and codes. -/
def searchList : List (ℕ × ℕ) :=
  [(0, 32769), (0, 32833), (0, 33025), (0, 33089), (1, 32898), (0, 33026), (0, 33092), (0, 32836),
    (64, 33410), (0, 33538), (2, 34052), (0, 33796), (4, 32904), (0, 33416), (128, 33552),
    (0, 34064), (256, 33824), (0, 34848), (0, 36872), (0, 37384), (8, 41488), (0, 42000),
    (16, 50208), (0, 51232), (32, 36864), (0, 37376), (4096, 41472), (512, 41984), (8192, 50176),
    (1024, 51200), (16384, 34816)]

theorem searchList_eq :
    searchList = List.ofFn fun i => (searchMasks i, code (Pi.single i 1)) := by
  simp only [code_single]
  decide +kernel

theorem searchList_valid : SyndromeSearch.Valid searchList = true := by decide +kernel

-- The kernel runs the search over the parts of weight at most six.
theorem search_6 : SyndromeSearch.search searchList 0 6 [32768] = true := by
  rw [← SyndromeSearch.searchOne_eq]
  decide +kernel

/-- **No part of weight at most six has the code of the logical operator**, by the search
`SyndromeSearch.search`. -/
theorem nil_lowW : LowW code 6 32768 := fun u hu h =>
  SyndromeSearch.code_notMem_of_search code_add searchList_eq searchList_valid search_6 u hu
    (List.mem_singleton.2 h)

theorem one_one_cross : crossCheck yTwoTree 32768 yTwo oneCodes = true := by
  simp only [crossCheck, List.all_eq_true, Bool.not_eq_true', NatTree.memR_eq]
  exact mem_false_of_xorCheck (W := 16) yTwoTree_toList (by decide +kernel)

theorem one_one_check :
    ∀ d ∈ oneCodes, ∀ a ∈ yTwo, yTwoTree.mem (a ^^^ (d ^^^ 32768)) = false :=
  fun d hd a ha => by
    rw [← Nat.xor_assoc]
    exact mem_false_of_crossCheck one_one_cross a ha d hd

theorem one_two_check :
    ∀ d ∈ twoCodes, ∀ a ∈ yOne, yTwoTree.mem (a ^^^ (d ^^^ 32768)) = false := by
  intro d hd a ha
  rw [← Nat.xor_assoc, Nat.xor_comm a d]
  exact mem_false_of_xorCheck (W := 16) yTwoTree_toList (by decide +kernel) d hd a ha

theorem one_check : ∀ d ∈ faceCodes, yTwoTree.mem (d ^^^ 32768) = false := by
  have h := notMem_of_bitCheck
    (show bitCheck 32768 faceCodes [0] (bitsOf yTwo) = true by decide +kernel)
  intro d hd
  have := h d hd 0 (List.mem_singleton_self 0)
  rw [Nat.xor_zero] at this
  exact mem_false_of_notMem yTwoTree_toList this

theorem two_one_one_check :
    ∀ a ∈ oneCodes, ∀ b ∈ oneCodes, yTwoTree.mem (a ^^^ b ^^^ 32768) = false :=
  mem_false_of_bitCheck yTwoTree_toList (by decide +kernel)

theorem two_one_two_check :
    ∀ a ∈ oneCodes, ∀ b ∈ twoCodes, a ^^^ b ^^^ 32768 ∉ yOne := fun a ha b hb => by
  rw [Nat.xor_comm a b]
  exact notMem_of_xorCheck (W := 16) (by decide +kernel) b hb a ha

theorem two_one_check : ∀ a ∈ oneCodes, ∀ b ∈ faceCodes, a ^^^ b ≠ 32768 :=
  ne_of_bitCheck (by decide +kernel)

theorem two_two_check : ∀ a ∈ twoCodes, ∀ b ∈ twoCodes, a ^^^ b ≠ 32768 :=
  ne_of_bitCheck (by decide +kernel)

theorem oneTree_complete : ∀ c ∈ oneCodes, oneTree.mem c = true := by decide +kernel

private theorem oneTree_toList : oneTree.toList = oneCodes := by decide +kernel

theorem three_tree :
    ∀ a ∈ oneCodes, ∀ b ∈ oneCodes, oneTree.mem (a ^^^ b ^^^ 32768) = false :=
  mem_false_of_bitCheck oneTree_toList (by decide +kernel)

theorem three_check :
    ∀ a ∈ oneCodes, ∀ b ∈ oneCodes, ∀ c ∈ oneCodes, a ^^^ b ^^^ c ≠ 32768 := by
  intro a ha b hb c hc h
  have := oneTree_complete c hc
  rw [eq_xor_of_xor_eq h, three_tree a ha b hb] at this
  exact Bool.false_ne_true this

theorem codeConditions : CodeConditionsThreeW code 32768 faceCodes oneCodes twoCodes where
  nil := nil_lowW
  one_one d hd := lowW_four code_add (fun _ => code_mem_yTwo) (fun _ => code_mem_tree)
    (one_one_check d hd)
  one_two d hd := lowW_three code_add (fun _ => code_mem_yOne) (fun _ => code_mem_tree)
    (one_two_check d hd)
  one d hd := lowW_two (fun _ => code_mem_tree) (one_check d hd)
  two_one_one a ha b hb := lowW_two (fun _ => code_mem_tree) (two_one_one_check a ha b hb)
  two_one_two a ha b hb _ hu heq :=
    two_one_two_check a ha b hb (heq ▸ code_mem_yOne hu)
  two_one := two_one_check
  two_two := two_two_check
  three := three_check

end Tri31Flag

end PauliFrame
