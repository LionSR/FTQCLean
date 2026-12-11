/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TwoBlockShift
import FTQCLean.Stabilizer.BB90.Chunk0
import FTQCLean.Stabilizer.BB90.Chunk1
import FTQCLean.Stabilizer.BB90.Chunk2
import FTQCLean.Stabilizer.BB90.Chunk3
import FTQCLean.Stabilizer.BB90.Chunk4
import FTQCLean.Stabilizer.BB90.Chunk5
import FTQCLean.Stabilizer.BB90.Chunk6
import FTQCLean.Stabilizer.BB90.Chunk7
import FTQCLean.Stabilizer.BB90.Chunk8
import FTQCLean.Stabilizer.BB90.Chunk9
import FTQCLean.Stabilizer.BB90.Chunk10
import FTQCLean.Stabilizer.BB90.Chunk11
import FTQCLean.Stabilizer.BB90.Chunk12
import FTQCLean.Stabilizer.BB90.Chunk13
import FTQCLean.Stabilizer.BB90.Chunk14
import FTQCLean.Stabilizer.BB90.Chunk15
import FTQCLean.Stabilizer.BB90.Chunk16
import FTQCLean.Stabilizer.BB90.Chunk17
import FTQCLean.Stabilizer.BB90.Chunk18
import FTQCLean.Stabilizer.BB90.Chunk19
import FTQCLean.Stabilizer.BB90.Chunk20
import FTQCLean.Stabilizer.BB90.Chunk21

/-!
# The `[[90, 8, 10]]` bivariate bicycle code

The bivariate bicycle code with `ℓ = 15`, `m = 3`, `A = x⁹ + y + y²` and `B = 1 + x² + x⁷`
(Bravyi et al., Nature 2024, Table 1) is certified with all its parameters: `90` qubits, `8`
logical qubits and distance `10`, with checks of weight `6`.

The lower bound on the distance uses the translations of the group, which preserve the code
(`FTQCLean.Stabilizer.TwoBlockShift`): an `X`-logical operator outside the stabilizer can be
translated to contain a qubit of the origin, and then the search `SyndromeSearch.searchG` from the
two qubits of the origin shows that every vector of the kernel of the `Z`-checks with such a qubit
and weight at most nine is one of the six `X`-checks through the origin. The search tracks the
vector itself next to its syndrome, cuts a branch when a check all of whose qubits are decided is
flipped or when more checks are flipped than the remaining qubits can restore, and visits 6.3
million nodes, checked in chunks in `FTQCLean.Stabilizer.BB90.Chunk0` and the following files.

## Main statements

* `BB90.numLogical`: the code encodes `8` logical qubits.
* `BB90.xDistGE`: every `X`-logical operator outside the stabilizer has weight at least `10`.
* `BB90.distance`: the code has distance `10`, which certifies `[[90, 8, 10]]`.

Source: S. Bravyi, A. W. Cross, J. M. Gambetta, D. Maslov, P. Rall, and T. J. Yoder,
*High-threshold and low-overhead fault-tolerant quantum memory*, Nature 627, 778–782 (2024),
arXiv:2308.07915v2, Table 1.
-/

open Matrix

namespace BB90

/-- The `[[90, 8, 10]]` bivariate bicycle code. -/
def css : CSSCode ((ZMod 15 × ZMod 3) ⊕ (ZMod 15 × ZMod 3)) :=
  CSSCode.bivariateBicycle 15 3 A B

/-- The code has `90` physical qubits. -/
theorem card_qubits :
    Fintype.card ((ZMod 15 × ZMod 3) ⊕ (ZMod 15 × ZMod 3)) = 90 := by
  simp

/-- Every `X`-check has weight `6`. -/
theorem checkWeight_X (g : ZMod 15 × ZMod 3) :
    hammingNorm ((bbHX 15 3 A B).row g) = 6 := by
  rw [hammingNorm_row_bbHX]
  decide

/-- Every `Z`-check has weight `6`. -/
theorem checkWeight_Z (g : ZMod 15 × ZMod 3) :
    hammingNorm ((bbHZ 15 3 A B).row g) = 6 := by
  rw [hammingNorm_row_bbHZ]
  decide

/-! ### The number of logical qubits -/

private def kMask : Fin 4 → ℕ :=
  ![0x1b0d86c361b, 0x2d168b45a2d, 0xc361b0d86c3, 0x145a2d168b45]

private def piv : Fin 4 → Fin 45 :=
  ![40, 41, 43, 44]

private def selList : List (Fin 45 ⊕ Fin 45) :=
  [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 7,
    Sum.inl 8, Sum.inl 9, Sum.inl 10, Sum.inl 11, Sum.inl 12, Sum.inl 13, Sum.inl 14, Sum.inl 15,
    Sum.inl 16, Sum.inl 17, Sum.inl 18, Sum.inl 19, Sum.inl 20, Sum.inl 21, Sum.inl 22,
    Sum.inl 23, Sum.inl 24, Sum.inl 25, Sum.inl 26, Sum.inl 27, Sum.inl 28, Sum.inl 29,
    Sum.inl 30, Sum.inl 31, Sum.inl 32, Sum.inl 33, Sum.inl 34, Sum.inl 35, Sum.inl 36,
    Sum.inl 39, Sum.inl 42, Sum.inr 0, Sum.inr 1]

private def sel : Fin 41 → Fin 45 ⊕ Fin 45 :=
  fun i => selList.get ⟨i.val, by
    have hlen : selList.length = 41 := by decide
    omega⟩

private def rMaskArr : List ℕ :=
  [0x8006e001c0, 0x100020001c0, 0x1803ce00000, 0x1c0c00030, 0x1c0400028, 0x1c0800018, 0xe06000180,
    0xe02000140, 0xe040000c0, 0x903ef801c6, 0x110221807c6, 0x1902cf80a06, 0x2000000000,
    0x20c0803018, 0x2140405028, 0x4000000000, 0x46040180c0, 0x4a02028140, 0x803ee001c1,
    0x1003a0001c2, 0x18004e00004, 0xc00038, 0x400038, 0x800038, 0x60001c0, 0x20001c0, 0x40001c0,
    0x800ee00fc0, 0x10012000fc0, 0x1801ce00e00, 0x180c07030, 0x140407028, 0xc0807018, 0xc06038180,
    0xa02038140, 0x6040380c0, 0x803ee401c6, 0x1003a0801c5, 0x18004f00003, 0xe00000, 0x0, 0x0,
    0x7000000, 0x0, 0x0]

private def rMask : Fin 45 → ℕ :=
  fun u => rMaskArr.get ⟨u.val, by
    have hlen : rMaskArr.length = 45 := by decide
    omega⟩

/-- `ker A ∩ ker B` has dimension `4`. -/
theorem finrank_ker_inf :
    Module.finrank F2
      ↥(LinearCode.ofCheck (circMatrix (bbPoly 15 3 A)) ⊓
        LinearCode.ofCheck (circMatrix (bbPoly 15 3 B))) = 4 := by
  exact finrank_inf_ofCheck_triple_eq_of_bitmasks (gridEquiv 15 3) (by omega : 41 + 4 = 45)
    (a₀ := (9, 0)) (a₁ := (0, 1)) (a₂ := (0, 2))
    (b₀ := (0, 0)) (b₁ := (2, 0)) (b₂ := (7, 0))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    kMask piv sel rMask (by decide) (by decide) (by decide) (by decide)

/-- **The code encodes `8` logical qubits** (Bravyi et al., Table 1). -/
theorem numLogical : css.toStabCode.numLogical = 8 := by
  rw [css, CSSCode.numLogical_bivariateBicycle, finrank_ker_inf]

/-! ### The search -/

/-- The search from qubit `0`, from the chunks of the states at the leaves of the splitting. -/
theorem search0 : SyndromeSearch.searchG 3 synMask bad (searchList.drop 1) (colCode 0) 8 =
    true :=
  SyndromeSearch.searchG_of_expandS (L₀ := searchList) (i := 1) (o := oracle0) rfl
    fun x hx => SyndromeSearch.forall_mem_of_chunks
      (P := fun x =>
        SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true)
      (F := frontier0) (a := 0)
      (bs := [9, 15, 22, 26, 31, 36, 39, 52, 56, 64, 68, 77, 81, 85, 88, 90, 102, 107, 109, 117,
        120, 127, 134, 140, 148, 154, 159, 168, 173, 178, 182, 191, 199, 204, 213, 217, 228, 232,
        234, 237, 244, 249, 255, 264, 266, 269, 273, 284, 288, 293, 306, 316, 323, 333, 347, 359,
        370, 377, 383, 387, 391, 399, 409, 417, 426, 432, 442, 454, 461, 464, 470, 475, 481, 489,
        495, 500, 510, 522, 527, 532, 538, 545, 552, 558, 561, 571, 576, 582, 590, 593, 596, 604,
        614, 622, 627, 636, 642, 646, 652, 655, 665, 672, 676, 683, 695, 700, 704, 711, 718, 727,
        734, 743, 751, 761, 769, 777, 782, 795, 803, 813, 820, 826, 829, 837, 844, 850, 854, 866,
        876, 883, 885, 887, 891, 901, 915, 921, 926, 929, 936, 943, 949, 956, 960, 971, 976, 982,
        989, 992, 995, 997, 1003, 1012, 1018, 1021, 1024, 1029, 1035, 1048, 1058, 1064, 1081])
      ⟨chunk0_0, chunk0_1, chunk0_2, chunk0_3, chunk0_4, chunk0_5, chunk0_6, chunk0_7, chunk0_8,
        chunk0_9, chunk0_10, chunk0_11, chunk0_12, chunk0_13, chunk0_14, chunk0_15, chunk0_16,
        chunk0_17, chunk0_18, chunk0_19, chunk0_20, chunk0_21, chunk0_22, chunk0_23, chunk0_24,
        chunk0_25, chunk0_26, chunk0_27, chunk0_28, chunk0_29, chunk0_30, chunk0_31, chunk0_32,
        chunk0_33, chunk0_34, chunk0_35, chunk0_36, chunk0_37, chunk0_38, chunk0_39, chunk0_40,
        chunk0_41, chunk0_42, chunk0_43, chunk0_44, chunk0_45, chunk0_46, chunk0_47, chunk0_48,
        chunk0_49, chunk0_50, chunk0_51, chunk0_52, chunk0_53, chunk0_54, chunk0_55, chunk0_56,
        chunk0_57, chunk0_58, chunk0_59, chunk0_60, chunk0_61, chunk0_62, chunk0_63, chunk0_64,
        chunk0_65, chunk0_66, chunk0_67, chunk0_68, chunk0_69, chunk0_70, chunk0_71, chunk0_72,
        chunk0_73, chunk0_74, chunk0_75, chunk0_76, chunk0_77, chunk0_78, chunk0_79, chunk0_80,
        chunk0_81, chunk0_82, chunk0_83, chunk0_84, chunk0_85, chunk0_86, chunk0_87, chunk0_88,
        chunk0_89, chunk0_90, chunk0_91, chunk0_92, chunk0_93, chunk0_94, chunk0_95, chunk0_96,
        chunk0_97, chunk0_98, chunk0_99, chunk0_100, chunk0_101, chunk0_102, chunk0_103,
        chunk0_104, chunk0_105, chunk0_106, chunk0_107, chunk0_108, chunk0_109, chunk0_110,
        chunk0_111, chunk0_112, chunk0_113, chunk0_114, chunk0_115, chunk0_116, chunk0_117,
        chunk0_118, chunk0_119, chunk0_120, chunk0_121, chunk0_122, chunk0_123, chunk0_124,
        chunk0_125, chunk0_126, chunk0_127, chunk0_128, chunk0_129, chunk0_130, chunk0_131,
        chunk0_132, chunk0_133, chunk0_134, chunk0_135, chunk0_136, chunk0_137, chunk0_138,
        chunk0_139, chunk0_140, chunk0_141, chunk0_142, chunk0_143, chunk0_144, chunk0_145,
        chunk0_146, chunk0_147, chunk0_148, chunk0_149, chunk0_150, chunk0_151, chunk0_152,
        chunk0_153, chunk0_154, chunk0_155, chunk0_156, chunk0_157, chunk0_158, chunk0_159,
        chunk0_160, frontier0_drop⟩ x hx

/-- The search from qubit `1`, from the chunks of the states at the leaves of the splitting. -/
theorem search1 : SyndromeSearch.searchG 3 synMask bad (searchList.drop 2) (colCode 1) 8 =
    true :=
  SyndromeSearch.searchG_of_expandS (L₀ := searchList) (i := 2) (o := oracle1) rfl
    fun x hx => SyndromeSearch.forall_mem_of_chunks
      (P := fun x =>
        SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true)
      (F := frontier1) (a := 0)
      (bs := [5, 8, 14, 16, 23, 33, 37, 41, 51, 59, 65, 74, 83, 91, 97, 110, 116, 123, 129, 138,
        144, 151, 154, 162, 165, 171, 178, 187, 195, 199, 208, 218, 222, 228, 231, 234, 242, 247,
        259, 263, 268, 273, 281, 285, 293, 297, 307, 314, 319, 328, 336, 338, 348, 352, 355, 358,
        366, 373, 378, 385, 389, 400, 408, 413, 422, 427, 433, 439, 443, 445, 451, 456, 462, 471,
        476, 489, 498, 507, 519, 531, 542, 550, 560, 567, 572, 581, 588, 590, 597, 610, 619, 627,
        630, 636, 640, 647, 654, 659, 669, 673, 677, 685, 693, 695, 697, 704, 715, 723, 725, 731,
        735, 740, 743, 747, 753, 755, 760, 768, 773, 780, 789, 792, 796, 802, 806, 819, 828, 836,
        841, 850, 858, 867, 870, 875, 880, 887, 890, 896, 900, 906, 915, 920, 923, 930, 934, 943,
        945, 953, 963, 969, 972, 980, 986, 993, 997, 1004, 1011, 1018, 1027, 1030, 1036, 1049,
        1052, 1063, 1072, 1083, 1088, 1098])
      ⟨chunk1_0, chunk1_1, chunk1_2, chunk1_3, chunk1_4, chunk1_5, chunk1_6, chunk1_7, chunk1_8,
        chunk1_9, chunk1_10, chunk1_11, chunk1_12, chunk1_13, chunk1_14, chunk1_15, chunk1_16,
        chunk1_17, chunk1_18, chunk1_19, chunk1_20, chunk1_21, chunk1_22, chunk1_23, chunk1_24,
        chunk1_25, chunk1_26, chunk1_27, chunk1_28, chunk1_29, chunk1_30, chunk1_31, chunk1_32,
        chunk1_33, chunk1_34, chunk1_35, chunk1_36, chunk1_37, chunk1_38, chunk1_39, chunk1_40,
        chunk1_41, chunk1_42, chunk1_43, chunk1_44, chunk1_45, chunk1_46, chunk1_47, chunk1_48,
        chunk1_49, chunk1_50, chunk1_51, chunk1_52, chunk1_53, chunk1_54, chunk1_55, chunk1_56,
        chunk1_57, chunk1_58, chunk1_59, chunk1_60, chunk1_61, chunk1_62, chunk1_63, chunk1_64,
        chunk1_65, chunk1_66, chunk1_67, chunk1_68, chunk1_69, chunk1_70, chunk1_71, chunk1_72,
        chunk1_73, chunk1_74, chunk1_75, chunk1_76, chunk1_77, chunk1_78, chunk1_79, chunk1_80,
        chunk1_81, chunk1_82, chunk1_83, chunk1_84, chunk1_85, chunk1_86, chunk1_87, chunk1_88,
        chunk1_89, chunk1_90, chunk1_91, chunk1_92, chunk1_93, chunk1_94, chunk1_95, chunk1_96,
        chunk1_97, chunk1_98, chunk1_99, chunk1_100, chunk1_101, chunk1_102, chunk1_103,
        chunk1_104, chunk1_105, chunk1_106, chunk1_107, chunk1_108, chunk1_109, chunk1_110,
        chunk1_111, chunk1_112, chunk1_113, chunk1_114, chunk1_115, chunk1_116, chunk1_117,
        chunk1_118, chunk1_119, chunk1_120, chunk1_121, chunk1_122, chunk1_123, chunk1_124,
        chunk1_125, chunk1_126, chunk1_127, chunk1_128, chunk1_129, chunk1_130, chunk1_131,
        chunk1_132, chunk1_133, chunk1_134, chunk1_135, chunk1_136, chunk1_137, chunk1_138,
        chunk1_139, chunk1_140, chunk1_141, chunk1_142, chunk1_143, chunk1_144, chunk1_145,
        chunk1_146, chunk1_147, chunk1_148, chunk1_149, chunk1_150, chunk1_151, chunk1_152,
        chunk1_153, chunk1_154, chunk1_155, chunk1_156, chunk1_157, chunk1_158, chunk1_159,
        chunk1_160, chunk1_161, chunk1_162, chunk1_163, chunk1_164, chunk1_165, chunk1_166,
        chunk1_167, frontier1_drop⟩ x hx


/-! ### The code of a vector -/

theorem testBit_code (x : Fin 90 → F2) (j : ℕ) :
    (code x).testBit j = if h : j < 135 then decide ((kFin *ᵥ x) ⟨j, h⟩ = 1) else false :=
  SyndromePacking.testBit_bitmask_sum _ j

/-- A vector of the kernel of the `Z`-checks has no bit of the syndrome. -/
theorem code_and_synMask {v : (ZMod 15 × ZMod 3) ⊕ (ZMod 15 × ZMod 3) → F2}
    (hv : v ∈ css.C_Z.dual) : code (v ∘ qubitEquiv.symm) &&& synMask = 0 := by
  rw [css, CSSCode.bivariateBicycle, CSSCode.abelianTwoBlock, CSSCode.ofCommuting,
    CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hv
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, show synMask = 2 ^ 45 - 1 from rfl, Nat.testBit_two_pow_sub_one,
    Nat.zero_testBit, testBit_code]
  by_cases hj : j < 45
  · have hrow : (kFin *ᵥ (v ∘ qubitEquiv.symm)) ⟨j, by omega⟩ = 0 := by
      have h0 := congrFun hv ((gridEquiv 15 3).symm ⟨j, hj⟩)
      rw [Pi.zero_apply] at h0
      rw [← h0]
      simp only [kFin, Matrix.mulVec, dotProduct, Matrix.of_apply, hj, dite_true,
        Function.comp_apply]
      exact Fintype.sum_equiv qubitEquiv.symm _ _ fun _ => rfl
    rw [dite_eq_left_of_eq_true (eq_true (by omega)), hrow]
    simp
  · simp [hj]

/-- The bits of the code above the syndrome are the vector. -/
theorem testBit_code_shiftRight (x : Fin 90 → F2) (q : Fin 90) :
    (code x >>> 45).testBit q.val = decide (x q = 1) := by
  have hrow : (kFin *ᵥ x) ⟨45 + q.val, by omega⟩ = x q := by
    simp only [kFin, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single q]
    · have h2 : 45 + q.val = q.val + 45 := by omega
      simp [h2]
    · intro q' _ hq'
      have h1 : ¬ (45 + q.val < 45) := by omega
      have h2 : ¬ (45 + q.val = q'.val + 45) := fun h => hq' (Fin.ext (by omega))
      simp [h1, h2]
    · simp
  rw [Nat.testBit_shiftRight, testBit_code, dite_eq_left_of_eq_true (eq_true (by omega)), hrow]

/-- The `X`-checks through the origin are stabilizers. -/
theorem allowed_mem : ∀ a ∈ allowed,
    (fun p => if a.testBit (qubitEquiv p) then (1 : F2) else 0) ∈ css.C_X := by
  have hrow : ∀ h, (bbHX 15 3 A B).row h ∈ css.C_X := fun h =>
    LinearCode.mem_ofGenerator.2 ⟨Pi.single h 1, Matrix.single_one_vecMul h _⟩
  intro a ha
  simp only [allowed, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · convert hrow (9, 0) using 1
    funext p
    revert p
    decide +kernel
  · convert hrow (0, 1) using 1
    funext p
    revert p
    decide +kernel
  · convert hrow (0, 2) using 1
    funext p
    revert p
    decide +kernel
  · convert hrow (0, 0) using 1
    funext p
    revert p
    decide +kernel
  · convert hrow (2, 0) using 1
    funext p
    revert p
    decide +kernel
  · convert hrow (7, 0) using 1
    funext p
    revert p
    decide +kernel

/-- **Every `X`-logical operator outside the stabilizer has weight at least `10`.** -/
theorem xDistGE : css.XDistGE 10 := by
  intro u hu hw
  by_contra hX
  have hne : ∃ q, u q ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hX (by rw [show u = 0 from funext h]; exact zero_mem _)
  obtain ⟨q, hq⟩ := hne
  obtain ⟨g, hg⟩ : ∃ g : ZMod 15 × ZMod 3,
      u (twoBlockShift g (Sum.inl 0)) ≠ 0 ∨ u (twoBlockShift g (Sum.inr 0)) ≠ 0 := by
    rcases q with g | g
    · exact ⟨g, Or.inl (by simpa [twoBlockShift] using hq)⟩
    · exact ⟨g, Or.inr (by simpa [twoBlockShift] using hq)⟩
  set v := u ∘ twoBlockShift g with hvdef
  have hv : v ∈ css.C_Z.dual := CSSCode.abelianTwoBlock_dual_C_Z_shift _ _ g hu
  have hvX : v ∉ css.C_X := fun h => hX (CSSCode.abelianTwoBlock_C_X_of_shift _ _ g h)
  set x := v ∘ qubitEquiv.symm with hxdef
  have hq0 : qubitEquiv.symm 0 = Sum.inl 0 := by
    rw [Equiv.symm_apply_eq]
    decide +kernel
  have hq1 : qubitEquiv.symm 1 = Sum.inr 0 := by
    rw [Equiv.symm_apply_eq]
    decide +kernel
  have h01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    simp only [hxdef, hvdef, Function.comp_apply, hq0, hq1]
    exact hg
  have hF0 := code_and_synMask hv
  have hbad : bad (code x) = true := by
    rw [bad, hF0, Bool.and_eq_true]
    refine ⟨rfl, ?_⟩
    rw [Bool.not_eq_true']
    by_contra hc
    rw [Bool.not_eq_false, List.contains_iff_mem] at hc
    have hvx : v = fun p => if (code x >>> 45).testBit (qubitEquiv p) then (1 : F2) else 0 := by
      funext p
      rw [testBit_code_shiftRight]
      simp only [hxdef, Function.comp_apply, Equiv.symm_apply_apply]
      rcases F2.eq_zero_or_eq_one (v p) with h | h <;> simp [h]
    exact hvX (hvx ▸ allowed_mem _ hc)
  have hs0 : SyndromeSearch.searchG 3 synMask bad (searchList.drop 1) (code (Pi.single 0 1)) 8 =
      true := by
    rw [code_single]
    exact search0
  have hs1 : SyndromeSearch.searchG 3 synMask bad (searchList.drop 2) (code (Pi.single 1 1)) 8 =
      true := by
    rw [code_single]
    exact search1
  have hlt := SyndromeSearch.lt_hammingNorm_of_searchG code_add searchList_eq
    (by decide : synMask < 2 ^ 45) searchList_valid searchList_bound hs0 hs1 x h01 hbad hF0
  rw [hxdef, hammingNorm_comp_equiv, hvdef, hammingNorm_comp_equiv] at hlt
  omega

/-! ### A logical operator of weight `10` -/

/-- A weight-`10` `X`-logical operator. -/
def logicalX : (ZMod 15 × ZMod 3) ⊕ (ZMod 15 × ZMod 3) → F2 :=
  Sum.elim (finsetIndicator {(0, 0), (0, 1), (2, 0), (2, 1)})
    (finsetIndicator {(2, 0), (2, 1), (4, 0), (4, 1), (13, 0), (13, 1)})

/-- A `Z`-logical operator anticommuting with `logicalX`. -/
def logicalZ : (ZMod 15 × ZMod 3) ⊕ (ZMod 15 × ZMod 3) → F2 :=
  Sum.elim (finsetIndicator
    {(0, 0), (0, 2), (3, 0), (3, 2), (6, 0), (6, 2), (9, 0), (9, 2), (12, 0), (12, 2)}) 0

/-- **The `X`-distance is `10`.** -/
theorem xDistance : css.xDistance = 10 := by
  refine le_antisymm ?_ (CSSCode.le_xDistance_iff.2 xDistGE)
  have hle := CSSCode.xDistance_le_of_anticomm (bbHX_mul_bbHZ_transpose 15 3 A B)
    (x := logicalX) (z := logicalZ) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hwt : hammingNorm logicalX = 10 := by decide +kernel
  rw [hwt] at hle
  exact hle

/-- The `Z`-distance is `10`. -/
theorem zDistance : css.zDistance = 10 := by
  rw [css, ← CSSCode.xDistance_eq_zDistance_bivariateBicycle 15 3 A B]
  exact xDistance

/-- **The distance is `10`**, which certifies `[[90, 8, 10]]`. -/
theorem distance : css.toStabCode.distance = 10 := by
  rw [css, CSSCode.distance_bivariateBicycle 15 3 A B]
  exact xDistance

end BB90
