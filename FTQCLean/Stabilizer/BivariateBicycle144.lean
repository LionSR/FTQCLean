/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TwoBlockShift
import FTQCLean.Stabilizer.BB144.Chunk0
import FTQCLean.Stabilizer.BB144.Chunk1
import FTQCLean.Stabilizer.BB144.Chunk2
import FTQCLean.Stabilizer.BB144.Chunk3
import FTQCLean.Stabilizer.BB144.Chunk4
import FTQCLean.Stabilizer.BB144.Chunk5
import FTQCLean.Stabilizer.BB144.Chunk6
import FTQCLean.Stabilizer.BB144.Chunk7
import FTQCLean.Stabilizer.BB144.Chunk8
import FTQCLean.Stabilizer.BB144.Chunk9
import FTQCLean.Stabilizer.BB144.Chunk10
import FTQCLean.Stabilizer.BB144.Chunk11
import FTQCLean.Stabilizer.BB144.Chunk12
import FTQCLean.Stabilizer.BB144.Chunk13
import FTQCLean.Stabilizer.BB144.Chunk14
import FTQCLean.Stabilizer.BB144.Chunk15
import FTQCLean.Stabilizer.BB144.Chunk16
import FTQCLean.Stabilizer.BB144.Chunk17
import FTQCLean.Stabilizer.BB144.Chunk18
import FTQCLean.Stabilizer.BB144.Chunk19
import FTQCLean.Stabilizer.BB144.Chunk20
import FTQCLean.Stabilizer.BB144.Chunk21
import FTQCLean.Stabilizer.BB144.Chunk22
import FTQCLean.Stabilizer.BB144.Chunk23
import FTQCLean.Stabilizer.BB144.Chunk24
import FTQCLean.Stabilizer.BB144.Chunk25
import FTQCLean.Stabilizer.BB144.Chunk26
import FTQCLean.Stabilizer.BB144.Chunk27
import FTQCLean.Stabilizer.BB144.Chunk28
import FTQCLean.Stabilizer.BB144.Chunk29
import FTQCLean.Stabilizer.BB144.Chunk30
import FTQCLean.Stabilizer.BB144.Chunk31
import FTQCLean.Stabilizer.BB144.Chunk32
import FTQCLean.Stabilizer.BB144.Chunk33
import FTQCLean.Stabilizer.BB144.Chunk34
import FTQCLean.Stabilizer.BB144.Chunk35
import FTQCLean.Stabilizer.BB144.Chunk36
import FTQCLean.Stabilizer.BB144.Chunk37
import FTQCLean.Stabilizer.BB144.Chunk38
import FTQCLean.Stabilizer.BB144.Chunk39
import FTQCLean.Stabilizer.BB144.Chunk40
import FTQCLean.Stabilizer.BB144.Chunk41
import FTQCLean.Stabilizer.BB144.Chunk42
import FTQCLean.Stabilizer.BB144.Chunk43
import FTQCLean.Stabilizer.BB144.Chunk44
import FTQCLean.Stabilizer.BB144.Chunk45
import FTQCLean.Stabilizer.BB144.Chunk46
import FTQCLean.Stabilizer.BB144.Chunk47
import FTQCLean.Stabilizer.BB144.Chunk48
import FTQCLean.Stabilizer.BB144.Chunk49
import FTQCLean.Stabilizer.BB144.Chunk50
import FTQCLean.Stabilizer.BB144.Chunk51
import FTQCLean.Stabilizer.BB144.Chunk52
import FTQCLean.Stabilizer.BB144.Chunk53
import FTQCLean.Stabilizer.BB144.Chunk54
import FTQCLean.Stabilizer.BB144.Chunk55
import FTQCLean.Stabilizer.BB144.Chunk56
import FTQCLean.Stabilizer.BB144.Chunk57
import FTQCLean.Stabilizer.BB144.Chunk58
import FTQCLean.Stabilizer.BB144.Chunk59
import FTQCLean.Stabilizer.BB144.Chunk60
import FTQCLean.Stabilizer.BB144.Chunk61
import FTQCLean.Stabilizer.BB144.Chunk62
import FTQCLean.Stabilizer.BB144.Chunk63
import FTQCLean.Stabilizer.BB144.Chunk64
import FTQCLean.Stabilizer.BB144.Chunk65
import FTQCLean.Stabilizer.BB144.Chunk66
import FTQCLean.Stabilizer.BB144.Chunk67
import FTQCLean.Stabilizer.BB144.Chunk68
import FTQCLean.Stabilizer.BB144.Chunk69
import FTQCLean.Stabilizer.BB144.Chunk70

/-!
# The gross code `[[144, 12, 12]]`

The gross code is the bivariate bicycle code with `ℓ = 12`, `m = 6`, `A = x³ + y + y²` and
`B = y³ + x + x²` (Bravyi et al., Nature 2024, Table 1). It is certified with all its
parameters: `144` qubits, `12` logical qubits and distance `12`, with checks of weight `6`.

The lower bound on the distance uses the translations of the group, which preserve the code
(`FTQCLean.Stabilizer.TwoBlockShift`): an `X`-logical operator outside the stabilizer can be
translated to contain a qubit of the origin, and then the search `SyndromeSearch.searchG` from the
two qubits of the origin shows that every vector of the kernel of the `Z`-checks with such a qubit
and weight at most eleven is a stabilizer: one of the six `X`-checks through the origin or one of
fifty-eight sums of two `X`-checks, of weight ten. The search tracks the vector itself next to its
syndrome, cuts a branch when a check all of whose qubits are decided is flipped or when more
checks are flipped than the remaining qubits can restore, and visits 16.5 million nodes, checked
in chunks in `FTQCLean.Stabilizer.BB144.Chunk0` and the following files.

## Main statements

* `BB144.numLogical`: the code encodes `12` logical qubits.
* `BB144.xDistGE`: every `X`-logical operator outside the stabilizer has weight at least `12`.
* `BB144.distance`: the code has distance `12`, which certifies `[[144, 12, 12]]`.

Source: S. Bravyi, A. W. Cross, J. M. Gambetta, D. Maslov, P. Rall, and T. J. Yoder,
*High-threshold and low-overhead fault-tolerant quantum memory*, Nature 627, 778–782 (2024),
arXiv:2308.07915v2, Table 1.
-/

open Matrix

namespace BB144

/-- The gross code `[[144, 12, 12]]`. -/
def css : CSSCode ((ZMod 12 × ZMod 6) ⊕ (ZMod 12 × ZMod 6)) :=
  CSSCode.bivariateBicycle 12 6 A B

/-- The code has `144` physical qubits. -/
theorem card_qubits :
    Fintype.card ((ZMod 12 × ZMod 6) ⊕ (ZMod 12 × ZMod 6)) = 144 := by
  simp

/-- Every `X`-check has weight `6`. -/
theorem checkWeight_X (g : ZMod 12 × ZMod 6) :
    hammingNorm ((bbHX 12 6 A B).row g) = 6 := by
  rw [hammingNorm_row_bbHX]
  decide

/-- Every `Z`-check has weight `6`. -/
theorem checkWeight_Z (g : ZMod 12 × ZMod 6) :
    hammingNorm ((bbHZ 12 6 A B).row g) = 6 := by
  rw [hammingNorm_row_bbHZ]
  decide

/-! ### The number of logical qubits -/

private def kMask : Fin 6 → ℕ :=
  ![0x1b6c06db01b6c06db, 0x2db40b6d02db40b6d, 0x14f9de89114f9de891, 0x28553c7b928553c7b9,
    0x4453e77a24453e77a2, 0x88a78ff0588a78ff05]

private def piv : Fin 6 → Fin 72 :=
  ![64, 65, 68, 69, 70, 71]

private def selList : List (Fin 72 ⊕ Fin 72) :=
  [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 7,
    Sum.inl 8, Sum.inl 9, Sum.inl 10, Sum.inl 11, Sum.inl 12, Sum.inl 13, Sum.inl 14, Sum.inl 15,
    Sum.inl 16, Sum.inl 17, Sum.inl 18, Sum.inl 19, Sum.inl 20, Sum.inl 21, Sum.inl 22,
    Sum.inl 23, Sum.inl 24, Sum.inl 25, Sum.inl 26, Sum.inl 27, Sum.inl 28, Sum.inl 29,
    Sum.inl 30, Sum.inl 31, Sum.inl 32, Sum.inl 33, Sum.inl 34, Sum.inl 35, Sum.inl 36,
    Sum.inl 37, Sum.inl 38, Sum.inl 39, Sum.inl 40, Sum.inl 41, Sum.inl 42, Sum.inl 43,
    Sum.inl 44, Sum.inl 45, Sum.inl 46, Sum.inl 47, Sum.inl 48, Sum.inl 49, Sum.inl 50,
    Sum.inl 51, Sum.inl 52, Sum.inl 53, Sum.inl 54, Sum.inl 55, Sum.inl 60, Sum.inl 61,
    Sum.inl 66, Sum.inl 67, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 6, Sum.inr 7]

private def sel : Fin 66 → Fin 72 ⊕ Fin 72 :=
  fun i => selList.get ⟨i.val, by
    have hlen : selList.length = 66 := by decide
    omega⟩

private def rMaskArr : List ℕ :=
  [0x3500003ffffaaad40, 0x500003ffffa95540, 0xa00003ffff56aa80, 0x19000fc002a000e40,
    0x3f00003f000a807c0, 0x1c000fc0fd5015b00, 0xfc0015000c00, 0x18000000fc0015600,
    0x2500003f03fabf940, 0x2500003f03fabfd40, 0x2500003f03fabf540, 0x3d000ffffd5aaab40,
    0x3f000540030000, 0x3f000540034000, 0x3f00054003c000, 0x3f00054002c000, 0x3f00054000c000,
    0x3f000a80018000, 0x230c0ffbfd5995cd1, 0x290c0fc402adff651, 0x300c0004000fff811,
    0xf0c003b00017ffd1, 0x130c0ffbfd596a4d1, 0x260c0fc402a380991, 0x18300ec0fe6015a40,
    0x3d300efffddaaa300, 0x18300ec0fea015e40, 0x3d300efffc5aaab00, 0x300100030000040,
    0x300ec0024000c40, 0xc04000cc0005000, 0xc3b000880039000, 0xc04000fc0015000, 0xc3b000e80019000,
    0xc04000c00001000, 0xc3b000900031000, 0x35040000ffffead70, 0x5080000fff015561,
    0xa040033fff16aab0, 0x19080fd802a800e61, 0x3f04003c000b807f0, 0x1c080fc6fd5215b21,
    0x100000000000000, 0x18200fc0fea015e40, 0x2510033f02fabf540, 0x2520063f01fabf500,
    0x251000ff03babf940, 0x3d200e7ffddaaa300, 0x400000000000000, 0x800000fc0015000,
    0x43300014000c000, 0x827000d4000d000, 0x43c00044003c000, 0x839000880039000,
    0x23000ffffd5a95cc1, 0x29000fff02aabf642, 0x3000000000003f804, 0xf000000000ffffc8,
    0x13000ffffd556a4d0, 0x26000fff02aa809a0, 0x18000fc0fea015e40, 0x3d00003ffc0aaa7c0,
    0x18000fc0fd5015b00, 0x3d00003ffffaaad40, 0x0, 0x0, 0xfc0015000, 0xfc002a000, 0x0, 0x0, 0x0,
    0x0]

private def rMask : Fin 72 → ℕ :=
  fun u => rMaskArr.get ⟨u.val, by
    have hlen : rMaskArr.length = 72 := by decide
    omega⟩

/-- `ker A ∩ ker B` has dimension `6`. -/
theorem finrank_ker_inf :
    Module.finrank F2
      ↥(LinearCode.ofCheck (circMatrix (bbPoly 12 6 A)) ⊓
        LinearCode.ofCheck (circMatrix (bbPoly 12 6 B))) = 6 := by
  exact finrank_inf_ofCheck_triple_eq_of_bitmasks (gridEquiv 12 6) (by omega : 66 + 6 = 72)
    (a₀ := (3, 0)) (a₁ := (0, 1)) (a₂ := (0, 2))
    (b₀ := (0, 3)) (b₁ := (1, 0)) (b₂ := (2, 0))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    kMask piv sel rMask (by decide) (by decide) (by decide) (by decide)

/-- **The code encodes `12` logical qubits** (Bravyi et al., Table 1). -/
theorem numLogical : css.toStabCode.numLogical = 12 := by
  rw [css, CSSCode.numLogical_bivariateBicycle, finrank_ker_inf]

/-! ### The search -/

/-- The search from qubit `0`, from the chunks of the states at the leaves of the splitting. -/
theorem search0 : SyndromeSearch.searchG 3 synMask bad (searchList.drop 1) (colCode 0) 10 =
    true :=
  SyndromeSearch.searchG_of_expandS (L₀ := searchList) (i := 1) (o := oracle0) rfl
    fun x hx => SyndromeSearch.forall_mem_of_chunks
      (P := fun x =>
        SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true)
      (F := frontier0) (a := 0)
      (bs := [13, 20, 27, 32, 35, 44, 57, 62, 95, 108, 114, 124, 130, 133, 140, 148, 155, 161,
        192, 206, 218, 224, 228, 239, 248, 258, 264, 272, 289, 296, 299, 304, 317, 320, 327, 332,
        339, 343, 349, 355, 364, 373, 379, 384, 391, 400, 405, 411, 416, 428, 432, 436, 442, 453,
        457, 469, 486, 494, 501, 507, 513, 523, 530, 536, 543, 549, 554, 562, 566, 573, 578, 590,
        593, 598, 600, 606, 611, 617, 625, 634, 644, 652, 657, 662, 667, 672, 675, 684, 690, 697,
        703, 709, 714, 728, 736, 744, 748, 754, 759, 765, 768, 773, 782, 793, 799, 806, 808, 812,
        818, 828, 833, 835, 868, 880, 885, 889, 894, 903, 908, 915, 923, 928, 936, 944, 954, 959,
        961, 965, 970, 978, 984, 989, 992, 994, 996, 1004, 1010, 1018, 1025, 1034, 1038, 1044,
        1051, 1061, 1068, 1078, 1086, 1092, 1099, 1102, 1107, 1111, 1128, 1137, 1144, 1148, 1152,
        1158, 1164, 1169, 1173, 1177, 1181, 1193, 1200, 1206, 1213, 1217, 1221, 1230, 1235, 1238,
        1246, 1253, 1257, 1260, 1267, 1272, 1276, 1280, 1285, 1292, 1295, 1301, 1315, 1320, 1332,
        1341, 1343, 1352, 1360, 1365, 1373, 1376, 1381, 1385, 1392, 1398, 1406, 1411, 1415, 1421,
        1427, 1436, 1442, 1452, 1460, 1464, 1468, 1470, 1473, 1485, 1497, 1502, 1507, 1518, 1524,
        1530, 1536, 1539, 1549, 1554, 1558, 1572, 1579, 1581, 1585, 1588, 1594, 1599, 1606, 1613,
        1616])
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
        chunk0_160, chunk0_161, chunk0_162, chunk0_163, chunk0_164, chunk0_165, chunk0_166,
        chunk0_167, chunk0_168, chunk0_169, chunk0_170, chunk0_171, chunk0_172, chunk0_173,
        chunk0_174, chunk0_175, chunk0_176, chunk0_177, chunk0_178, chunk0_179, chunk0_180,
        chunk0_181, chunk0_182, chunk0_183, chunk0_184, chunk0_185, chunk0_186, chunk0_187,
        chunk0_188, chunk0_189, chunk0_190, chunk0_191, chunk0_192, chunk0_193, chunk0_194,
        chunk0_195, chunk0_196, chunk0_197, chunk0_198, chunk0_199, chunk0_200, chunk0_201,
        chunk0_202, chunk0_203, chunk0_204, chunk0_205, chunk0_206, chunk0_207, chunk0_208,
        chunk0_209, chunk0_210, chunk0_211, chunk0_212, chunk0_213, chunk0_214, chunk0_215,
        chunk0_216, chunk0_217, chunk0_218, chunk0_219, chunk0_220, chunk0_221, chunk0_222,
        chunk0_223, chunk0_224, chunk0_225, chunk0_226, chunk0_227, chunk0_228, chunk0_229,
        chunk0_230, chunk0_231, chunk0_232, frontier0_drop⟩ x hx

/-- The search from qubit `1`, from the chunks of the states at the leaves of the splitting. -/
theorem search1 : SyndromeSearch.searchG 3 synMask bad (searchList.drop 2) (colCode 1) 10 =
    true :=
  SyndromeSearch.searchG_of_expandS (L₀ := searchList) (i := 2) (o := oracle1) rfl
    fun x hx => SyndromeSearch.forall_mem_of_chunks
      (P := fun x =>
        SyndromeSearch.searchG 3 synMask bad (searchList.drop x.1) x.2.1 x.2.2 = true)
      (F := frontier1) (a := 0)
      (bs := [12, 15, 18, 22, 33, 43, 52, 61, 65, 72, 82, 101, 109, 113, 122, 130, 137, 142, 148,
        157, 169, 175, 182, 186, 194, 200, 210, 219, 224, 232, 237, 244, 251, 258, 266, 276, 283,
        291, 295, 305, 313, 318, 324, 333, 339, 344, 349, 356, 364, 371, 376, 384, 387, 394, 401,
        407, 419, 427, 435, 439, 444, 451, 459, 472, 485, 488, 493, 502, 504, 511, 520, 530, 538,
        543, 555, 560, 563, 569, 574, 584, 593, 597, 602, 606, 617, 620, 630, 636, 640, 645, 652,
        661, 667, 671, 675, 680, 683, 694, 703, 707, 718, 726, 730, 737, 745, 749, 754, 763, 768,
        775, 780, 785, 792, 801, 811, 818, 824, 827, 831, 838, 846, 852, 857, 862, 874, 908, 915,
        919, 922, 928, 932, 940, 947, 953, 959, 964, 977, 980, 984, 988, 1004, 1013, 1019, 1022,
        1027, 1035, 1041, 1049, 1055, 1065, 1068, 1071, 1085, 1091, 1099, 1103, 1109, 1117, 1122,
        1129, 1133, 1148, 1154, 1157, 1162, 1169, 1180, 1193, 1199, 1208, 1212, 1217, 1222, 1229,
        1234, 1238, 1253, 1259, 1262, 1272, 1277, 1280, 1284, 1294, 1301, 1302])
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
        chunk1_167, chunk1_168, chunk1_169, chunk1_170, chunk1_171, chunk1_172, chunk1_173,
        chunk1_174, chunk1_175, chunk1_176, chunk1_177, chunk1_178, chunk1_179, chunk1_180,
        chunk1_181, chunk1_182, chunk1_183, chunk1_184, chunk1_185, frontier1_drop⟩ x hx


/-! ### The code of a vector -/

theorem testBit_code (x : Fin 144 → F2) (j : ℕ) :
    (code x).testBit j = if h : j < 216 then decide ((kFin *ᵥ x) ⟨j, h⟩ = 1) else false :=
  SyndromePacking.testBit_bitmask_sum _ j

/-- A vector of the kernel of the `Z`-checks has no bit of the syndrome. -/
theorem code_and_synMask {v : (ZMod 12 × ZMod 6) ⊕ (ZMod 12 × ZMod 6) → F2}
    (hv : v ∈ css.C_Z.dual) : code (v ∘ qubitEquiv.symm) &&& synMask = 0 := by
  rw [css, CSSCode.bivariateBicycle, CSSCode.abelianTwoBlock, CSSCode.ofCommuting,
    CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hv
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, show synMask = 2 ^ 72 - 1 from rfl, Nat.testBit_two_pow_sub_one,
    Nat.zero_testBit, testBit_code]
  by_cases hj : j < 72
  · have hrow : (kFin *ᵥ (v ∘ qubitEquiv.symm)) ⟨j, by omega⟩ = 0 := by
      have h0 := congrFun hv ((gridEquiv 12 6).symm ⟨j, hj⟩)
      rw [Pi.zero_apply] at h0
      rw [← h0]
      simp only [kFin, Matrix.mulVec, dotProduct, Matrix.of_apply, hj, dite_true,
        Function.comp_apply]
      exact Fintype.sum_equiv qubitEquiv.symm _ _ fun _ => rfl
    rw [dite_eq_left_of_eq_true (eq_true (by omega)), hrow]
    simp
  · simp [hj]

/-- The bits of the code above the syndrome are the vector. -/
theorem testBit_code_shiftRight (x : Fin 144 → F2) (q : Fin 144) :
    (code x >>> 72).testBit q.val = decide (x q = 1) := by
  have hrow : (kFin *ᵥ x) ⟨72 + q.val, by omega⟩ = x q := by
    simp only [kFin, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single q]
    · have h2 : 72 + q.val = q.val + 72 := by omega
      simp [h2]
    · intro q' _ hq'
      have h1 : ¬ (72 + q.val < 72) := by omega
      have h2 : ¬ (72 + q.val = q'.val + 72) := fun h => hq' (Fin.ext (by omega))
      simp [h1, h2]
    · simp
  rw [Nat.testBit_shiftRight, testBit_code, dite_eq_left_of_eq_true (eq_true (by omega)), hrow]

set_option linter.longDeclaration false in
/-- The vectors of `allowed` are stabilizers. -/
theorem allowed_mem : ∀ a ∈ allowed,
    (fun p => if a.testBit (qubitEquiv p) then (1 : F2) else 0) ∈ css.C_X := by
  have hrow : ∀ h, (bbHX 12 6 A B).row h ∈ css.C_X := fun h =>
    LinearCode.mem_ofGenerator.2 ⟨Pi.single h 1, Matrix.single_one_vecMul h _⟩
  intro a ha
  simp only [allowed, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · convert Submodule.add_mem _ (hrow (3, 0)) (hrow (3, 1)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (3, 0)) (hrow (4, 3)) using 1
    funext p
    revert p
    decide +kernel
  · convert hrow (3, 0) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (3, 0)) (hrow (5, 3)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (3, 0)) (hrow (3, 5)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (3, 0)) (hrow (6, 4)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (3, 0)) (hrow (4, 0)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 0)) (hrow (1, 0)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (3, 0)) (hrow (6, 5)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (2, 0)) (hrow (3, 3)) using 1
    funext p
    revert p
    decide +kernel
  · convert hrow (2, 0) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (2, 0)) (hrow (4, 3)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (2, 0)) (hrow (5, 4)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (2, 0)) (hrow (3, 0)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (2, 0)) (hrow (5, 5)) using 1
    funext p
    revert p
    decide +kernel
  · convert hrow (1, 0) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (1, 0)) (hrow (3, 3)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (1, 0)) (hrow (4, 4)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (1, 0)) (hrow (4, 5)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 1)) (hrow (1, 1)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (2, 0)) (hrow (2, 1)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (1, 0)) (hrow (1, 1)) using 1
    funext p
    revert p
    decide +kernel
  · convert hrow (0, 1) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 1)) (hrow (3, 5)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 0)) (hrow (0, 1)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 1)) (hrow (9, 3)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 2)) (hrow (1, 2)) using 1
    funext p
    revert p
    decide +kernel
  · convert hrow (0, 2) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 2)) (hrow (3, 1)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 2)) (hrow (9, 3)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 2)) (hrow (9, 4)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (1, 0)) (hrow (11, 3)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 3)) (hrow (1, 3)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 1)) (hrow (10, 4)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (2, 3)) (hrow (3, 0)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (1, 0)) (hrow (2, 3)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 3)) (hrow (11, 3)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (1, 3)) (hrow (3, 0)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (1, 3)) (hrow (2, 0)) using 1
    funext p
    revert p
    decide +kernel
  · convert hrow (0, 3) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 3)) (hrow (3, 1)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 3)) (hrow (3, 2)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 3)) (hrow (9, 4)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 2)) (hrow (0, 3)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 3)) (hrow (9, 5)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 1)) (hrow (11, 4)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 1)) (hrow (9, 2)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 2)) (hrow (10, 5)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 1)) (hrow (2, 4)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 1)) (hrow (1, 4)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 3)) (hrow (0, 4)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 3)) (hrow (10, 0)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (1, 0)) (hrow (10, 1)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (1, 0)) (hrow (10, 2)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 2)) (hrow (11, 5)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (2, 0)) (hrow (2, 5)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 2)) (hrow (2, 5)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 3)) (hrow (11, 0)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (2, 0)) (hrow (11, 1)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 1)) (hrow (11, 1)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (2, 0)) (hrow (11, 2)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 2)) (hrow (11, 2)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (1, 0)) (hrow (1, 5)) using 1
    funext p
    revert p
    decide +kernel
  · convert Submodule.add_mem _ (hrow (0, 2)) (hrow (1, 5)) using 1
    funext p
    revert p
    decide +kernel

/-- **Every `X`-logical operator outside the stabilizer has weight at least `12`.** -/
theorem xDistGE : css.XDistGE 12 := by
  intro u hu hw
  by_contra hX
  have hne : ∃ q, u q ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hX (by rw [show u = 0 from funext h]; exact zero_mem _)
  obtain ⟨q, hq⟩ := hne
  obtain ⟨g, hg⟩ : ∃ g : ZMod 12 × ZMod 6,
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
    have hvx : v = fun p => if (code x >>> 72).testBit (qubitEquiv p) then (1 : F2) else 0 := by
      funext p
      rw [testBit_code_shiftRight]
      simp only [hxdef, Function.comp_apply, Equiv.symm_apply_apply]
      rcases F2.eq_zero_or_eq_one (v p) with h | h <;> simp [h]
    exact hvX (hvx ▸ allowed_mem _ hc)
  have hs0 : SyndromeSearch.searchG 3 synMask bad (searchList.drop 1) (code (Pi.single 0 1)) 10 =
      true := by
    rw [code_single]
    exact search0
  have hs1 : SyndromeSearch.searchG 3 synMask bad (searchList.drop 2) (code (Pi.single 1 1)) 10 =
      true := by
    rw [code_single]
    exact search1
  have hlt := SyndromeSearch.lt_hammingNorm_of_searchG code_add searchList_eq
    (by decide : synMask < 2 ^ 72) searchList_valid searchList_bound hs0 hs1 x h01 hbad hF0
  rw [hxdef, hammingNorm_comp_equiv, hvdef, hammingNorm_comp_equiv] at hlt
  omega

/-! ### A logical operator of weight `12` -/

/-- A weight-`12` `X`-logical operator. -/
def logicalX : (ZMod 12 × ZMod 6) ⊕ (ZMod 12 × ZMod 6) → F2 :=
  Sum.elim (finsetIndicator {(0, 0), (1, 0), (1, 3), (2, 3), (3, 0), (11, 0)})
    (finsetIndicator {(0, 0), (0, 1), (0, 5), (6, 3), (9, 1), (9, 2)})

/-- A `Z`-logical operator anticommuting with `logicalX`. -/
def logicalZ : (ZMod 12 × ZMod 6) ⊕ (ZMod 12 × ZMod 6) → F2 :=
  Sum.elim (finsetIndicator
    {(0, 1), (0, 2), (0, 3), (0, 4), (3, 0), (3, 2),
      (6, 1), (6, 2), (6, 3), (6, 4), (9, 0), (9, 2)}) 0

/-- **The `X`-distance is `12`.** -/
theorem xDistance : css.xDistance = 12 := by
  refine le_antisymm ?_ (CSSCode.le_xDistance_iff.2 xDistGE)
  have hle := CSSCode.xDistance_le_of_anticomm (bbHX_mul_bbHZ_transpose 12 6 A B)
    (x := logicalX) (z := logicalZ) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hwt : hammingNorm logicalX = 12 := by decide +kernel
  rw [hwt] at hle
  exact hle

/-- The `Z`-distance is `12`. -/
theorem zDistance : css.zDistance = 12 := by
  rw [css, ← CSSCode.xDistance_eq_zDistance_bivariateBicycle 12 6 A B]
  exact xDistance

/-- **The distance is `12`**, which certifies `[[144, 12, 12]]`. -/
theorem distance : css.toStabCode.distance = 12 := by
  rw [css, CSSCode.distance_bivariateBicycle 12 6 A B]
  exact xDistance

end BB144
