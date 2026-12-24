/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.SwitchExRecs

/-!
# The count certificate of the `Z`-measurement exRec with switch locations

The certificate `AGP.OneBlock.Spec.check` of the `Z`-measurement exRec with switch locations
(`AGP.OneBlock.measSSpec`), checked in pieces (`AGP.OneBlock.Spec.check_of`) so that no kernel
computation is large.

**Scope restriction (switch location):** this is an exRec of AGP's gadgets with a switch location
after every verification, not AGP's circuit.

## Main statements

* `AGP.OneBlock.card_measSZ`: **the `Z`-measurement exRec with switch locations has `409`
  malignant pairs**.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3.
-/

namespace AGP

open Finset FrameCircuit MaskCount

namespace OneBlock

namespace MeasSZ

/-- The rows of the decision of the `X` picture on `measZSigsX`: bit `j` of entry `i` is
the decision on the sum of the signatures `i` and `j`. -/
def rowsX : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16644096, 16512000, 16247808, 15719424, 14662656, 12549120,
    8322048, 129024, 128000, 125952, 121856, 113664, 97280, 64512]

/-- The rows of the decision of the `Z` picture on `measZSigsZ`: bit `j` of entry `i` is
the decision on the sum of the signatures `i` and `j`. -/
def rowsZ : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The signatures of the effects of the fault components at each location in the `X` picture. -/
def tabX : List (ℕ × List ℕ) :=
  [(0, []), (1, []), (2, [11]), (3, []), (4, [14]), (5, [15]), (6, [11, 11]), (7, [14, 14]), (8,
    [15, 15]), (9, [13]), (10, [6, 13]), (11, [1, 15]), (12, [1, 14]), (13, [11]), (14, [10, 11]),
    (15, [12, 13]), (16, [9, 15]), (17, [14]), (18, []), (19, []), (20, [11]), (21, []), (22,
    [14]), (23, [15]), (24, [11, 11]), (25, [14, 14]), (26, [15, 15]), (27, [13]), (28, [6, 13]),
    (29, [1, 15]), (30, [1, 14]), (31, [11]), (32, [10, 11]), (33, [12, 13]), (34, [9, 15]), (35,
    [14]), (36, [288]), (37, [576]), (38, []), (39, [1152]), (40, []), (41, []), (42, [288, 288]),
    (43, [1152, 1152]), (44, [576, 576]), (45, []), (46, [288, 288]), (47, [1728, 1152]), (48,
    [1728, 576]), (49, [288]), (50, [864, 576]), (51, [1440, 1152]), (52, [2016, 288]), (53,
    [1728]), (54, [288]), (55, [576]), (56, []), (57, [1152]), (58, []), (59, []), (60, [288,
    288]), (61, [1152, 1152]), (62, [576, 576]), (63, []), (64, [288, 288]), (65, [1728, 1152]),
    (66, [1728, 576]), (67, [288]), (68, [864, 576]), (69, [1440, 1152]), (70, [2016, 288]), (71,
    [1728]), (72, [0, 9]), (73, [0, 10]), (74, [0, 11]), (75, [0, 12]), (76, [0, 13]), (77, [0,
    14]), (78, [0, 15]), (79, [0, 288]), (80, [0, 576]), (81, [0, 864]), (82, [0, 1152]), (83, [0,
    1440]), (84, [0, 1728]), (85, [0, 2016]), (86, [9]), (87, [10]), (88, [11]), (89, [12]), (90,
    [13]), (91, [14]), (92, [15]), (93, []), (94, []), (95, []), (96, []), (97, []), (98, []),
    (99, []), (100, [0]), (101, [0]), (102, [0]), (103, [0]), (104, [0]), (105, [0]), (106, [0]),
    (107, [288]), (108, [576]), (109, [864]), (110, [1152]), (111, [1440]), (112, [1728]), (113,
    [2016]), (114, [0]), (115, [0]), (116, [0]), (117, [0]), (118, [0]), (119, [0]), (120, [0]),
    (121, [288]), (122, [576]), (123, [864]), (124, [1152]), (125, [1440]), (126, [1728]), (127,
    [2016]), (128, [0, 0]), (129, [0, 0]), (130, [0, 0]), (131, [0, 0]), (132, [0, 0]), (133, [0,
    0]), (134, [0, 0]), (135, [288, 288]), (136, [576, 576]), (137, [864, 864]), (138, [1152,
    1152]), (139, [1440, 1440]), (140, [1728, 1728]), (141, [2016, 2016]), (142, []), (143, []),
    (144, []), (145, []), (146, []), (147, []), (148, []), (149, [288]), (150, [576]), (151,
    [864]), (152, [1152]), (153, [1440]), (154, [1728]), (155, [2016]), (156, [48]), (157, [80]),
    (158, [112]), (159, [144]), (160, [176]), (161, [208]), (162, [240])]

/-- The signatures of the effects of the fault components at each location in the `Z` picture. -/
def tabZ : List (ℕ × List ℕ) :=
  [(0, [288]), (1, [576]), (2, []), (3, [1152]), (4, []), (5, []), (6, [288, 288]), (7, [1152,
    1152]), (8, [576, 576]), (9, []), (10, [288, 288]), (11, [1152, 1728]), (12, [576, 1728]),
    (13, [288]), (14, [576, 864]), (15, [1152, 1440]), (16, [288, 2016]), (17, [1728]), (18,
    [288]), (19, [576]), (20, []), (21, [1152]), (22, []), (23, []), (24, [288, 288]), (25, [1152,
    1152]), (26, [576, 576]), (27, []), (28, [288, 288]), (29, [1152, 1728]), (30, [576, 1728]),
    (31, [288]), (32, [576, 864]), (33, [1152, 1440]), (34, [288, 2016]), (35, [1728]), (36, []),
    (37, []), (38, [875]), (39, []), (40, [1742]), (41, [2031]), (42, [875, 875]), (43, [1742,
    1742]), (44, [2031, 2031]), (45, [1453]), (46, [1453, 1734]), (47, [2031, 289]), (48, [1742,
    289]), (49, [875]), (50, [875, 586]), (51, [1453, 1164]), (52, [2031, 297]), (53, [1742]),
    (54, []), (55, []), (56, [11]), (57, []), (58, [14]), (59, [15]), (60, [11, 11]), (61, [14,
    14]), (62, [15, 15]), (63, [13]), (64, [13, 6]), (65, [15, 1]), (66, [14, 1]), (67, [11]),
    (68, [11, 10]), (69, [13, 12]), (70, [15, 9]), (71, [14]), (72, [288, 0]), (73, [576, 0]),
    (74, [864, 0]), (75, [1152, 0]), (76, [1440, 0]), (77, [1728, 0]), (78, [2016, 0]), (79, [9,
    288]), (80, [10, 576]), (81, [11, 864]), (82, [12, 1152]), (83, [13, 1440]), (84, [14, 1728]),
    (85, [15, 2016]), (86, []), (87, []), (88, []), (89, []), (90, []), (91, []), (92, []), (93,
    [9]), (94, [10]), (95, [11]), (96, [12]), (97, [13]), (98, [14]), (99, [15]), (100, [288]),
    (101, [576]), (102, [864]), (103, [1152]), (104, [1440]), (105, [1728]), (106, [2016]), (107,
    [288]), (108, [576]), (109, [864]), (110, [1152]), (111, [1440]), (112, [1728]), (113,
    [2016]), (114, [288]), (115, [576]), (116, [864]), (117, [1152]), (118, [1440]), (119,
    [1728]), (120, [2016]), (121, [288]), (122, [576]), (123, [864]), (124, [1152]), (125,
    [1440]), (126, [1728]), (127, [2016]), (128, [288, 288]), (129, [576, 576]), (130, [864,
    864]), (131, [1152, 1152]), (132, [1440, 1440]), (133, [1728, 1728]), (134, [2016, 2016]),
    (135, [288, 0]), (136, [576, 0]), (137, [864, 0]), (138, [1152, 0]), (139, [1440, 0]), (140,
    [1728, 0]), (141, [2016, 0]), (142, [288]), (143, [576]), (144, [864]), (145, [1152]), (146,
    [1440]), (147, [1728]), (148, [2016]), (149, []), (150, []), (151, []), (152, []), (153, []),
    (154, []), (155, []), (156, []), (157, []), (158, []), (159, []), (160, []), (161, []), (162,
    [])]

/-- The pair masks of the locations `0` to `99`. -/
def masks0 : List (ℕ × ℕ) :=
  [(0, 17196646401), (0, 137455730689), (0, 16777249), (0, 2199040032769), (0, 16777473), (0,
    16777729), (0, 17196646433), (0, 2199040033025), (0, 137455731201), (0, 16777345), (0,
    17196646565), (0, 37520851075843), (0, 37520851075843), (0, 17196646433), (0, 704391413811),
    (0, 11012312924355), (0, 316676545446413), (0, 35184388866305), (0, 17196646401), (0,
    137455730689), (0, 16777249), (0, 2199040032769), (0, 16777473), (0, 16777729), (0,
    17196646433), (0, 2199040033025), (0, 137455731201), (0, 16777345), (0, 17196646565), (0,
    37520851075843), (0, 37520851075843), (0, 17196646433), (0, 704391413811), (0,
    11012312924355), (0, 316676545446413), (0, 35184388866305), (129024, 16908289), (128000,
    17039361), (0, 1099528404993), (121856, 17825793), (0, 140737505132545), (0, 562949970198529),
    (129024, 1099528536065), (121856, 140737506181121), (128000, 562949970460673), (0,
    17592202821633), (129024, 89060458758145), (130048, 703721823797249), (130048,
    703721823797249), (129024, 1099528536065), (130048, 1408766967809), (130048, 22024612347905),
    (130048, 633387446566913), (97280, 140737509326849), (129024, 16908289), (128000, 17039361),
    (0, 553648129), (121856, 17825793), (0, 4311744513), (0, 8606711809), (129024, 553779201),
    (121856, 4312793089), (128000, 8606973953), (0, 2164260865), (129024, 2768371713), (130048,
    12940738561), (130048, 12940738561), (129024, 553779201), (130048, 856555521), (130048,
    3274833921), (130048, 8820752385), (97280, 4315938817), (0, 17196646409), (0, 137455730705),
    (0, 549772591137), (0, 2199040032833), (0, 8796109799553), (0, 35184388866305), (0,
    281474993488385), (129024, 86050471937), (128000, 412602335233), (125952, 1649821614081),
    (121856, 6598161334273), (113664, 26390445424641), (97280, 175926176382977), (64512,
    844433545232385), (0, 16777225), (0, 16777233), (0, 16777249), (0, 16777281), (0, 16777345),
    (0, 16777473), (0, 16777729), (0, 150994945), (0, 285212673), (0, 553648129), (0, 1090519041),
    (0, 2164260865), (0, 4311744513), (0, 8606711809)]

/-- The pair masks of the locations `100` to `162`. -/
def masks1 : List (ℕ × ℕ) :=
  [(0, 17196646401), (0, 137455730689), (0, 549772591105), (0, 2199040032769), (0, 8796109799425),
    (0, 35184388866049), (0, 281474993487873), (129024, 17196777473), (128000, 137455992833),
    (125952, 549773115393), (121856, 2199041081345), (113664, 8796111896577), (97280,
    35184393060353), (64512, 281475001876481), (0, 17196646401), (0, 137455730689), (0,
    549772591105), (0, 2199040032769), (0, 8796109799425), (0, 35184388866049), (0,
    281474993487873), (129024, 17196777473), (128000, 137455992833), (125952, 549773115393),
    (121856, 2199041081345), (113664, 8796111896577), (97280, 35184393060353), (64512,
    281475001876481), (0, 17196646401), (0, 137455730689), (0, 549772591105), (0, 2199040032769),
    (0, 8796109799425), (0, 35184388866049), (0, 281474993487873), (129024, 17196777473), (128000,
    137455992833), (125952, 549773115393), (121856, 2199041081345), (113664, 8796111896577),
    (97280, 35184393060353), (64512, 281475001876481), (0, 17196646401), (0, 137455730689), (0,
    549772591105), (0, 2199040032769), (0, 8796109799425), (0, 35184388866049), (0,
    281474993487873), (129024, 16908289), (128000, 17039361), (125952, 17301505), (121856,
    17825793), (113664, 18874369), (97280, 20971521), (64512, 25165825), (16644096, 16778241),
    (16512000, 16779265), (16247808, 16781313), (15719424, 16785409), (14662656, 16793601),
    (12549120, 16809985), (8322048, 16842753)]

/-- The pair masks of the locations. -/
def masks : List (ℕ × ℕ) :=
  masks0 ++ masks1

/-- **The rows of the decision** of the `X` picture (kernel computation). -/
theorem rowsX_eq : (measSSpec false).rows .X measZSigsX = rowsX := by
  decide +kernel

/-- **The rows of the decision** of the `Z` picture (kernel computation). -/
theorem rowsZ_eq : (measSSpec false).rows .Z measZSigsZ = rowsZ := by
  decide +kernel

/-- The effects of the input errors in the `X` picture. -/
def effX_0 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 272, 528, 784, 1040, 1296, 1552, 1808, 0, 0, 0, 0, 0, 0, 0]

/-- The effects in the `X` picture before the location `80` of the sweep. -/
def effX_80 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 11, 12, 13, 14, 15, 288,
    576, 864, 1152, 1440, 1728, 2016, 0, 576, 864, 1152, 1440, 1728, 2016, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 272, 528, 784, 1040, 1296, 1552, 1808, 0, 0, 0, 0,
    0, 0, 0]

/-- The sweep of the `X` picture from the location `0` (kernel computation). -/
theorem sweepX_0 :
    sweepWith effX_80 ((((measSSpec false).steps .X).drop 0).take 152) =
      (effX_0, (tabX.drop 0).take 80) := by
  decide +kernel

/-- The sweep of the `X` picture from the location `80` (kernel computation). -/
theorem sweepX_80 :
    sweepWith ((List.range 140).map fun b => fsig ((measSSpec false).feats .X) (2 ^ b))
      (((measSSpec false).steps .X).drop 152) =
      (effX_80, tabX.drop 80) := by
  decide +kernel

/-- **The sweep of the `X` picture**. -/
theorem sweepX_eq : (measSSpec false).sigSweep .X = (effX_0, tabX) := by
  have h :=
    sweepWith_drop_chain (a := 0) (m := 152) (b := 0) (k := 80) (sweepX_80) sweepX_0
  simp only [List.drop_zero] at h
  exact h

/-- The effects of the input errors in the `Z` picture. -/
def effZ_0 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 272, 528, 784, 1040, 1296, 1552, 1808, 0, 0, 0, 0, 0, 0, 0]

/-- The effects in the `Z` picture before the location `80` of the sweep. -/
def effZ_80 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 288, 576, 864, 1152, 1440, 1728, 2016, 0, 0, 0, 0, 0,
    0, 0, 288, 586, 875, 1164, 1453, 1742, 2031, 9, 10, 11, 12, 13, 14, 15, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 272, 528, 784, 1040, 1296, 1552, 1808, 0, 0, 0,
    0, 0, 0, 0]

/-- The sweep of the `Z` picture from the location `0` (kernel computation). -/
theorem sweepZ_0 :
    sweepWith effZ_80 ((((measSSpec false).steps .Z).drop 0).take 152) =
      (effZ_0, (tabZ.drop 0).take 80) := by
  decide +kernel

/-- The sweep of the `Z` picture from the location `80` (kernel computation). -/
theorem sweepZ_80 :
    sweepWith ((List.range 140).map fun b => fsig ((measSSpec false).feats .Z) (2 ^ b))
      (((measSSpec false).steps .Z).drop 152) =
      (effZ_80, tabZ.drop 80) := by
  decide +kernel

/-- **The sweep of the `Z` picture**. -/
theorem sweepZ_eq : (measSSpec false).sigSweep .Z = (effZ_0, tabZ) := by
  have h :=
    sweepWith_drop_chain (a := 0) (m := 152) (b := 0) (k := 80) (sweepZ_80) sweepZ_0
  simp only [List.drop_zero] at h
  exact h

/-- The zero signature is not decided incorrect in the `X` picture. -/
theorem flX :
    (measSSpec false).fl .X (vals ((measSSpec false).feats .X) 0) = false := by
  decide +kernel

/-- The input errors of the `X` picture have signature `0`. -/
theorem inX :
    ((List.range 7).all fun b => getE effX_0 b == 0) = true := by
  decide +kernel

/-- The zero signature is not decided incorrect in the `Z` picture. -/
theorem flZ :
    (measSSpec false).fl .Z (vals ((measSSpec false).feats .Z) 0) = false := by
  decide +kernel

/-- The input errors of the `Z` picture have signature `0`. -/
theorem inZ :
    ((List.range 7).all fun b => getE effZ_0 b == 0) = true := by
  decide +kernel

/-- **The signatures of the `X` picture are listed** (kernel computation). -/
theorem memX_eq : (tabX.all (fun e => (span e.2).all fun v => measZSigsX.contains v)) = true := by
  decide +kernel

/-- **The signatures of the `Z` picture are listed** (kernel computation). -/
theorem memZ_eq : (tabZ.all (fun e => (span e.2).all fun v => measZSigsZ.contains v)) = true := by
  decide +kernel

/-- The masks of the locations from `0` (kernel computation). -/
theorem masks_0 :
    List.zipWith
      (fun x z => masksOf rowsX rowsZ measZSigsX measZSigsZ x.2 z.2)
      ((tabX.drop 0).take 80) ((tabZ.drop 0).take 80) =
        (masks.drop 0).take 80 := by
  decide +kernel

/-- The masks of the locations from `80` (kernel computation). -/
theorem masks_80 :
    List.zipWith
      (fun x z => masksOf rowsX rowsZ measZSigsX measZSigsZ x.2 z.2)
      (tabX.drop 80) (tabZ.drop 80) = masks.drop 80 := by
  decide +kernel

/-- **The masks of the locations**. -/
theorem masks_eq :
    List.zipWith (fun x z => masksOf rowsX rowsZ measZSigsX measZSigsZ x.2 z.2) tabX tabZ =
      masks := by
  have h :=
    zipWith_drop_chain (a := 0) (m := 80) (masks_80) masks_0
  simp only [List.drop_zero] at h
  exact h

/-- No single location is malignant (kernel computation). -/
theorem singles : (masks.all fun x => !maskTest x x) = true := by
  decide +kernel

/-- The malignant pairs with their first location from `0` (kernel computation). -/
theorem pairs_0 : headCount maskTest 50 (masks.drop 0) = 62 := by
  decide +kernel

/-- The malignant pairs with their first location from `50` (kernel computation). -/
theorem pairs_50 : pairCount maskTest (masks.drop 50) = 347 := by
  decide +kernel

/-- **The number of malignant pairs**. -/
theorem pairs_eq : pairCount maskTest masks = 409 := by
  have h :=
    pairCount_drop_chain (a := 0) (m := 50) (pairs_50) pairs_0
  simp only [List.drop_zero] at h
  exact h

end MeasSZ

/-- The count certificate of the `Z`-measurement exRec with switch locations. -/
theorem check_measSZ : (measSSpec false).check measZSigsX measZSigsZ 409 = true :=
  Spec.check_of MeasSZ.rowsX_eq MeasSZ.rowsZ_eq MeasSZ.sweepX_eq MeasSZ.sweepZ_eq MeasSZ.inX
    MeasSZ.inZ MeasSZ.flX MeasSZ.flZ MeasSZ.memX_eq MeasSZ.memZ_eq MeasSZ.masks_eq MeasSZ.singles
    MeasSZ.pairs_eq

open scoped Classical in
/-- **The `Z`-measurement exRec with switch locations has `409` malignant pairs** of
locations among its `163`. -/
theorem card_measSZ :
    ((range 163 ×ˢ range 163).filter fun q =>
      q.1 < q.2 ∧ (measSSpec false).IsMalignant {q.1, q.2}).card = 409 := by
  have h := Spec.card_malignantPairs (struct_measS false) check_measSZ
  rwa [n_measSSpec] at h

end OneBlock

end AGP
