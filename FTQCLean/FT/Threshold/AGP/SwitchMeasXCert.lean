/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.SwitchExRecs

/-!
# The count certificate of the `X`-measurement exRec with switch locations

The certificate `AGP.OneBlock.Spec.check` of the `X`-measurement exRec with switch locations
(`AGP.OneBlock.measSSpec`), checked in pieces (`AGP.OneBlock.Spec.check_of`) so that no kernel
computation is large.

**Scope restriction (switch location):** this is an exRec of AGP's gadgets with a switch location
after every verification, not AGP's circuit.

## Main statements

* `AGP.OneBlock.card_measSX`: **the `X`-measurement exRec with switch locations has `577`
  malignant pairs**.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3.
-/

namespace AGP

open Finset FrameCircuit MaskCount

namespace OneBlock

namespace MeasSX

/-- The rows of the decision of the `X` picture on `measXSigsX`: bit `j` of entry `i` is
the decision on the sum of the signatures `i` and `j`. -/
def rowsX : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The rows of the decision of the `Z` picture on `measXSigsZ`: bit `j` of entry `i` is
the decision on the sum of the signatures `i` and `j`. -/
def rowsZ : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2505177088, 2504258560, 2501110784, 2488523776, 2438183936,
    2236840960, 357760000, 129024, 0, 0, 128000, 0, 125952, 0, 121856, 0, 113664, 0, 97280, 0, 0,
    64512, 0]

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
    [864]), (152, [1152]), (153, [1440]), (154, [1728]), (155, [2016]), (156, []), (157, []),
    (158, []), (159, []), (160, []), (161, []), (162, [])]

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
    (154, []), (155, []), (156, [48]), (157, [80]), (158, [112]), (159, [144]), (160, [176]),
    (161, [208]), (162, [240])]

/-- The pair masks of the locations `0` to `99`. -/
def masks0 : List (ℕ × ℕ) :=
  [(16911433728, 17180000257), (16777216000, 137439084545), (0, 131105), (15971909632,
    2199023386625), (0, 131329), (0, 131585), (16911433728, 17180000289), (15971909632,
    2199023386881), (16777216000, 137439085057), (0, 131201), (16911433728, 17180000421),
    (17045651456, 37520834429699), (17045651456, 37520834429699), (16911433728, 17180000289),
    (17045651456, 704374767667), (17045651456, 11012296278211), (17045651456, 316676528800269),
    (12750684160, 35184372220161), (16911433728, 17180000257), (16777216000, 137439084545), (0,
    131105), (15971909632, 2199023386625), (0, 131329), (0, 131585), (16911433728, 17180000289),
    (15971909632, 2199023386881), (16777216000, 137439085057), (0, 131201), (16911433728,
    17180000421), (17045651456, 37520834429699), (17045651456, 37520834429699), (16911433728,
    17180000289), (17045651456, 704374767667), (17045651456, 11012296278211), (17045651456,
    316676528800269), (12750684160, 35184372220161), (0, 132097), (0, 133121), (0, 1099511758849),
    (0, 139265), (0, 140737488486401), (0, 562949953552385), (0, 1099511759873), (0,
    140737488494593), (0, 562949953554433), (0, 17592186175489), (0, 89060441981953), (0,
    703721801689089), (0, 703721801689089), (0, 1099511759873), (0, 1408749411329), (0,
    22024592450561), (0, 633387417306113), (0, 140737488519169), (0, 132097), (0, 133121), (0,
    4325377), (0, 139265), (0, 33685505), (0, 67239937), (0, 4326401), (0, 33693697), (0,
    67241985), (0, 16908289), (0, 21627905), (0, 101099521), (0, 101099521), (0, 4326401), (0,
    6691841), (0, 25584641), (0, 68912129), (0, 33718273), (16911433728, 17180000265),
    (16777216000, 137439084561), (16508780544, 549755944993), (15971909632, 2199023386689),
    (14898167808, 8796093153409), (12750684160, 35184372220161), (8455716864, 281474976842241),
    (16911433728, 85900526593), (16777216000, 412319090689), (16508780544, 1649271771137),
    (15971909632, 6597078294529), (14898167808, 26388295991297), (12750684160, 175921894162433),
    (8455716864, 844424997437441), (0, 131081), (0, 131089), (0, 131105), (0, 131137), (0,
    131201), (0, 131329), (0, 131585), (0, 1179649), (0, 2228225), (0, 4325377), (0, 8519681), (0,
    16908289), (0, 33685505), (0, 67239937)]

/-- The pair masks of the locations `100` to `162`. -/
def masks1 : List (ℕ × ℕ) :=
  [(16911433728, 17180000257), (16777216000, 137439084545), (16508780544, 549755944961),
    (15971909632, 2199023386625), (14898167808, 8796093153281), (12750684160, 35184372219905),
    (8455716864, 281474976841729), (16911433728, 17180001281), (16777216000, 137439086593),
    (16508780544, 549755949057), (15971909632, 2199023394817), (14898167808, 8796093169665),
    (12750684160, 35184372252673), (8455716864, 281474976907265), (16911433728, 17180000257),
    (16777216000, 137439084545), (16508780544, 549755944961), (15971909632, 2199023386625),
    (14898167808, 8796093153281), (12750684160, 35184372219905), (8455716864, 281474976841729),
    (16911433728, 17180001281), (16777216000, 137439086593), (16508780544, 549755949057),
    (15971909632, 2199023394817), (14898167808, 8796093169665), (12750684160, 35184372252673),
    (8455716864, 281474976907265), (16911433728, 17180000257), (16777216000, 137439084545),
    (16508780544, 549755944961), (15971909632, 2199023386625), (14898167808, 8796093153281),
    (12750684160, 35184372219905), (8455716864, 281474976841729), (16911433728, 17180001281),
    (16777216000, 137439086593), (16508780544, 549755949057), (15971909632, 2199023394817),
    (14898167808, 8796093169665), (12750684160, 35184372252673), (8455716864, 281474976907265),
    (16911433728, 17180000257), (16777216000, 137439084545), (16508780544, 549755944961),
    (15971909632, 2199023386625), (14898167808, 8796093153281), (12750684160, 35184372219905),
    (8455716864, 281474976841729), (0, 132097), (0, 133121), (0, 135169), (0, 139265), (0,
    147457), (0, 163841), (0, 196609), (328358571278336, 134348801), (328238177976320, 268566529),
    (327825592680448, 537001985), (326175788367872, 1073872897), (319577644859392, 2147614721),
    (293187218309120, 4295098369), (46892318720000, 8590065665)]

/-- The pair masks of the locations. -/
def masks : List (ℕ × ℕ) :=
  masks0 ++ masks1

/-- **The rows of the decision** of the `X` picture (kernel computation). -/
theorem rowsX_eq : (measSSpec true).rows .X measXSigsX = rowsX := by
  decide +kernel

/-- The rows of the `Z` picture from entry `0` (kernel computation). -/
theorem rowsZ_0 :
    ((measXSigsZ.drop 0).take 32).map (fun x => rowOf ((measSSpec true).dcd .Z) x measXSigsZ) =
      (rowsZ.drop 0).take 32 := by
  decide +kernel

/-- The rows of the `Z` picture from entry `32` (kernel computation). -/
theorem rowsZ_32 :
    (measXSigsZ.drop 32).map (fun x => rowOf ((measSSpec true).dcd .Z) x measXSigsZ) =
      rowsZ.drop 32 := by
  decide +kernel

/-- **The rows of the decision** of the `Z` picture. -/
theorem rowsZ_eq : (measSSpec true).rows .Z measXSigsZ = rowsZ := by
  have h :=
    map_drop_chain (a := 0) (m := 32) (rowsZ_32) rowsZ_0
  simp only [List.drop_zero] at h
  exact h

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
    sweepWith effX_80 ((((measSSpec true).steps .X).drop 0).take 152) =
      (effX_0, (tabX.drop 0).take 80) := by
  decide +kernel

/-- The sweep of the `X` picture from the location `80` (kernel computation). -/
theorem sweepX_80 :
    sweepWith ((List.range 140).map fun b => fsig ((measSSpec true).feats .X) (2 ^ b))
      (((measSSpec true).steps .X).drop 152) =
      (effX_80, tabX.drop 80) := by
  decide +kernel

/-- **The sweep of the `X` picture**. -/
theorem sweepX_eq : (measSSpec true).sigSweep .X = (effX_0, tabX) := by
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
    sweepWith effZ_80 ((((measSSpec true).steps .Z).drop 0).take 152) =
      (effZ_0, (tabZ.drop 0).take 80) := by
  decide +kernel

/-- The sweep of the `Z` picture from the location `80` (kernel computation). -/
theorem sweepZ_80 :
    sweepWith ((List.range 140).map fun b => fsig ((measSSpec true).feats .Z) (2 ^ b))
      (((measSSpec true).steps .Z).drop 152) =
      (effZ_80, tabZ.drop 80) := by
  decide +kernel

/-- **The sweep of the `Z` picture**. -/
theorem sweepZ_eq : (measSSpec true).sigSweep .Z = (effZ_0, tabZ) := by
  have h :=
    sweepWith_drop_chain (a := 0) (m := 152) (b := 0) (k := 80) (sweepZ_80) sweepZ_0
  simp only [List.drop_zero] at h
  exact h

/-- The zero signature is not decided incorrect in the `X` picture. -/
theorem flX :
    (measSSpec true).fl .X (vals ((measSSpec true).feats .X) 0) = false := by
  decide +kernel

/-- The input errors of the `X` picture have signature `0`. -/
theorem inX :
    ((List.range 7).all fun b => getE effX_0 b == 0) = true := by
  decide +kernel

/-- The zero signature is not decided incorrect in the `Z` picture. -/
theorem flZ :
    (measSSpec true).fl .Z (vals ((measSSpec true).feats .Z) 0) = false := by
  decide +kernel

/-- The input errors of the `Z` picture have signature `0`. -/
theorem inZ :
    ((List.range 7).all fun b => getE effZ_0 b == 0) = true := by
  decide +kernel

/-- **The signatures of the `X` picture are listed** (kernel computation). -/
theorem memX_eq : (tabX.all (fun e => (span e.2).all fun v => measXSigsX.contains v)) = true := by
  decide +kernel

/-- **The signatures of the `Z` picture are listed** (kernel computation). -/
theorem memZ_eq : (tabZ.all (fun e => (span e.2).all fun v => measXSigsZ.contains v)) = true := by
  decide +kernel

/-- The masks of the locations from `0` (kernel computation). -/
theorem masks_0 :
    List.zipWith
      (fun x z => masksOf rowsX rowsZ measXSigsX measXSigsZ x.2 z.2)
      ((tabX.drop 0).take 80) ((tabZ.drop 0).take 80) =
        (masks.drop 0).take 80 := by
  decide +kernel

/-- The masks of the locations from `80` (kernel computation). -/
theorem masks_80 :
    List.zipWith
      (fun x z => masksOf rowsX rowsZ measXSigsX measXSigsZ x.2 z.2)
      (tabX.drop 80) (tabZ.drop 80) = masks.drop 80 := by
  decide +kernel

/-- **The masks of the locations**. -/
theorem masks_eq :
    List.zipWith (fun x z => masksOf rowsX rowsZ measXSigsX measXSigsZ x.2 z.2) tabX tabZ =
      masks := by
  have h :=
    zipWith_drop_chain (a := 0) (m := 80) (masks_80) masks_0
  simp only [List.drop_zero] at h
  exact h

/-- No single location is malignant (kernel computation). -/
theorem singles : (masks.all fun x => !maskTest x x) = true := by
  decide +kernel

/-- The malignant pairs with their first location from `0` (kernel computation). -/
theorem pairs_0 : headCount maskTest 50 (masks.drop 0) = 178 := by
  decide +kernel

/-- The malignant pairs with their first location from `50` (kernel computation). -/
theorem pairs_50 : pairCount maskTest (masks.drop 50) = 399 := by
  decide +kernel

/-- **The number of malignant pairs**. -/
theorem pairs_eq : pairCount maskTest masks = 577 := by
  have h :=
    pairCount_drop_chain (a := 0) (m := 50) (pairs_50) pairs_0
  simp only [List.drop_zero] at h
  exact h

end MeasSX

/-- The count certificate of the `X`-measurement exRec with switch locations. -/
theorem check_measSX : (measSSpec true).check measXSigsX measXSigsZ 577 = true :=
  Spec.check_of MeasSX.rowsX_eq MeasSX.rowsZ_eq MeasSX.sweepX_eq MeasSX.sweepZ_eq MeasSX.inX
    MeasSX.inZ MeasSX.flX MeasSX.flZ MeasSX.memX_eq MeasSX.memZ_eq MeasSX.masks_eq MeasSX.singles
    MeasSX.pairs_eq

open scoped Classical in
/-- **The `X`-measurement exRec with switch locations has `577` malignant pairs** of
locations among its `163`. -/
theorem card_measSX :
    ((range 163 ×ˢ range 163).filter fun q =>
      q.1 < q.2 ∧ (measSSpec true).IsMalignant {q.1, q.2}).card = 577 := by
  have h := Spec.card_malignantPairs (struct_measS true) check_measSX
  rwa [n_measSSpec] at h

end OneBlock

end AGP
