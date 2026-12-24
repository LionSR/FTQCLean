/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CNOTSwitch

/-!
# The rows of the decision of the `CNOT` exRec with switch locations, `X` picture

The rows of the decision of the `X` picture of the `CNOT` exRec with switch locations
(`AGP.OneBlock.cnotSSpec`) on its signature list, a piece of its count certificate, checked in
segments of `8` rows.

**Scope restriction (switch location):** this is the `CNOT` exRec of AGP's gadgets with a switch
location after every verification, not AGP's circuit.

## Main statements

* `AGP.OneBlock.CNOTS.rowsX_eq`: the rows of the decision of the `X` picture.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3.
-/

namespace AGP

open FrameCircuit MaskCount

namespace OneBlock

namespace CNOTS

/-- The rows of the decision of the `X` picture on `cnotSSigsX`: bit `j` of entry `i` is
the decision on the sum of the signatures `i` and `j`. -/
def rowsX : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 137438953472, 281474976710656, 0, 0,
    0, 0, 0, 0, 0, 309485009821345068724781056, 20282409603651670423947251286016, 0, 0, 0, 0, 0,
    0, 0, 524288, 221059976382755749536727040, 0, 221054811240371090700107776, 0,
    221013490317469900655820800, 0, 220682923798964702896193536, 0, 218038395109740411197849600,
    0, 1048576, 196882179430933764149084160, 0, 27632509342964608701300736, 0,
    147537923792657448960, 221059927203447818650910720, 147456858999364780032,
    221054762088084757578514432, 147132599826194104320, 221013441273269958591119360,
    145835563133511401472, 220682875187110325059059712, 140647416362780590080,
    218038348227268290270986240, 119894829279857344512, 196882139465990670863302656,
    36884480948164362240, 27632497048137625979846656, 49619060701034315401654322265361219584,
    49619060701078527278897044531236044800, 49619060701078527377258568601263144960,
    49600887644698276756799088893049700352, 49600887644742487601078187051351801856,
    49600887644742487699385667101216735232, 49538579943746524840229885936473735168,
    49538579943790727420583815153545379840, 49538579943790727518675119122761646080,
    49289348585342181234710430430263246848, 49289348585386317702798303794896568320,
    49289348585386317800024903441518166016, 48292418714946119298691458966168272896,
    48292418714989726865192068220916334592, 48292418714989726958959850577159258112,
    44304582609493956836404400331782356992, 44304582609533333176371909020910354432,
    44304582609533333256304140740661870592, 7085062912375408308516882825521135616,
    7085062912380934780877102968746278912, 7085062912380934805467413617508876288, 268435456,
    1839900762788289287371572369162240, 0, 49617956760620854305324621587814547456,
    1839879098837601793216761634488320, 0, 49599783717283185040002256994371108864,
    1839705787232101839978275757096960, 0, 49537476120318388159479828188091121664,
    1838319294388102214070388737966080, 0, 49288245593809684841469861561653788672,
    1827227351636105206807292584919040, 0, 48291322378578745202067983845365383168, 536870912,
    1637079761601870796582787104112640, 0, 44303600361676372053893959348647886848,
    217311089346253866906479514091520, 0, 7084932525727327028556959081037824000,
    1471920919714460659621609208807424, 0, 0, 1471903588546679540620866476834816, 0,
    1471764939204430588614924621053952, 0, 1470655744466438972567389774807040, 0,
    1461782186562506044187111004831744, 0, 1309664084916435935449091839885312, 0, 0,
    173848910162481747240727525457920, 0]

/-- The rows of the `X` picture from entry `0` (kernel computation). -/
theorem rowsX_0 :
    ((cnotSSigsX.drop 0).take 8).map (fun x => rowOf (cnotSSpec.dcd .X) x cnotSSigsX) =
      (rowsX.drop 0).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `8` (kernel computation). -/
theorem rowsX_8 :
    ((cnotSSigsX.drop 8).take 8).map (fun x => rowOf (cnotSSpec.dcd .X) x cnotSSigsX) =
      (rowsX.drop 8).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `16` (kernel computation). -/
theorem rowsX_16 :
    ((cnotSSigsX.drop 16).take 8).map (fun x => rowOf (cnotSSpec.dcd .X) x cnotSSigsX) =
      (rowsX.drop 16).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `24` (kernel computation). -/
theorem rowsX_24 :
    ((cnotSSigsX.drop 24).take 8).map (fun x => rowOf (cnotSSpec.dcd .X) x cnotSSigsX) =
      (rowsX.drop 24).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `32` (kernel computation). -/
theorem rowsX_32 :
    ((cnotSSigsX.drop 32).take 8).map (fun x => rowOf (cnotSSpec.dcd .X) x cnotSSigsX) =
      (rowsX.drop 32).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `40` (kernel computation). -/
theorem rowsX_40 :
    ((cnotSSigsX.drop 40).take 8).map (fun x => rowOf (cnotSSpec.dcd .X) x cnotSSigsX) =
      (rowsX.drop 40).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `48` (kernel computation). -/
theorem rowsX_48 :
    ((cnotSSigsX.drop 48).take 8).map (fun x => rowOf (cnotSSpec.dcd .X) x cnotSSigsX) =
      (rowsX.drop 48).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `56` (kernel computation). -/
theorem rowsX_56 :
    ((cnotSSigsX.drop 56).take 8).map (fun x => rowOf (cnotSSpec.dcd .X) x cnotSSigsX) =
      (rowsX.drop 56).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `64` (kernel computation). -/
theorem rowsX_64 :
    ((cnotSSigsX.drop 64).take 8).map (fun x => rowOf (cnotSSpec.dcd .X) x cnotSSigsX) =
      (rowsX.drop 64).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `72` (kernel computation). -/
theorem rowsX_72 :
    ((cnotSSigsX.drop 72).take 8).map (fun x => rowOf (cnotSSpec.dcd .X) x cnotSSigsX) =
      (rowsX.drop 72).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `80` (kernel computation). -/
theorem rowsX_80 :
    ((cnotSSigsX.drop 80).take 8).map (fun x => rowOf (cnotSSpec.dcd .X) x cnotSSigsX) =
      (rowsX.drop 80).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `88` (kernel computation). -/
theorem rowsX_88 :
    ((cnotSSigsX.drop 88).take 8).map (fun x => rowOf (cnotSSpec.dcd .X) x cnotSSigsX) =
      (rowsX.drop 88).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `96` (kernel computation). -/
theorem rowsX_96 :
    ((cnotSSigsX.drop 96).take 8).map (fun x => rowOf (cnotSSpec.dcd .X) x cnotSSigsX) =
      (rowsX.drop 96).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `104` (kernel computation). -/
theorem rowsX_104 :
    ((cnotSSigsX.drop 104).take 8).map (fun x => rowOf (cnotSSpec.dcd .X) x cnotSSigsX) =
      (rowsX.drop 104).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `112` (kernel computation). -/
theorem rowsX_112 :
    ((cnotSSigsX.drop 112).take 8).map (fun x => rowOf (cnotSSpec.dcd .X) x cnotSSigsX) =
      (rowsX.drop 112).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `120` (kernel computation). -/
theorem rowsX_120 :
    (cnotSSigsX.drop 120).map (fun x => rowOf (cnotSSpec.dcd .X) x cnotSSigsX) =
      rowsX.drop 120 := by
  decide +kernel

/-- **The rows of the decision** of the `X` picture. -/
theorem rowsX_eq : cnotSSpec.rows .X cnotSSigsX = rowsX := by
  have h :=
    map_drop_chain (a := 0) (m := 8) (map_drop_chain (a := 8) (m := 8) (map_drop_chain (a := 16)
      (m := 8) (map_drop_chain (a := 24) (m := 8) (map_drop_chain (a := 32) (m := 8)
      (map_drop_chain (a := 40) (m := 8) (map_drop_chain (a := 48) (m := 8) (map_drop_chain (a :=
      56) (m := 8) (map_drop_chain (a := 64) (m := 8) (map_drop_chain (a := 72) (m := 8)
      (map_drop_chain (a := 80) (m := 8) (map_drop_chain (a := 88) (m := 8) (map_drop_chain (a :=
      96) (m := 8) (map_drop_chain (a := 104) (m := 8) (map_drop_chain (a := 112) (m := 8)
      (rowsX_120) rowsX_112) rowsX_104) rowsX_96) rowsX_88) rowsX_80) rowsX_72) rowsX_64)
      rowsX_56) rowsX_48) rowsX_40) rowsX_32) rowsX_24) rowsX_16) rowsX_8) rowsX_0
  simp only [List.drop_zero] at h
  exact h

end CNOTS

end OneBlock

end AGP
