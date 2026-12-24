/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CNOTAligned

/-!
# The rows of the decision of the aligned `CNOT` exRec, `X` picture

The rows of the decision of the `X` picture of the aligned `CNOT` exRec
(`AGP.OneBlock.cnotASpec`) on its signature list, a piece of its count certificate, checked in
segments of `8` rows.

**Scope restriction (switch location):** this is the `CNOT` exRec of AGP's gadgets with a switch
location after every verification, not AGP's circuit.

## Main statements

* `AGP.OneBlock.CNOTA.rowsX_eq`: the rows of the decision of the `X` picture.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3.
-/

namespace AGP

open FrameCircuit MaskCount

namespace OneBlock

namespace CNOTA

/-- The rows of the decision of the `X` picture on `cnotASigsX`: bit `j` of entry `i` is
the decision on the sum of the signatures `i` and `j`. -/
def rowsX : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 137438953472, 281474976710656, 0, 0,
    0, 0, 0, 0, 0, 147573952589676412928, 309485009821345068724781056, 0, 0, 0, 0, 0, 0, 0,
    524288, 94888101276166032419257843712, 0, 94888061431144789186464186368, 0,
    94887423911453425703711670272, 0, 94877223598985722947455418368, 0,
    94714018609878930718491410432, 0, 1048576, 89317373737283675446111633408, 0,
    5756421030178585819431829504, 0, 147537923792657448960, 94888101226986724488372027392,
    147456858999364780032, 94888061381992502853342593024, 147132599826194104320,
    94887423862409225761646968832, 145835563133511401472, 94877223550373868569618284544,
    140647416362780590080, 94714018562996458597564547072, 119894829279857344512,
    89317373697318732352825851904, 36884480948164362240, 5756421017883758836710375424, 268435456,
    328845150588229302985886504455241728, 328845161131351557713752251009335296, 0,
    328845161131351656075276321036435456, 326248051420967445759749210677182464,
    326248061964085273323081287101054976, 0, 326248061964085371630561336965988352,
    321051951609923578254407696807624704, 321051962152970570536672809201958912, 0,
    321051962152970668627976778418225152, 310652146074317503820937272603181056,
    310652156616231129012017992740896768, 0, 310652156616231226238617639362494464,
    289822111230028361894531778947842048, 289822121753808103250210351843639296, 0,
    289822121753808197017992708086562816, 536870912, 248040341450233841697089098264608768,
    248040351374386390359462236997550080, 0, 248040351374386470291693956749066240,
    163989943207198317714810000512122880, 163989943846800627078752148490551296, 0,
    163989943846800651669062797253148672, 2595514603967299699564499813007360,
    327979989596695791147230751071666176, 2594088497042042941487816021901312,
    325383365798404592342585348427087872, 2588384069341015909181080857477120,
    320189167463190231900279115582799872, 2565566358536907779954140199780352,
    309796967830052159752033279340969984, 2474295515320475263046377568993280,
    288997356582034611495861559320641536, 2109212142454745195415327045844992,
    247337280660234808627657127982268416, 648878650991824924891124953251840,
    163773650963136685437121773506134016, 1730459043657417116330982268469248,
    1729508305658546539925266524798976, 1725705353078671382047284954923008,
    1710493533408885114453461152301056, 1649646105125169866767805571923968,
    1406250593982078004263661359595520, 432592802953556780041514120118272]

/-- The rows of the `X` picture from entry `0` (kernel computation). -/
theorem rowsX_0 :
    ((cnotASigsX.drop 0).take 8).map (fun x => rowOf (cnotASpec.dcd .X) x cnotASigsX) =
      (rowsX.drop 0).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `8` (kernel computation). -/
theorem rowsX_8 :
    ((cnotASigsX.drop 8).take 8).map (fun x => rowOf (cnotASpec.dcd .X) x cnotASigsX) =
      (rowsX.drop 8).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `16` (kernel computation). -/
theorem rowsX_16 :
    ((cnotASigsX.drop 16).take 8).map (fun x => rowOf (cnotASpec.dcd .X) x cnotASigsX) =
      (rowsX.drop 16).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `24` (kernel computation). -/
theorem rowsX_24 :
    ((cnotASigsX.drop 24).take 8).map (fun x => rowOf (cnotASpec.dcd .X) x cnotASigsX) =
      (rowsX.drop 24).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `32` (kernel computation). -/
theorem rowsX_32 :
    ((cnotASigsX.drop 32).take 8).map (fun x => rowOf (cnotASpec.dcd .X) x cnotASigsX) =
      (rowsX.drop 32).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `40` (kernel computation). -/
theorem rowsX_40 :
    ((cnotASigsX.drop 40).take 8).map (fun x => rowOf (cnotASpec.dcd .X) x cnotASigsX) =
      (rowsX.drop 40).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `48` (kernel computation). -/
theorem rowsX_48 :
    ((cnotASigsX.drop 48).take 8).map (fun x => rowOf (cnotASpec.dcd .X) x cnotASigsX) =
      (rowsX.drop 48).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `56` (kernel computation). -/
theorem rowsX_56 :
    ((cnotASigsX.drop 56).take 8).map (fun x => rowOf (cnotASpec.dcd .X) x cnotASigsX) =
      (rowsX.drop 56).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `64` (kernel computation). -/
theorem rowsX_64 :
    ((cnotASigsX.drop 64).take 8).map (fun x => rowOf (cnotASpec.dcd .X) x cnotASigsX) =
      (rowsX.drop 64).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `72` (kernel computation). -/
theorem rowsX_72 :
    ((cnotASigsX.drop 72).take 8).map (fun x => rowOf (cnotASpec.dcd .X) x cnotASigsX) =
      (rowsX.drop 72).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `80` (kernel computation). -/
theorem rowsX_80 :
    ((cnotASigsX.drop 80).take 8).map (fun x => rowOf (cnotASpec.dcd .X) x cnotASigsX) =
      (rowsX.drop 80).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `88` (kernel computation). -/
theorem rowsX_88 :
    ((cnotASigsX.drop 88).take 8).map (fun x => rowOf (cnotASpec.dcd .X) x cnotASigsX) =
      (rowsX.drop 88).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `96` (kernel computation). -/
theorem rowsX_96 :
    ((cnotASigsX.drop 96).take 8).map (fun x => rowOf (cnotASpec.dcd .X) x cnotASigsX) =
      (rowsX.drop 96).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `104` (kernel computation). -/
theorem rowsX_104 :
    ((cnotASigsX.drop 104).take 8).map (fun x => rowOf (cnotASpec.dcd .X) x cnotASigsX) =
      (rowsX.drop 104).take 8 := by
  decide +kernel

/-- The rows of the `X` picture from entry `112` (kernel computation). -/
theorem rowsX_112 :
    (cnotASigsX.drop 112).map (fun x => rowOf (cnotASpec.dcd .X) x cnotASigsX) =
      rowsX.drop 112 := by
  decide +kernel

/-- **The rows of the decision** of the `X` picture. -/
theorem rowsX_eq : cnotASpec.rows .X cnotASigsX = rowsX := by
  have h :=
    map_drop_chain (a := 0) (m := 8) (map_drop_chain (a := 8) (m := 8) (map_drop_chain (a := 16)
      (m := 8) (map_drop_chain (a := 24) (m := 8) (map_drop_chain (a := 32) (m := 8)
      (map_drop_chain (a := 40) (m := 8) (map_drop_chain (a := 48) (m := 8) (map_drop_chain (a :=
      56) (m := 8) (map_drop_chain (a := 64) (m := 8) (map_drop_chain (a := 72) (m := 8)
      (map_drop_chain (a := 80) (m := 8) (map_drop_chain (a := 88) (m := 8) (map_drop_chain (a :=
      96) (m := 8) (map_drop_chain (a := 104) (m := 8) (rowsX_112) rowsX_104) rowsX_96) rowsX_88)
      rowsX_80) rowsX_72) rowsX_64) rowsX_56) rowsX_48) rowsX_40) rowsX_32) rowsX_24) rowsX_16)
      rowsX_8) rowsX_0
  simp only [List.drop_zero] at h
  exact h

end CNOTA

end OneBlock

end AGP
