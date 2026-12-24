/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CNOTAligned

/-!
# The rows of the decision of the aligned `CNOT` exRec, `Z` picture

The rows of the decision of the `Z` picture of the aligned `CNOT` exRec
(`AGP.OneBlock.cnotASpec`) on its signature list, a piece of its count certificate, checked in
segments of `8` rows.

**Scope restriction (switch location):** this is the `CNOT` exRec of AGP's gadgets with a switch
location after every verification, not AGP's circuit.

## Main statements

* `AGP.OneBlock.CNOTA.rowsZ_eq`: the rows of the decision of the `Z` picture.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3.
-/

namespace AGP

open FrameCircuit MaskCount

namespace OneBlock

namespace CNOTA

/-- The rows of the decision of the `Z` picture on `cnotASigsZ`: bit `j` of entry `i` is
the decision on the sum of the signatures `i` and `j`. -/
def rowsZ : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 158456325028528675187087900672,
    10384593717069655257060992658440192, 0, 0, 0, 0, 0, 0, 0, 17592186044416, 1152921504606846976,
    0, 0, 0, 0, 0, 0, 0, 94578616251652180375010017280, 94578576259110043272844673024,
    94577938739626974296515018752, 94567738427960924918314434560, 94404533441808545721951977472,
    89317373584223272671213780992, 5446935858075150390768173056, 268435456, 104586249721494896640,
    0, 94578616188900430542113079296, 104585018268471787520, 0, 94578576196359032311761600512,
    104575166644286914560, 0, 94577938676881874309942870016, 104496353650807930880, 0,
    94567738365263112727829676032, 103865849702976061440, 0, 94404533379489035900166340608,
    536870912, 93057210597286871040, 0, 89317373528388946312841658368, 12352705274807582720, 0,
    5446935850663527225883623424, 25404959078920267714550409627013832769536, 0, 0,
    25404959078930501351810008654667185127424, 25404959078930501351893677671761689182208,
    25395654474076219048715853249531581825024, 0, 25395654474086452681400660732204822822912,
    25395654474086452681484328763999469436928, 25363752931188946604959340598159109783552, 0,
    25363752931199180166808658719361898381312, 25363752931199180166892318869582319190016,
    25236146475686112178498269534326406250496, 0, 25236146475696344606979694817758882562048,
    25236146475696344607063291917034764369920, 24725718382044735658680997621485241630720, 0,
    24725718382054949953275633089737874472960, 24725718382054949953358725784755979157504,
    22683946296059031328999328833118268293120, 0, 0, 22683946296068955481405903703852546260992,
    22683946296068955481480349485387076337664, 3627552211126906870755707567953424678912, 0,
    3627552211127236987922384350213264375808, 3627552211127236987932266523091764510720, 524288,
    942029190547604115134245053011066880, 0, 25404393861416172789340928107635378487296,
    942018098604852118126981956858019840, 0, 25395089263227289770129784543030708011008,
    941929363062836142068877187633643520, 0, 25363187773581342465123417393049318195200,
    941219478726708333604039033838632960, 0, 25235581744009108581979532394338579382272,
    935540404037685865885333803478548480, 0, 24725157057812527341756101889455787343872, 1048576,
    838184837940157847850386997305671680, 0, 22683443385166191386697193471654162857984,
    111263277745281979856117511214858240, 0, 3627485453160589818734470679706535460864,
    753623489189188872448118589239590912, 0, 0, 753614615634929573426845548839698432, 0,
    753543627200395931116202152643526656, 0, 752975719716759900917778336540786688, 0,
    748432459729801391917961463185014784, 0, 670547999366110302436220168466071552, 0, 0,
    89010630201570767894882708204027904, 0]

/-- The rows of the `Z` picture from entry `0` (kernel computation). -/
theorem rowsZ_0 :
    ((cnotASigsZ.drop 0).take 8).map (fun x => rowOf (cnotASpec.dcd .Z) x cnotASigsZ) =
      (rowsZ.drop 0).take 8 := by
  decide +kernel

/-- The rows of the `Z` picture from entry `8` (kernel computation). -/
theorem rowsZ_8 :
    ((cnotASigsZ.drop 8).take 8).map (fun x => rowOf (cnotASpec.dcd .Z) x cnotASigsZ) =
      (rowsZ.drop 8).take 8 := by
  decide +kernel

/-- The rows of the `Z` picture from entry `16` (kernel computation). -/
theorem rowsZ_16 :
    ((cnotASigsZ.drop 16).take 8).map (fun x => rowOf (cnotASpec.dcd .Z) x cnotASigsZ) =
      (rowsZ.drop 16).take 8 := by
  decide +kernel

/-- The rows of the `Z` picture from entry `24` (kernel computation). -/
theorem rowsZ_24 :
    ((cnotASigsZ.drop 24).take 8).map (fun x => rowOf (cnotASpec.dcd .Z) x cnotASigsZ) =
      (rowsZ.drop 24).take 8 := by
  decide +kernel

/-- The rows of the `Z` picture from entry `32` (kernel computation). -/
theorem rowsZ_32 :
    ((cnotASigsZ.drop 32).take 8).map (fun x => rowOf (cnotASpec.dcd .Z) x cnotASigsZ) =
      (rowsZ.drop 32).take 8 := by
  decide +kernel

/-- The rows of the `Z` picture from entry `40` (kernel computation). -/
theorem rowsZ_40 :
    ((cnotASigsZ.drop 40).take 8).map (fun x => rowOf (cnotASpec.dcd .Z) x cnotASigsZ) =
      (rowsZ.drop 40).take 8 := by
  decide +kernel

/-- The rows of the `Z` picture from entry `48` (kernel computation). -/
theorem rowsZ_48 :
    ((cnotASigsZ.drop 48).take 8).map (fun x => rowOf (cnotASpec.dcd .Z) x cnotASigsZ) =
      (rowsZ.drop 48).take 8 := by
  decide +kernel

/-- The rows of the `Z` picture from entry `56` (kernel computation). -/
theorem rowsZ_56 :
    ((cnotASigsZ.drop 56).take 8).map (fun x => rowOf (cnotASpec.dcd .Z) x cnotASigsZ) =
      (rowsZ.drop 56).take 8 := by
  decide +kernel

/-- The rows of the `Z` picture from entry `64` (kernel computation). -/
theorem rowsZ_64 :
    ((cnotASigsZ.drop 64).take 8).map (fun x => rowOf (cnotASpec.dcd .Z) x cnotASigsZ) =
      (rowsZ.drop 64).take 8 := by
  decide +kernel

/-- The rows of the `Z` picture from entry `72` (kernel computation). -/
theorem rowsZ_72 :
    ((cnotASigsZ.drop 72).take 8).map (fun x => rowOf (cnotASpec.dcd .Z) x cnotASigsZ) =
      (rowsZ.drop 72).take 8 := by
  decide +kernel

/-- The rows of the `Z` picture from entry `80` (kernel computation). -/
theorem rowsZ_80 :
    ((cnotASigsZ.drop 80).take 8).map (fun x => rowOf (cnotASpec.dcd .Z) x cnotASigsZ) =
      (rowsZ.drop 80).take 8 := by
  decide +kernel

/-- The rows of the `Z` picture from entry `88` (kernel computation). -/
theorem rowsZ_88 :
    ((cnotASigsZ.drop 88).take 8).map (fun x => rowOf (cnotASpec.dcd .Z) x cnotASigsZ) =
      (rowsZ.drop 88).take 8 := by
  decide +kernel

/-- The rows of the `Z` picture from entry `96` (kernel computation). -/
theorem rowsZ_96 :
    ((cnotASigsZ.drop 96).take 8).map (fun x => rowOf (cnotASpec.dcd .Z) x cnotASigsZ) =
      (rowsZ.drop 96).take 8 := by
  decide +kernel

/-- The rows of the `Z` picture from entry `104` (kernel computation). -/
theorem rowsZ_104 :
    ((cnotASigsZ.drop 104).take 8).map (fun x => rowOf (cnotASpec.dcd .Z) x cnotASigsZ) =
      (rowsZ.drop 104).take 8 := by
  decide +kernel

/-- The rows of the `Z` picture from entry `112` (kernel computation). -/
theorem rowsZ_112 :
    ((cnotASigsZ.drop 112).take 8).map (fun x => rowOf (cnotASpec.dcd .Z) x cnotASigsZ) =
      (rowsZ.drop 112).take 8 := by
  decide +kernel

/-- The rows of the `Z` picture from entry `120` (kernel computation). -/
theorem rowsZ_120 :
    ((cnotASigsZ.drop 120).take 8).map (fun x => rowOf (cnotASpec.dcd .Z) x cnotASigsZ) =
      (rowsZ.drop 120).take 8 := by
  decide +kernel

/-- The rows of the `Z` picture from entry `128` (kernel computation). -/
theorem rowsZ_128 :
    (cnotASigsZ.drop 128).map (fun x => rowOf (cnotASpec.dcd .Z) x cnotASigsZ) =
      rowsZ.drop 128 := by
  decide +kernel

/-- **The rows of the decision** of the `Z` picture. -/
theorem rowsZ_eq : cnotASpec.rows .Z cnotASigsZ = rowsZ := by
  have h :=
    map_drop_chain (a := 0) (m := 8) (map_drop_chain (a := 8) (m := 8) (map_drop_chain (a := 16)
      (m := 8) (map_drop_chain (a := 24) (m := 8) (map_drop_chain (a := 32) (m := 8)
      (map_drop_chain (a := 40) (m := 8) (map_drop_chain (a := 48) (m := 8) (map_drop_chain (a :=
      56) (m := 8) (map_drop_chain (a := 64) (m := 8) (map_drop_chain (a := 72) (m := 8)
      (map_drop_chain (a := 80) (m := 8) (map_drop_chain (a := 88) (m := 8) (map_drop_chain (a :=
      96) (m := 8) (map_drop_chain (a := 104) (m := 8) (map_drop_chain (a := 112) (m := 8)
      (map_drop_chain (a := 120) (m := 8) (rowsZ_128) rowsZ_120) rowsZ_112) rowsZ_104) rowsZ_96)
      rowsZ_88) rowsZ_80) rowsZ_72) rowsZ_64) rowsZ_56) rowsZ_48) rowsZ_40) rowsZ_32) rowsZ_24)
      rowsZ_16) rowsZ_8) rowsZ_0
  simp only [List.drop_zero] at h
  exact h

end CNOTA

end OneBlock

end AGP
