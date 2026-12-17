/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BivariateBicycle
import FTQCLean.Stabilizer.SyndromeSearch

/-!
# The search for the `[[90, 8, 10]]` bivariate bicycle code: data

The bivariate bicycle code with `ℓ = 15`, `m = 3`, `A = x⁹ + y + y²` and `B = 1 + x² + x⁷`
(Bravyi et al., Nature 2024, Table 1). This file numbers the qubits in the order of the search
(the group elements `(i, j)` by `i + 5j` from the origin, with the two qubits of each in turn), and
defines the code of a vector: its `Z`-syndrome (45 bits) followed by the vector itself (90
bits). The search `SyndromeSearch.searchG` runs from the two qubits of the origin; its tree is
split at the leaves of an oracle, and the chunks of leaves are checked in
`FTQCLean.Stabilizer.BB90.Chunk0` and the following files.
-/

open Matrix

namespace BB90

/-- Support of `A = x⁹ + y + y²` in `ZMod 15 × ZMod 3`. -/
def A : Finset (ZMod 15 × ZMod 3) :=
  {(9, 0), (0, 1), (0, 2)}

/-- Support of `B = 1 + x² + x⁷` in `ZMod 15 × ZMod 3`. -/
def B : Finset (ZMod 15 × ZMod 3) :=
  {(0, 0), (2, 0), (7, 0)}

/-- The position of the group elements in the order of the search. -/
def diagIndex : Fin 45 → Fin 45 :=
  ![0, 5, 15, 1, 7, 18, 2, 9, 21, 3, 11, 24, 4, 13, 27, 6, 16, 30, 8, 19, 32, 10, 22, 34, 12, 25,
    36, 14, 28, 38, 17, 31, 40, 20, 33, 41, 23, 35, 42, 26, 37, 43, 29, 39, 44]

/-- The group elements in the order of the search. -/
def diagOrder : Fin 45 → Fin 45 :=
  ![0, 3, 6, 9, 12, 1, 15, 4, 18, 7, 21, 10, 24, 13, 27, 2, 16, 30, 5, 19, 33, 8, 22, 36, 11, 25,
    39, 14, 28, 42, 17, 31, 20, 34, 23, 37, 26, 40, 29, 43, 32, 35, 38, 41, 44]

/-- The group elements numbered in the order of the search. -/
def diagPerm : Fin 45 ≃ Fin 45 where
  toFun := diagIndex
  invFun := diagOrder
  left_inv := by
    unfold Function.LeftInverse
    decide +kernel
  right_inv := by
    unfold Function.RightInverse Function.LeftInverse
    decide +kernel

/-- The two qubits of each group element in turn. -/
def interleave : Fin 90 ≃ Fin 90 where
  toFun i := ⟨if i.val < 45 then 2 * i.val else 2 * (i.val - 45) + 1, by split_ifs <;> omega⟩
  invFun j := ⟨if j.val % 2 = 0 then j.val / 2 else 45 + j.val / 2, by split_ifs <;> omega⟩
  left_inv i := by
    ext
    dsimp only
    split_ifs <;> omega
  right_inv j := by
    ext
    dsimp only
    split_ifs <;> omega

/-- The qubits numbered in the order of the search. -/
def qubitEquiv : ((ZMod 15 × ZMod 3) ⊕ (ZMod 15 × ZMod 3)) ≃ Fin 90 :=
  ((Equiv.sumCongr ((gridEquiv 15 3).trans diagPerm) ((gridEquiv 15 3).trans diagPerm)).trans
    finSumFinEquiv).trans interleave

/-- The rows of the code: the `Z`-checks, then the qubits. -/
def kFin : Matrix (Fin 135) (Fin 90) F2 :=
  Matrix.of fun r q => if h : r.val < 45 then
    bbHZ 15 3 A B ((gridEquiv 15 3).symm ⟨r.val, h⟩) (qubitEquiv.symm q)
  else if r.val = q.val + 45 then 1 else 0

/-- The code of a vector: its `Z`-syndrome and the vector itself, in binary. -/
def code (u : Fin 90 → F2) : ℕ := (SyndromePacking.bitmask 135).enc (kFin *ᵥ u)

theorem code_add (u v : Fin 90 → F2) : code (u + v) = code u ^^^ code v := by
  rw [code, Matrix.mulVec_add, ← (SyndromePacking.bitmask 135).add_enc]
  rfl

/-- The codes of the single qubits. -/
def colCode : Fin 90 → ℕ :=
  ![35734144679937, 70368744439814, 145135669084168, 281474978807856, 562951027163201,
    1125899923620224, 2251808403620360, 4503599761591296, 9007267974221888, 18014399583248384,
    36029896564146178, 72057594038452229, 144115737831703040, 288230384741842944,
    576469548664881168, 1152921504611041320, 2305847407260471296, 4611686087148437504,
    9223372039002259586, 18446744073743106368, 36893488147421233153, 73786976844606603264,
    147573952606856283152, 295147905179621263872, 590295810358722691080, 1180591625115558477824,
    2361183241572261568640, 4722366482871792717824, 9444732965739426742336,
    18889465931479386161153, 37778931865156252073988, 75557863725914324467715,
    151115727452928158532608, 302231454903674473709568, 604462909807315677872640,
    1208925819614635617157128, 2417851639246851072327712, 4835703278458516707213336,
    9671406556925829491204096, 19342813113834204235563008, 38685626227668142314754048,
    77371252455336318720802880, 154742504910672538657358084, 309485009821345068791890112,
    618970019642690137453821954, 1237940039285381374421237760, 2475880078570760619591499776,
    4951760157141521511913357824, 9903520314283042233552734240, 19807040628566084398922860032,
    39614081257132168796806053904, 79228162514264346389720858624, 158456325028528675745433911296,
    316912650057057353672710688768, 633825300114114701023229526272,
    1267650600228229401500998184960, 2535301200456458802993679040640,
    5070602400912917605987483910146, 10141204801825835216440393728000,
    20282409603651670450335530385408, 40564819207303340850093525960704,
    81129638414606681695823364980736, 162259276829213363391580191327232,
    324518553658426726783161389285392, 649037107316853453583904228261888,
    1298074214633706907132898960998400, 2596148429267413814265265612922880,
    5192296858534827628530539278893184, 10384593717069655257060992666959876,
    20769187434139310514124184346427392, 41538374868278621028244110220263424,
    83076749736557242056488284864906240, 166153499473114484112975882603200544,
    332306998946228968225969357306462208, 664613997892457936451904646832193536,
    1329227995784915872903809809059422208, 2658455991569831745807614121105948928,
    5316911983139663491615228241524031492, 10633823966279326983230465415778926592,
    21267647932558653966460934954718134272, 42535295865117307932921825933333104640,
    85070591730234615865843651861163278368, 170141183460469231731687303750780731392,
    340282366920938463463374607457538015488, 680564733841876926926749215142709428224,
    1361129467683753853853498429933231278080, 2722258935367507707706996861687529734144,
    5444517870735015415413993720557558841344, 10889035741470030830827987455683655106560,
    21778071482940061661655974888827305197568]

theorem code_single (i : Fin 90) : code (Pi.single i 1) = colCode i := by
  rw [code, Matrix.mulVec_single_one]
  revert i
  decide +kernel

/-- The masks of the search: the checks whose qubits all come before the qubit. -/
def searchMasks : Fin 90 → ℕ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 1, 1, 1, 1, 1, 9, 9, 9, 9, 9, 9, 73, 73, 73, 73, 73, 73, 585, 585, 585, 585, 585, 585,
    4681, 4681, 4683, 4683, 4683, 4683, 37451, 37451, 37467, 37467, 299611, 299611, 299739,
    299739, 2396891, 2396891, 2397915, 2397915, 52729563, 53253851, 53262043, 53262043, 455915231,
    460109535, 460175071, 527283935, 3748509439, 4285380351, 30055184383, 34350151679,
    240508583935, 2473892626431, 4123160084479, 21990232424447]

/-- The qubits of the search: masks and codes. -/
def searchList : List (ℕ × ℕ) :=
  [(0, 35734144679937), (0, 70368744439814), (0, 145135669084168), (0, 281474978807856),
    (0, 562951027163201), (0, 1125899923620224), (0, 2251808403620360), (0, 4503599761591296),
    (0, 9007267974221888), (0, 18014399583248384), (0, 36029896564146178), (0, 72057594038452229),
    (0, 144115737831703040), (0, 288230384741842944), (0, 576469548664881168),
    (0, 1152921504611041320), (0, 2305847407260471296), (0, 4611686087148437504),
    (0, 9223372039002259586), (0, 18446744073743106368), (0, 36893488147421233153),
    (0, 73786976844606603264), (0, 147573952606856283152), (0, 295147905179621263872),
    (0, 590295810358722691080), (0, 1180591625115558477824), (0, 2361183241572261568640),
    (0, 4722366482871792717824), (0, 9444732965739426742336), (0, 18889465931479386161153),
    (0, 37778931865156252073988), (0, 75557863725914324467715), (1, 151115727452928158532608),
    (1, 302231454903674473709568), (1, 604462909807315677872640), (1, 1208925819614635617157128),
    (1, 2417851639246851072327712), (1, 4835703278458516707213336),
    (9, 9671406556925829491204096), (9, 19342813113834204235563008),
    (9, 38685626227668142314754048), (9, 77371252455336318720802880),
    (9, 154742504910672538657358084), (9, 309485009821345068791890112),
    (73, 618970019642690137453821954), (73, 1237940039285381374421237760),
    (73, 2475880078570760619591499776), (73, 4951760157141521511913357824),
    (73, 9903520314283042233552734240), (73, 19807040628566084398922860032),
    (585, 39614081257132168796806053904), (585, 79228162514264346389720858624),
    (585, 158456325028528675745433911296), (585, 316912650057057353672710688768),
    (585, 633825300114114701023229526272), (585, 1267650600228229401500998184960),
    (4681, 2535301200456458802993679040640), (4681, 5070602400912917605987483910146),
    (4683, 10141204801825835216440393728000), (4683, 20282409603651670450335530385408),
    (4683, 40564819207303340850093525960704), (4683, 81129638414606681695823364980736),
    (37451, 162259276829213363391580191327232), (37451, 324518553658426726783161389285392),
    (37467, 649037107316853453583904228261888), (37467, 1298074214633706907132898960998400),
    (299611, 2596148429267413814265265612922880), (299611, 5192296858534827628530539278893184),
    (299739, 10384593717069655257060992666959876), (299739, 20769187434139310514124184346427392),
    (2396891, 41538374868278621028244110220263424),
    (2396891, 83076749736557242056488284864906240),
    (2397915, 166153499473114484112975882603200544),
    (2397915, 332306998946228968225969357306462208),
    (52729563, 664613997892457936451904646832193536),
    (53253851, 1329227995784915872903809809059422208),
    (53262043, 2658455991569831745807614121105948928),
    (53262043, 5316911983139663491615228241524031492),
    (455915231, 10633823966279326983230465415778926592),
    (460109535, 21267647932558653966460934954718134272),
    (460175071, 42535295865117307932921825933333104640),
    (527283935, 85070591730234615865843651861163278368),
    (3748509439, 170141183460469231731687303750780731392),
    (4285380351, 340282366920938463463374607457538015488),
    (30055184383, 680564733841876926926749215142709428224),
    (34350151679, 1361129467683753853853498429933231278080),
    (240508583935, 2722258935367507707706996861687529734144),
    (2473892626431, 5444517870735015415413993720557558841344),
    (4123160084479, 10889035741470030830827987455683655106560),
    (21990232424447, 21778071482940061661655974888827305197568)]

theorem searchList_eq :
    searchList = List.ofFn fun i => (searchMasks i, code (Pi.single i 1)) := by
  simp only [code_single]
  decide +kernel

theorem searchList_valid : SyndromeSearch.Valid searchList = true := by decide +kernel

/-- The bits of the syndrome. -/
def synMask : ℕ := 35184372088831

theorem searchList_bound : ∀ p ∈ searchList,
    p.1 &&& synMask = p.1 ∧ SyndromeSearch.pop 45 (p.2 &&& synMask) ≤ 3 := by
  decide +kernel

/-- The `X`-checks through the origin, as sets of qubits in binary. -/
def allowed : List ℕ :=
  [75557935783508900315169, 37778934115032927045633, 154751968090382349509854209,
    9007200362103810, 4432423288866, 295152426371168346114]

/-- The leaf test: a vector with zero syndrome that is not an `X`-check through the origin. -/
def bad (c : ℕ) : Bool := (c &&& synMask).beq 0 && !allowed.contains (c >>> 45)

/-- The splitting of the search tree from qubit `0`: the nodes split (`true`) and the leaves
(`false`). -/
def oracle0 : List Bool :=
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, false, false, false, false, false,
    false, false, false, false, false, true, true, true, true, true, true, true, true, true, true,
    true, true, true, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, true, true, true, false, false, false, false, true, true,
    true, true, false, false, false, false, false, false, true, true, true, true, true, true,
    false, true, true, true, true, false, false, false, false, false, false, false, false, false,
    false, true, true, true, true, true, false, false, false, false, false, false, true, true,
    true, true, true, true, true, true, true, false, false, true, true, true, true, false, false,
    false, false, false, false, false, false, false, false, false, false, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, true, true, true,
    true, true, true, true, true, true, true, true, true, false, false, false, false, false,
    false, false, false, false, false, false, false, false, true, true, true, true, false, false,
    false, false, false, true, true, true, true, true, true, true, true, true, true, true, false,
    false, false, false, false, false, false, false, false, false, false, false, true, true, true,
    true, true, true, true, true, true, true, true, true, false, false, false, false, false,
    false, false, false, false, false, true, true, true, true, false, false, false, false, false,
    false, false, true, true, true, true, true, true, true, true, true, true, true, false, false,
    false, false, false, false, false, false, true, false, false, false, false, false, true, true,
    true, true, true, true, true, true, true, false, false, false, false, false, false, false,
    false, false, false, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, false, true, true, true, false, false, false, false, false, false, false,
    false, false, false, false, false, true, true, false, false, false, false, false, false,
    false, false, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, false, false, false, false, false, false, false, false, false, false, true,
    true, true, true, true, false, false, false, false, false, false, false, false, false, false,
    false, false, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, false, true, true, true, false, false, false, false, false, false,
    false, false, false, false, false, false, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, true,
    true, true, true, true, true, false, false, false, false, false, false, false, false, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    true, true, true, true, false, false, false, false, false, false, false, false, false, true,
    false, false, false, false, true, true, false, false, false, true, true, true, true, true,
    true, true, true, true, true, true, true, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, true, false, false, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    true, true, true, true, true, true, true, true, true, false, false, false, false, false,
    false, false, false, false, false, true, true, true, true, true, true, false, false, false,
    false, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    false, false, false, false, false, false, false, false, false, false, false, false, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, true, true, false, false, false, false, false, false, false, false, false, false,
    false, false, false, true, false, false, false, false, false, false, false, false, false,
    true, true, true, true, true, true, false, false, false, false, false, false, false, true,
    true, true, true, true, true, true, true, true, true, false, false, false, false, false,
    false, false, false, false, false, false, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, false, false, false,
    false, false, false, false, false, false, false, true, true, true, true, true, true, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    true, true, true, true, true, true, true, false, false, false, false, false, false, false,
    false, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, true, true, true, true, true, true,
    true, true, true, true, true, true, false, false, false, false, false, false, false, false,
    false, false, true, true, true, true, true, true, false, false, false, false, false, false,
    false, false, false, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, false, false, false, false, false,
    false, false, false, false, false, true, true, true, false, false, false, false, false, false,
    false, false, false, false, false, true, true, true, true, true, true, true, true, false,
    false, false, false, false, false, false, false, false, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, false, false, false, false, false, false, false, false, false, false, false, false,
    true, true, true, true, true, true, true, true, false, false, false, false, false, false,
    false, false, false, true, true, true, true, true, false, false, false, false, false, false,
    false, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, false, true,
    true, true, false, false, false, false, false, false, false, false, false, false, false,
    false, true, true, true, true, true, true, true, true, false, false, false, false, false,
    false, false, false, false, false, true, true, true, true, true, true, true, false, false,
    false, false, false, false, false, false, false, false, false, true, false, false, false,
    true, true, true, true, true, true, true, true, false, false, false, false, false, false,
    false, false, false, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, true, true, true, true, true, true, true, true, false, false,
    false, false, false, false, false, false, false, true, true, true, true, true, false, false,
    false, false, false, false, true, true, true, false, false, false, false, true, true, true,
    true, true, false, false, false, false, false, false, true, false, false, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, false, false, false, false, false, false, false, false, false, false, false, true, true,
    true, true, false, false, false, false, false, false, false, false, false, false, false, true,
    true, true, true, true, false, false, false, false, false, false, false, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, true, true, false, false, false, false, false, true, true, true, true, true, false,
    false, false, false, false, false, true, true, true, true, true, true, false, false, false,
    false, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, true, true, true, true, true, true, true, true, false,
    false, false, false, false, false, false, false, false, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, true, true, true, true, true, true, true, true, false, false, false, false, false,
    false, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, false, false, false, false, false, false, false, false, true, true, true,
    true, true, true, true, false, false, false, false, false, false, false, false, false, false,
    false, false, true, false, false, true, true, true, true, true, true, false, false, false,
    false, false, false, false, false, true, true, true, true, true, true, true, true, false,
    false, false, false, false, false, false, false, false, true, true, true, true, true, true,
    true, true, true, true, true, true, true, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, true,
    true, true, true, true, true, true, true, true, true, true, false, false, false, false, false,
    false, false, false, false, false, false, false, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, true, true, true, true, true, true, true, true, true, true, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, true,
    true, true, true, false, false, false, false, false, true, true, true, true, true, true,
    false, false, false, false, false, false, false, true, true, false, false, false, true, true,
    true, true, true, true, true, true, true, true, true, true, false, false, false, false, false,
    false, false, false, false, false, false, false, false, true, true, false, false, false, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, false,
    true, true, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, true, true, true, true,
    true, false, false, false, false, false, false, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, true, true, false,
    false, false, true, false, false, false, true, true, true, false, false, false, false, true,
    true, true, true, false, false, false, false, false, true, true, true, true, true, true, true,
    true, true, true, true, true, true, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, true, true, true, true, true, true, true, true,
    true, true, true, true, true, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, true, true, true, true, true, true, true, true, false,
    false, false, false, false, false, false, false, false, true, true, true, true, true, true,
    true, true, true, false, false, false, false, false, false, false, false, false, false]

/-- The states of the search from qubit `0` at the leaves of the splitting. -/
def frontier0 : List (ℕ × ℕ × ℕ) :=
  (SyndromeSearch.expandS 3 synMask (searchList.drop 1) 1 oracle0 (colCode 0) 8).1

theorem frontier0_drop : frontier0.drop 1081 = [] := by decide +kernel

/-- The splitting of the search tree from qubit `1`: the nodes split (`true`) and the leaves
(`false`). -/
def oracle1 : List Bool :=
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, false, false, false,
    false, false, false, true, false, false, false, false, true, true, false, false, false, false,
    false, false, true, true, true, true, false, false, false, false, false, false, true, true,
    true, true, true, true, true, true, true, false, false, false, false, false, false, false,
    false, false, false, true, true, false, true, true, false, false, false, false, false, true,
    true, true, true, true, false, false, false, false, false, false, true, true, true, true,
    true, true, true, true, true, true, false, false, false, false, false, false, false, false,
    false, false, false, true, true, true, true, true, true, true, true, false, false, false,
    false, false, false, false, false, false, true, true, true, true, true, true, true, true,
    true, false, false, false, false, false, false, false, false, false, false, true, true, true,
    true, true, true, true, true, true, false, false, false, false, false, false, false, false,
    false, false, true, true, true, true, true, true, true, true, true, true, true, false, false,
    false, false, false, false, false, false, false, false, false, false, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, true, true, true, true, true, true, true, true, true, true,
    true, false, true, false, false, false, false, false, false, false, false, false, false,
    false, false, true, true, true, true, true, true, true, true, true, false, false, false,
    false, false, false, false, false, false, false, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, true, true, true, true, true, true, true, false, false, false, false, false,
    false, false, false, false, true, false, false, false, true, false, false, true, true, true,
    true, true, false, false, false, false, false, false, false, true, true, true, false, false,
    false, false, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, true, true, true, true, true, true, true, true, false, false, false, false,
    false, false, false, false, false, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    true, true, false, false, false, false, false, false, false, false, false, true, true, true,
    true, true, true, true, true, true, false, false, false, false, false, false, false, false,
    false, false, true, false, false, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, false, false, false, false, false, false, false, true, true,
    true, true, true, true, false, false, false, false, false, false, false, false, false, false,
    false, false, true, true, true, false, false, false, false, false, false, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, true, true, true, true, true, true, false, false, false, false,
    false, false, false, false, true, true, false, false, false, false, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, true, true, true, true, true, true, true, true, false, false, false, false,
    false, false, false, false, false, false, true, true, true, true, true, true, false, false,
    false, false, false, false, false, false, false, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, true, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, true, true, true,
    true, true, false, false, false, false, false, false, false, true, true, false, false, false,
    true, true, true, true, true, true, true, true, true, true, true, true, false, false, false,
    false, false, false, false, false, false, false, false, false, false, true, true, true, true,
    true, true, false, false, false, false, false, false, false, false, true, true, true, true,
    true, true, false, false, false, false, false, false, false, true, true, true, true, false,
    false, false, false, false, true, true, true, true, false, false, false, false, false, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, true, true, true, true, true, false, false, false, false, false,
    false, false, false, true, true, true, false, false, false, false, true, true, true, true,
    false, false, false, false, false, false, true, true, true, true, true, true, true, true,
    false, false, false, false, false, false, false, false, false, true, true, false, false,
    false, true, true, true, true, true, true, true, true, true, true, false, false, false, false,
    false, false, false, false, false, false, false, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, true, true, true, true, true, true,
    false, false, false, false, false, false, false, true, true, true, true, true, true, true,
    true, true, true, true, false, false, false, false, false, false, false, false, false, false,
    false, false, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, true, true, true, true, true, true, true, false, false, false, false,
    false, false, false, false, true, true, true, true, true, true, true, true, true, false,
    false, false, false, false, false, false, false, false, false, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, true,
    true, true, true, true, true, true, true, false, false, false, false, false, false, false,
    false, false, false, true, true, true, true, true, false, false, false, false, false, false,
    false, false, false, false, true, true, true, true, true, true, true, false, false, false,
    false, false, false, false, false, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, false, false, false, false, false, false, false, false, false, false, true, false,
    false, false, true, true, true, true, true, true, false, false, false, false, false, false,
    false, false, false, false, false, true, true, true, true, true, false, false, false, false,
    false, false, true, true, true, true, true, true, true, true, true, false, false, false,
    false, false, false, false, false, false, false, false, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    true, true, true, true, true, true, true, false, false, false, false, false, false, false,
    false, false, true, true, true, true, true, true, false, false, false, false, false, false,
    false, false, false, false, false, true, true, true, true, true, true, false, false, false,
    false, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, true, false, false, false, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, false, true, false, false, false, false, false, false, false, false, false, false, true,
    true, true, false, false, false, false, false, true, false, false, true, true, true, false,
    false, false, false, false, true, true, true, true, true, false, false, false, false, false,
    false, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, true, true, true, false,
    false, false, false, true, false, false, true, false, false, true, true, true, false, false,
    false, false, false, true, true, true, true, true, true, true, false, false, false, false,
    false, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, true, true, true, true, true, true,
    true, false, false, false, false, false, false, false, false, true, true, true, true, false,
    false, false, false, false, true, true, true, true, true, true, true, true, false, false,
    false, false, false, false, false, false, false, true, true, true, true, true, true, false,
    false, false, false, false, false, false, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, true, true, true, true, true, true, true, true,
    true, false, false, false, false, false, false, false, false, false, false, true, false,
    false, true, true, false, false, false, true, true, true, true, true, true, true, true, false,
    false, false, false, false, false, false, false, false, false, false, true, true, true, true,
    false, false, false, false, false, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, true, true, true, true, true,
    false, false, false, false, false, false, false, true, true, false, false, false, true, true,
    true, false, false, false, false, true, true, true, true, true, false, false, false, false,
    false, false, false, false, true, true, true, true, true, true, true, false, false, false,
    false, false, false, false, false, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, true, false, false, false, true, true, true,
    true, true, true, true, false, false, false, false, false, false, false, false, false, true,
    true, true, true, true, true, true, true, true, true, false, false, false, false, false,
    false, false, false, false, false, false, false, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, false, false, false, false, true, true, true, true, false, false, false,
    false, false, false, false, false, false, false, true, true, true, false, false, false, false,
    false, true, true, true, true, true, false, false, false, false, false, false, true, true,
    true, true, true, true, true, true, false, false, false, false, false, false, false, false,
    false, false, false, false, true, true, true, true, false, false, false, false, false, true,
    true, true, true, true, true, true, true, true, true, true, true, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, true, true, true,
    true, true, true, true, true, true, false, false, false, false, false, false, false, false,
    false, false, true, true, true, true, true, true, true, true, true, true, true, true, false,
    false, false, false, false, false, false, false, false, false, false, false, false, true,
    true, true, true, true, true, true, true, true, true, true, false, false, false, false, false,
    false, false, false, false, false, false, false, false, true, true, true, true, true, true,
    true, true, true, true, true, false, false, false, false, false, false, false, false, false,
    false, false, false]

/-- The states of the search from qubit `1` at the leaves of the splitting. -/
def frontier1 : List (ℕ × ℕ × ℕ) :=
  (SyndromeSearch.expandS 3 synMask (searchList.drop 2) 2 oracle1 (colCode 1) 8).1

theorem frontier1_drop : frontier1.drop 1098 = [] := by decide +kernel

end BB90
