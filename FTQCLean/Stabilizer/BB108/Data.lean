/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BivariateBicycle
import FTQCLean.Stabilizer.SyndromeSearch

/-!
# The search for the `[[108, 8, 10]]` bivariate bicycle code: data

The bivariate bicycle code with `ℓ = 9`, `m = 6`, `A = x³ + y + y²` and `B = y³ + x + x²`
(Bravyi et al., Nature 2024, Table 1). This file numbers the qubits in the order of the search
(the group elements by antidiagonals from the origin, with the two qubits of each in turn), and
defines the code of a vector: its `Z`-syndrome (54 bits) followed by the vector itself (108
bits). The search `SyndromeSearch.searchG` runs from the two qubits of the origin; its tree is
split at the leaves of an oracle, and the chunks of leaves are checked in
`FTQCLean.Stabilizer.BB108.Chunk0` and the following files.
-/

open Matrix

namespace BB108

/-- Support of `A = x³ + y + y²` in `ZMod 9 × ZMod 6`. -/
def A : Finset (ZMod 9 × ZMod 6) :=
  {(3, 0), (0, 1), (0, 2)}

/-- Support of `B = y³ + x + x²` in `ZMod 9 × ZMod 6`. -/
def B : Finset (ZMod 9 × ZMod 6) :=
  {(0, 3), (1, 0), (2, 0)}

/-- The position of the group elements in the order of the search. -/
def diagIndex : Fin 54 → Fin 54 :=
  ![0, 1, 3, 6, 10, 15, 2, 4, 7, 11, 16, 21, 5, 8, 12, 17, 22, 27, 9, 13, 18, 23, 28, 33, 14, 19,
    24, 29, 34, 39, 20, 25, 30, 35, 40, 44, 26, 31, 36, 41, 45, 48, 32, 37, 42, 46, 49, 51, 38,
    43, 47, 50, 52, 53]

/-- The group elements in the order of the search. -/
def diagOrder : Fin 54 → Fin 54 :=
  ![0, 1, 6, 2, 7, 12, 3, 8, 13, 18, 4, 9, 14, 19, 24, 5, 10, 15, 20, 25, 30, 11, 16, 21, 26, 31,
    36, 17, 22, 27, 32, 37, 42, 23, 28, 33, 38, 43, 48, 29, 34, 39, 44, 49, 35, 40, 45, 50, 41,
    46, 51, 47, 52, 53]

/-- The group elements numbered in the order of the search. -/
def diagPerm : Fin 54 ≃ Fin 54 where
  toFun := diagIndex
  invFun := diagOrder
  left_inv := by
    unfold Function.LeftInverse
    decide +kernel
  right_inv := by
    unfold Function.RightInverse Function.LeftInverse
    decide +kernel

/-- The two qubits of each group element in turn. -/
def interleave : Fin 108 ≃ Fin 108 where
  toFun i := ⟨if i.val < 54 then 2 * i.val else 2 * (i.val - 54) + 1, by split_ifs <;> omega⟩
  invFun j := ⟨if j.val % 2 = 0 then j.val / 2 else 54 + j.val / 2, by split_ifs <;> omega⟩
  left_inv i := by
    ext
    dsimp only
    split_ifs <;> omega
  right_inv j := by
    ext
    dsimp only
    split_ifs <;> omega

/-- The qubits numbered in the order of the search. -/
def qubitEquiv : ((ZMod 9 × ZMod 6) ⊕ (ZMod 9 × ZMod 6)) ≃ Fin 108 :=
  ((Equiv.sumCongr ((gridEquiv 9 6).trans diagPerm) ((gridEquiv 9 6).trans diagPerm)).trans
    finSumFinEquiv).trans interleave

/-- The rows of the code: the `Z`-checks, then the qubits. -/
def kFin : Matrix (Fin 162) (Fin 108) F2 :=
  Matrix.of fun r q => if h : r.val < 54 then
    bbHZ 9 6 A B ((gridEquiv 9 6).symm ⟨r.val, h⟩) (qubitEquiv.symm q)
  else if r.val = q.val + 54 then 1 else 0

/-- The code of a vector: its `Z`-syndrome and the vector itself, in binary. -/
def code (u : Fin 108 → F2) : ℕ := (SyndromePacking.bitmask 162).enc (kFin *ᵥ u)

theorem code_add (u v : Fin 108 → F2) : code (u + v) = code u ^^^ code v := by
  rw [code, Matrix.mulVec_add, ← (SyndromePacking.bitmask 162).add_enc]
  rfl

/-- The codes of the single qubits. -/
def colCode : Fin 108 → ℕ :=
  ![18300271532703752, 36028865738440752, 72629340084371472, 144115325514809377,
    288511851128422913, 576465150349937664, 1154064996699734048, 2305843284091600899,
    4612248968380810242, 9223380832947800128, 18446744073709584449, 36893769622396010496,
    73789263279023980545, 147573953139432226822, 295149031079259670532, 590295827950891696320,
    1180591620717411369090, 2361183804384776163328, 4722366482869647315008,
    9444732965739303010305, 18889470505446952402946, 37778931864056673337356,
    75557865977714137104456, 151115727487013018927488, 302231454903657293807876,
    604462910933214494208000, 1208925819614629178908800, 2417851639229258358063106,
    4835703278458516833308672, 9671406556917034202955840, 19342813122982003538395140,
    38685626227670332613853208, 77371252459839866808565904, 154742504910742903106568960,
    309485009821345068724785672, 618970019644941937263271936, 1237940039285380274907529472,
    2475880078570760549799034884, 4951760157141521099865464832, 9903520314283042199746642048,
    19807040628566084406992961536, 39614081257132168848311586816, 79228162514273344792798691616,
    158456325028528815924576257536, 316912650057057350374175810576,
    633825300114119204347979022336, 1267650600228229401496703500800,
    2535301200456458802993407983624, 5070602400912917605987350757376,
    10141204801825835211973675974912, 20282409603651670423964465233920,
    40564819207303340847929936060416, 81129638414606681696339851476992,
    162259276829213363394876545433600, 324518553658426726783156020594720,
    649037107316853462573511295991808, 1298074214633706907132624082895872,
    2596148429267413814265248167755792, 5192296858534827628530496348127232,
    10384593717069655257060992759104000, 20769187434139310514122019744776192,
    41538374868278621028243973855002624, 83076749736557242056489042960187392,
    166153499473114484112978150278299648, 332306998946228968225987019235393536,
    664613997892457936452114636389482496, 1329227995784915872903807060281526272,
    2658455991569831745807614120566980640, 5316911983139663491615228241159192576,
    10633823966279326983230456482444084224, 21267647932558653966460912965695569920,
    42535295865117307932921825935413510144, 85070591730234615865843654061327384576,
    170141183460469231731687303922043584512, 340282366920938463463374677940098826240,
    680564733841876926926749359999104843776, 1361129467683753853853500685993652518912,
    2722258935367507707707010370254101544960, 5444517870735015415413993718908367011840,
    10889035741470030830827987437816985421824, 21778071482940061661655974875635585646592,
    43556142965880123323311949751279216033792, 87112285931760246646623899502610105761792,
    174224571863520493293247799005477643223040, 348449143727040986586495598151147309760512,
    696898287454081973172991196033455503704064, 1393796574908163946345982396553055753469952,
    2787593149816327892691964793369721567182848, 5575186299632655785383929568162095216721920,
    11150372599265311570767859136324206522925056, 22300745198530623141535718272648516393238528,
    44601490397061246283071436545297547649875968, 89202980794122492566142873090598402416181248,
    178405961588244985132285746181213280461127680, 356811923176489970264571492371398850414379008,
    713623846352979940529142984725591997416472576, 1427247692705959881058285969449495446157262848,
    2854495385411919762116571938898991922041323520,
    5708990770823839524233143877797990458315505664,
    11417981541647679048466287755596013867888541696,
    22835963083295358096932575511192239391228559360,
    45671926166590716193865151022385533222698090496,
    91343852333181432387730302044767708554064822272,
    182687704666362864775460604089535483010644705280,
    365375409332725729550921208179071389332192362496,
    730750818665451459101842416358144887544866668544,
    1461501637330902918203684832716284288492350996480,
    2923003274661805836407369665432572794745665880064]

theorem code_single (i : Fin 108) : code (Pi.single i 1) = colCode i := by
  rw [code, Matrix.mulVec_single_one]
  revert i
  decide +kernel

/-- The masks of the search: the checks whose qubits all come before the qubit. -/
def searchMasks : Fin 108 → ℕ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 67,
    67, 67, 67, 67, 67, 67, 67, 71, 71, 199, 199, 4295, 4295, 4295, 4295, 4295, 4295, 4303, 4303,
    4559, 4559, 12751, 12751, 274895, 274895, 274895, 274895, 274911, 274911, 275423, 275423,
    291807, 291807, 816095, 816095, 17593311, 17593311, 17593343, 17593343, 17594367, 17594367,
    17627135, 17627135, 18675711, 18675711, 52230143, 52230143, 1125971967, 1125971967,
    1125974015, 1125974015, 1126039551, 69845516287, 69847613439, 69847613439, 69914722303,
    69914722303, 72062205951, 72062205951, 72062337023, 209501290495, 209505484799, 4607551995903,
    4607686213631, 9011806940954623, 9011811235921919, 9012086113828863, 9012086122217471,
    9020882215239679, 9020882483675135, 9302907216199679, 9302915806134271, 9320507992178687,
    9355692901138431, 9990111110365183, 9990128290234367, 11258964708687871]

/-- The qubits of the search: masks and codes. -/
def searchList : List (ℕ × ℕ) :=
  [(0, 18300271532703752), (0, 36028865738440752), (0, 72629340084371472),
    (0, 144115325514809377), (0, 288511851128422913), (0, 576465150349937664),
    (0, 1154064996699734048), (0, 2305843284091600899), (0, 4612248968380810242),
    (0, 9223380832947800128), (0, 18446744073709584449), (0, 36893769622396010496),
    (0, 73789263279023980545), (0, 147573953139432226822), (0, 295149031079259670532),
    (0, 590295827950891696320), (0, 1180591620717411369090), (0, 2361183804384776163328),
    (0, 4722366482869647315008), (0, 9444732965739303010305), (1, 18889470505446952402946),
    (1, 37778931864056673337356), (1, 75557865977714137104456), (1, 151115727487013018927488),
    (1, 302231454903657293807876), (1, 604462910933214494208000), (1, 1208925819614629178908800),
    (1, 2417851639229258358063106), (3, 4835703278458516833308672),
    (3, 9671406556917034202955840), (67, 19342813122982003538395140),
    (67, 38685626227670332613853208), (67, 77371252459839866808565904),
    (67, 154742504910742903106568960), (67, 309485009821345068724785672),
    (67, 618970019644941937263271936), (67, 1237940039285380274907529472),
    (67, 2475880078570760549799034884), (71, 4951760157141521099865464832),
    (71, 9903520314283042199746642048), (199, 19807040628566084406992961536),
    (199, 39614081257132168848311586816), (4295, 79228162514273344792798691616),
    (4295, 158456325028528815924576257536), (4295, 316912650057057350374175810576),
    (4295, 633825300114119204347979022336), (4295, 1267650600228229401496703500800),
    (4295, 2535301200456458802993407983624), (4303, 5070602400912917605987350757376),
    (4303, 10141204801825835211973675974912), (4559, 20282409603651670423964465233920),
    (4559, 40564819207303340847929936060416), (12751, 81129638414606681696339851476992),
    (12751, 162259276829213363394876545433600), (274895, 324518553658426726783156020594720),
    (274895, 649037107316853462573511295991808), (274895, 1298074214633706907132624082895872),
    (274895, 2596148429267413814265248167755792), (274911, 5192296858534827628530496348127232),
    (274911, 10384593717069655257060992759104000), (275423, 20769187434139310514122019744776192),
    (275423, 41538374868278621028243973855002624), (291807, 83076749736557242056489042960187392),
    (291807, 166153499473114484112978150278299648),
    (816095, 332306998946228968225987019235393536),
    (816095, 664613997892457936452114636389482496),
    (17593311, 1329227995784915872903807060281526272),
    (17593311, 2658455991569831745807614120566980640),
    (17593343, 5316911983139663491615228241159192576),
    (17593343, 10633823966279326983230456482444084224),
    (17594367, 21267647932558653966460912965695569920),
    (17594367, 42535295865117307932921825935413510144),
    (17627135, 85070591730234615865843654061327384576),
    (17627135, 170141183460469231731687303922043584512),
    (18675711, 340282366920938463463374677940098826240),
    (18675711, 680564733841876926926749359999104843776),
    (52230143, 1361129467683753853853500685993652518912),
    (52230143, 2722258935367507707707010370254101544960),
    (1125971967, 5444517870735015415413993718908367011840),
    (1125971967, 10889035741470030830827987437816985421824),
    (1125974015, 21778071482940061661655974875635585646592),
    (1125974015, 43556142965880123323311949751279216033792),
    (1126039551, 87112285931760246646623899502610105761792),
    (69845516287, 174224571863520493293247799005477643223040),
    (69847613439, 348449143727040986586495598151147309760512),
    (69847613439, 696898287454081973172991196033455503704064),
    (69914722303, 1393796574908163946345982396553055753469952),
    (69914722303, 2787593149816327892691964793369721567182848),
    (72062205951, 5575186299632655785383929568162095216721920),
    (72062205951, 11150372599265311570767859136324206522925056),
    (72062337023, 22300745198530623141535718272648516393238528),
    (209501290495, 44601490397061246283071436545297547649875968),
    (209505484799, 89202980794122492566142873090598402416181248),
    (4607551995903, 178405961588244985132285746181213280461127680),
    (4607686213631, 356811923176489970264571492371398850414379008),
    (9011806940954623, 713623846352979940529142984725591997416472576),
    (9011811235921919, 1427247692705959881058285969449495446157262848),
    (9012086113828863, 2854495385411919762116571938898991922041323520),
    (9012086122217471, 5708990770823839524233143877797990458315505664),
    (9020882215239679, 11417981541647679048466287755596013867888541696),
    (9020882483675135, 22835963083295358096932575511192239391228559360),
    (9302907216199679, 45671926166590716193865151022385533222698090496),
    (9302915806134271, 91343852333181432387730302044767708554064822272),
    (9320507992178687, 182687704666362864775460604089535483010644705280),
    (9355692901138431, 365375409332725729550921208179071389332192362496),
    (9990111110365183, 730750818665451459101842416358144887544866668544),
    (9990128290234367, 1461501637330902918203684832716284288492350996480),
    (11258964708687871, 2923003274661805836407369665432572794745665880064)]

theorem searchList_eq :
    searchList = List.ofFn fun i => (searchMasks i, code (Pi.single i 1)) := by
  simp only [code_single]
  decide +kernel

theorem searchList_valid : SyndromeSearch.Valid searchList = true := by decide +kernel

/-- The bits of the syndrome. -/
def synMask : ℕ := 18014398509481983

theorem searchList_bound : ∀ p ∈ searchList,
    p.1 &&& synMask = p.1 ∧ SyndromeSearch.pop 54 (p.2 &&& synMask) ≤ 3 := by
  decide +kernel

/-- The `X`-checks through the origin, as sets of qubits in binary. -/
def allowed : List ℕ :=
  [154780288454221511027326977, 73859174626364491809, 39652771605726319802155270149,
    151134174200304706256898, 75557881757939378683938, 2545209556474020303709298229318]

/-- The leaf test: a vector with zero syndrome that is not an `X`-check through the origin. -/
def bad (c : ℕ) : Bool := (c &&& synMask).beq 0 && !allowed.contains (c >>> 54)

/-- The splitting of the search tree from qubit `0`: the nodes split (`true`) and the leaves
(`false`). -/
def oracle0 : List Bool :=
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, false, false, false, false, false, false, false,
    false, true, false, false, false, false, false, false, false, false, false, false, false,
    true, true, true, true, true, true, true, true, true, false, false, false, false, false,
    false, false, false, false, false, false, false, false, true, true, true, true, true, true,
    true, false, false, false, false, false, false, false, false, false, true, true, true, false,
    false, false, false, true, true, true, true, true, true, true, false, false, false, false,
    false, false, false, false, true, true, true, false, false, false, false, false, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, true, true, false,
    false, false, true, true, true, true, true, true, true, true, true, false, false, false,
    false, false, false, false, false, false, false, true, true, true, true, true, true, true,
    true, false, false, false, false, false, false, false, false, false, true, true, true, true,
    false, false, false, false, false, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, true, false, false,
    false, false, true, true, true, true, true, false, false, false, false, false, false, false,
    true, true, true, false, false, false, false, true, true, true, false, false, false, false,
    false, true, true, true, false, false, false, false, true, true, true, true, true, true, true,
    true, true, true, true, true, true, false, false, false, false, false, false, true, true,
    true, true, true, false, false, false, false, false, false, false, true, true, true, true,
    true, false, false, false, false, false, false, false, false, true, true, false, false, false,
    false, true, true, true, true, false, false, false, false, false, true, true, true, true,
    true, true, true, true, false, false, false, false, false, false, false, false, true, true,
    true, true, true, true, true, true, true, true, false, false, false, false, false, false,
    false, false, false, false, false, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, true, true, true, true, false, false, false, false,
    false, false, false, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, true, false, false, false, false, true, true, true, false,
    false, false, false]

/-- The states of the search from qubit `0` at the leaves of the splitting. -/
def frontier0 : List (ℕ × ℕ × ℕ) :=
  (SyndromeSearch.expandS 3 synMask (searchList.drop 1) 1 oracle0 (colCode 0) 8).1

theorem frontier0_drop : frontier0.drop 271 = [] := by decide +kernel

/-- The splitting of the search tree from qubit `1`: the nodes split (`true`) and the leaves
(`false`). -/
def oracle1 : List Bool :=
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, true, true, true, false, false, false, false, false,
    true, true, true, false, false, false, false, false, false, false, true, true, true, true,
    true, true, true, false, false, false, false, false, false, false, false, true, true, false,
    false, false, true, true, true, false, false, false, false, true, true, true, true, true,
    true, true, true, true, false, false, false, false, false, false, false, false, false, false,
    true, true, true, false, false, false, false, false, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, true, false, false, true, true, true,
    true, true, true, true, true, true, false, false, false, false, false, false, false, false,
    false, false, true, true, true, true, true, true, true, true, true, false, false, false,
    false, false, false, false, false, false, false, true, true, true, false, false, false, false,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, true, true, true, true, true, true, true,
    true, false, false, false, false, false, false, false, false, false, true, true, true, true,
    true, true, true, true, true, true, true, true, false, false, false, false, true, true, true,
    true, false, false, false, false, false, false, false, false, false, true, false, false,
    false, false, true, true, true, true, true, true, true, false, false, false, false, false,
    false, false, false, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, true, true, false, false, false, false, false, true,
    true, true, true, true, true, true, true, true, false, false, false, false, false, false,
    false, false, false, false, true, true, false, false, false, false, true, true, true, true,
    false, false, false, false, false]

/-- The states of the search from qubit `1` at the leaves of the splitting. -/
def frontier1 : List (ℕ × ℕ × ℕ) :=
  (SyndromeSearch.expandS 3 synMask (searchList.drop 2) 2 oracle1 (colCode 1) 8).1

theorem frontier1_drop : frontier1.drop 244 = [] := by decide +kernel

end BB108
