/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BivariateBicycle
import FTQCLean.Stabilizer.SyndromeSearch

/-!
# The search for the `[[126, 12, 10]]` coprime bivariate bicycle code: data

The coprime bivariate bicycle code with `ℓ = 7`, `m = 9`, `A = 1 + xy + x²y⁴` and
`B = 1 + x⁶y⁴ + x⁶y⁵`, that is `1 + π + π⁵⁸` and `1 + π¹³ + π⁴¹` in `π = xy` (M. Wang,
F. Mueller, *Coprime bivariate bicycle codes*, arXiv:2408.10001). This file numbers the qubits
in the order of the search (the group elements `(i, j)` by `i + j`, then `j`, from the origin,
with the two qubits of each in turn), and defines the code of a vector: its `Z`-syndrome
(63 bits) followed by the vector itself (126 bits). The search `SyndromeSearch.searchG` runs
from the two qubits of the origin; its tree is split at the leaves of an oracle, and the chunks
of leaves are checked in `FTQCLean.Stabilizer.BB126.Chunk0` and the following files.
-/

open Matrix

namespace BB126

/-- Support of `A = 1 + xy + x²y⁴` in `ZMod 7 × ZMod 9`. -/
def A : Finset (ZMod 7 × ZMod 9) :=
  {(0, 0), (1, 1), (2, 4)}

/-- Support of `B = 1 + x⁶y⁴ + x⁶y⁵` in `ZMod 7 × ZMod 9`. -/
def B : Finset (ZMod 7 × ZMod 9) :=
  {(0, 0), (6, 4), (6, 5)}

/-- The position of the group elements in the order of the search. -/
def diagIndex : Fin 63 → Fin 63 :=
  ![0, 2, 5, 9, 14, 20, 27, 34, 41, 1, 4, 8, 13, 19, 26, 33, 40, 47, 3, 7, 12, 18, 25, 32, 39, 46,
    52, 6, 11, 17, 24, 31, 38, 45, 51, 56, 10, 16, 23, 30, 37, 44, 50, 55, 59, 15, 22, 29, 36, 43,
    49, 54, 58, 61, 21, 28, 35, 42, 48, 53, 57, 60, 62]

/-- The group elements in the order of the search. -/
def diagOrder : Fin 63 → Fin 63 :=
  ![0, 9, 1, 18, 10, 2, 27, 19, 11, 3, 36, 28, 20, 12, 4, 45, 37, 29, 21, 13, 5, 54, 46, 38, 30,
    22, 14, 6, 55, 47, 39, 31, 23, 15, 7, 56, 48, 40, 32, 24, 16, 8, 57, 49, 41, 33, 25, 17, 58,
    50, 42, 34, 26, 59, 51, 43, 35, 60, 52, 44, 61, 53, 62]

/-- The group elements numbered in the order of the search. -/
def diagPerm : Fin 63 ≃ Fin 63 where
  toFun := diagIndex
  invFun := diagOrder
  left_inv := by
    unfold Function.LeftInverse
    decide +kernel
  right_inv := by
    unfold Function.RightInverse Function.LeftInverse
    decide +kernel

/-- The two qubits of each group element in turn. -/
def interleave : Fin 126 ≃ Fin 126 where
  toFun i := ⟨if i.val < 63 then 2 * i.val else 2 * (i.val - 63) + 1, by split_ifs <;> omega⟩
  invFun j := ⟨if j.val % 2 = 0 then j.val / 2 else 63 + j.val / 2, by split_ifs <;> omega⟩
  left_inv i := by
    ext
    dsimp only
    split_ifs <;> omega
  right_inv j := by
    ext
    dsimp only
    split_ifs <;> omega

/-- The qubits numbered in the order of the search. -/
def qubitEquiv : ((ZMod 7 × ZMod 9) ⊕ (ZMod 7 × ZMod 9)) ≃ Fin 126 :=
  ((Equiv.sumCongr ((gridEquiv 7 9).trans diagPerm) ((gridEquiv 7 9).trans diagPerm)).trans
    finSumFinEquiv).trans interleave

/-- The rows of the code: the `Z`-checks, then the qubits. -/
def kFin : Matrix (Fin 189) (Fin 126) F2 :=
  Matrix.of fun r q => if h : r.val < 63 then
    bbHZ 7 9 A B ((gridEquiv 7 9).symm ⟨r.val, h⟩) (qubitEquiv.symm q)
  else if r.val = q.val + 63 then 1 else 0

/-- The code of a vector: its `Z`-syndrome and the vector itself, in binary. -/
def code (u : Fin 126 → F2) : ℕ := (SyndromePacking.bitmask 189).enc (kFin *ᵥ u)

theorem code_add (u v : Fin 126 → F2) : code (u + v) = code u ^^^ code v := by
  rw [code, Matrix.mulVec_add, ← (SyndromePacking.bitmask 189).add_enc]
  rfl

/-- The codes of the single qubits. -/
def colCode : Fin 126 → ℕ :=
  ![9223372036854800385, 23059555992043782145, 36893488147431686656, 74363437047141630720,
    147573952589676462082, 295168171377675993090, 590295810365148364800, 1180591620717411696672,
    2361183241434847773696, 4723519404374252061697, 9444732965739290525700,
    18889506463875227189252, 37778931866255830810624, 75557863725914524762112,
    151115727451841532264448, 302231454903657294201408, 604462909807314637686784,
    1208928125457638388402178, 2417851639229258349608968, 4835703359523309991493640,
    9671406558605951977390080, 19342813113834169882902528, 38685626227674730928799744,
    77371252455336267449925632, 154742504910672560133242880, 309485009821345068725830784,
    618970019642690137550229504, 1237940043897066293326516228, 2475880078570760549798380048,
    4951760157285671472044441616, 9903520315147768512020217856, 19807040628566137179239088128,
    39614081257135546633931456512, 79228162514264337731133898752, 158456325028528688381764304896,
    316912650057057350374713262080, 633825300114114700799893307392,
    1267650600228229401496705304832, 2535301200456458802993473789952,
    5070602400912935620385322311688, 10141204801825835211973625644576,
    20282409603651958724692147175456, 40564819207303358862293012054064,
    81129638414606708719585792622592, 162259276829215092844203664736256,
    324518553658426726853602074165248, 649037107316853460321986360115200,
    1298074214633706907132899262201856, 2596148429267413814291637517418496,
    5192296858534827628530497404141568, 10384593717069655257061027156590592,
    20769187434139310514121985321078785, 41538374868278621028243970634563584,
    83076749736557242092516738286501904, 166153499473114484112975882535046208,
    332306998946228968802553254861865024, 664613997892457936487932327159136352,
    1329227995784915872939875439717908480, 2658455991569831749266519371869585408,
    5316911983139663491615369133228556288, 10633823966279326983243967830880681984,
    21267647932558653966460913514845306880, 42535295865117307932921843592024031232,
    85070591730234615865843651860091634176, 170141183460469231731687303716295147520,
    340282366920938463463374607431776608258, 680564733841876926926749214863538028544,
    1361129467683753853853570487321110806560, 2722258935367507707706996859454145697920,
    5444517870735015415415146921887874941056, 10889035741470030830828059495410620694720,
    21778071482940061661656047012392040660992, 43556142965880123323318867561768948858880,
    87112285931760246646623899784316876488704, 174224571863520493293247808048548462723072,
    348449143727040986586495598011231234162688, 696898287454081973172991196020471750459392,
    1393796574908163946345982392040526893286400, 2787593149816327892691964784081046010331136,
    5575186299632655785383929568162090393288708, 11150372599265311570767859136324180756201472,
    22300745198530623141535718416763549581901888, 44601490397061246283071436545296723011973376,
    89202980794122492566142875396999405191037184, 178405961588244985132285746325302080123699584,
    356811923176489970264571492506647301845942272, 713623846352979940529142989355010935081664512,
    1427247692705959881058285969450058636226199552,
    2854495385411919762116571938899098024905015296,
    5708990770823839524233143877797982746702249984,
    11417981541647679048466287755595961511968768000,
    22835963083295358096932575511191922190722271232,
    45671926166590716193865151022383844365892059136,
    91343852333181432387730302044767688728529371144,
    182687704666362864775460604089535377456997990400,
    365375409332725729550921208179358985290134978688,
    730750818665451459101842416358429740204117983489,
    1461501637330902918203684832716571531575780442112,
    2923003274661805836407369665432621208407300374528,
    5846006549323611672814739330865133205623417077760,
    11692013098647223345629478661730264372751739387904,
    23384026197294446691258957323460528318897263214592,
    46768052394588893382517914646921056629831654965248,
    93536104789177786765035829293842113257996879400960,
    187072209578355573530071658587684226515962653835264,
    374144419156711147060143317175368453031918798176272,
    748288838313422294120286634350737482524589765427203,
    1496577676626844588240573268701474389151514619805696,
    2993155353253689176481146537402947734593540718592000,
    5986310706507378352962293074805895250764699069841408,
    11972621413014756705924586149611790497452407950147584,
    23945242826029513411849172299223580994051603469172736,
    47890485652059026823698344598447161988087281195417600,
    95780971304118053647396689196894323976171229529776128,
    191561942608236107294793378393788649105263894879797254,
    383123885216472214589586756787577297058732459937497088,
    766247770432944429179173513575154592030045942832955392,
    1532495540865888858358347027150309183623247120931225600,
    3064991081731777716716694054300618367238340261483380736,
    6129982163463555433433388108601236734474974098104516608,
    12259964326927110866866776217202473471255755986682511372,
    24519928653854221733733552434404946940207921313720827904,
    49039857307708443467467104868809893876241004673357578240,
    98079714615416886934934209737619787751608319817245786112,
    196159429230833773869868419475239575507810293657928466456,
    392318858461667547739736838950479151011013405996568543232]

theorem code_single (i : Fin 126) : code (Pi.single i 1) = colCode i := by
  rw [code, Matrix.mulVec_single_one]
  revert i
  decide +kernel

/-- The masks of the search: the checks whose qubits all come before the qubit. -/
def searchMasks : Fin 126 → ℕ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 512, 512, 512, 512, 544, 544, 544, 544, 544, 544, 544, 544, 262688, 262688, 263712,
    263712, 280096, 280096, 280160, 280160, 280160, 280160, 280160, 280160, 134497888,
    35184506586720, 35184507111008, 35184507111008, 35184515501664, 35184515501664,
    35184515534432, 35184515534432, 35184515665632, 35184515665888, 35253235142624,
    18049651744624608, 18049652013060064, 18120020757237728, 18120025053253600, 18120025053253600,
    18120025070034912, 18120025070034912, 18120025137209312, 18120025137209313,
    594580914879586273, 630609711898550241, 630611911458676705, 630752648947032033,
    630752657539063777, 630752657539063777, 630752691932364769, 630752691932364771,
    1784800371323961315, 1856857965361889251, 1856862364482142179, 1857706789412274147,
    1857724398782382051, 1857724398782382055, 4165819757565575143, 4598165321793142759,
    4607181319288389607, 4607181319288389631]

/-- The qubits of the search: masks and codes. -/
def searchList : List (ℕ × ℕ) :=
  [(0, 9223372036854800385), (0, 23059555992043782145), (0, 36893488147431686656),
    (0, 74363437047141630720), (0, 147573952589676462082), (0, 295168171377675993090),
    (0, 590295810365148364800), (0, 1180591620717411696672), (0, 2361183241434847773696),
    (0, 4723519404374252061697), (0, 9444732965739290525700), (0, 18889506463875227189252),
    (0, 37778931866255830810624), (0, 75557863725914524762112), (0, 151115727451841532264448),
    (0, 302231454903657294201408), (0, 604462909807314637686784), (0, 1208928125457638388402178),
    (0, 2417851639229258349608968), (0, 4835703359523309991493640),
    (0, 9671406558605951977390080), (0, 19342813113834169882902528),
    (0, 38685626227674730928799744), (0, 77371252455336267449925632),
    (0, 154742504910672560133242880), (0, 309485009821345068725830784),
    (0, 618970019642690137550229504), (0, 1237940043897066293326516228),
    (0, 2475880078570760549798380048), (0, 4951760157285671472044441616),
    (0, 9903520315147768512020217856), (0, 19807040628566137179239088128),
    (0, 39614081257135546633931456512), (0, 79228162514264337731133898752),
    (0, 158456325028528688381764304896), (0, 316912650057057350374713262080),
    (0, 633825300114114700799893307392), (0, 1267650600228229401496705304832),
    (0, 2535301200456458802993473789952), (0, 5070602400912935620385322311688),
    (0, 10141204801825835211973625644576), (0, 20282409603651958724692147175456),
    (0, 40564819207303358862293012054064), (0, 81129638414606708719585792622592),
    (0, 162259276829215092844203664736256), (0, 324518553658426726853602074165248),
    (0, 649037107316853460321986360115200), (0, 1298074214633706907132899262201856),
    (0, 2596148429267413814291637517418496), (0, 5192296858534827628530497404141568),
    (0, 10384593717069655257061027156590592), (0, 20769187434139310514121985321078785),
    (0, 41538374868278621028243970634563584), (0, 83076749736557242092516738286501904),
    (0, 166153499473114484112975882535046208), (0, 332306998946228968802553254861865024),
    (0, 664613997892457936487932327159136352), (0, 1329227995784915872939875439717908480),
    (0, 2658455991569831749266519371869585408), (0, 5316911983139663491615369133228556288),
    (0, 10633823966279326983243967830880681984), (0, 21267647932558653966460913514845306880),
    (0, 42535295865117307932921843592024031232), (0, 85070591730234615865843651860091634176),
    (512, 170141183460469231731687303716295147520),
    (512, 340282366920938463463374607431776608258),
    (512, 680564733841876926926749214863538028544),
    (512, 1361129467683753853853570487321110806560),
    (544, 2722258935367507707706996859454145697920),
    (544, 5444517870735015415415146921887874941056),
    (544, 10889035741470030830828059495410620694720),
    (544, 21778071482940061661656047012392040660992),
    (544, 43556142965880123323318867561768948858880),
    (544, 87112285931760246646623899784316876488704),
    (544, 174224571863520493293247808048548462723072),
    (544, 348449143727040986586495598011231234162688),
    (262688, 696898287454081973172991196020471750459392),
    (262688, 1393796574908163946345982392040526893286400),
    (263712, 2787593149816327892691964784081046010331136),
    (263712, 5575186299632655785383929568162090393288708),
    (280096, 11150372599265311570767859136324180756201472),
    (280096, 22300745198530623141535718416763549581901888),
    (280160, 44601490397061246283071436545296723011973376),
    (280160, 89202980794122492566142875396999405191037184),
    (280160, 178405961588244985132285746325302080123699584),
    (280160, 356811923176489970264571492506647301845942272),
    (280160, 713623846352979940529142989355010935081664512),
    (280160, 1427247692705959881058285969450058636226199552),
    (134497888, 2854495385411919762116571938899098024905015296),
    (35184506586720, 5708990770823839524233143877797982746702249984),
    (35184507111008, 11417981541647679048466287755595961511968768000),
    (35184507111008, 22835963083295358096932575511191922190722271232),
    (35184515501664, 45671926166590716193865151022383844365892059136),
    (35184515501664, 91343852333181432387730302044767688728529371144),
    (35184515534432, 182687704666362864775460604089535377456997990400),
    (35184515534432, 365375409332725729550921208179358985290134978688),
    (35184515665632, 730750818665451459101842416358429740204117983489),
    (35184515665888, 1461501637330902918203684832716571531575780442112),
    (35253235142624, 2923003274661805836407369665432621208407300374528),
    (18049651744624608, 5846006549323611672814739330865133205623417077760),
    (18049652013060064, 11692013098647223345629478661730264372751739387904),
    (18120020757237728, 23384026197294446691258957323460528318897263214592),
    (18120025053253600, 46768052394588893382517914646921056629831654965248),
    (18120025053253600, 93536104789177786765035829293842113257996879400960),
    (18120025070034912, 187072209578355573530071658587684226515962653835264),
    (18120025070034912, 374144419156711147060143317175368453031918798176272),
    (18120025137209312, 748288838313422294120286634350737482524589765427203),
    (18120025137209313, 1496577676626844588240573268701474389151514619805696),
    (594580914879586273, 2993155353253689176481146537402947734593540718592000),
    (630609711898550241, 5986310706507378352962293074805895250764699069841408),
    (630611911458676705, 11972621413014756705924586149611790497452407950147584),
    (630752648947032033, 23945242826029513411849172299223580994051603469172736),
    (630752657539063777, 47890485652059026823698344598447161988087281195417600),
    (630752657539063777, 95780971304118053647396689196894323976171229529776128),
    (630752691932364769, 191561942608236107294793378393788649105263894879797254),
    (630752691932364771, 383123885216472214589586756787577297058732459937497088),
    (1784800371323961315, 766247770432944429179173513575154592030045942832955392),
    (1856857965361889251, 1532495540865888858358347027150309183623247120931225600),
    (1856862364482142179, 3064991081731777716716694054300618367238340261483380736),
    (1857706789412274147, 6129982163463555433433388108601236734474974098104516608),
    (1857724398782382051, 12259964326927110866866776217202473471255755986682511372),
    (1857724398782382055, 24519928653854221733733552434404946940207921313720827904),
    (4165819757565575143, 49039857307708443467467104868809893876241004673357578240),
    (4598165321793142759, 98079714615416886934934209737619787751608319817245786112),
    (4607181319288389607, 196159429230833773869868419475239575507810293657928466456),
    (4607181319288389631, 392318858461667547739736838950479151011013405996568543232)]

theorem searchList_eq :
    searchList = List.ofFn fun i => (searchMasks i, code (Pi.single i 1)) := by
  simp only [code_single]
  decide +kernel

theorem searchList_valid : SyndromeSearch.Valid searchList = true := by decide +kernel

/-- The bits of the syndrome. -/
def synMask : ℕ := 9223372036854775807

theorem searchList_bound : ∀ p ∈ searchList,
    p.1 &&& synMask = p.1 ∧ SyndromeSearch.pop 63 (p.2 &&& synMask) ≤ 3 := by
  decide +kernel

/-- The stabilizers of weight at most nine with a qubit of the origin, as sets of qubits in
binary: the five `X`-checks through the origin. -/
def allowed : List ℕ :=
  [237694163671716412683675762690, 243388992615072500423638491594786,
    10384593717069655260438692446085121, 20769187434743810317417447323337473,
    21267648249471304023527271087671869443]

/-- The leaf test: a vector with zero syndrome that is not one of the stabilizers `allowed`. -/
def bad (c : ℕ) : Bool := (c &&& synMask).beq 0 && !allowed.contains (c >>> 63)

/-- The splitting of the search tree from qubit `0`: the nodes split (`true`) and the leaves
(`false`). -/
def oracle0 : List Bool :=
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    true, false, false, false, false, true, false, false, true, true, false, false, false, true,
    true, true, false, false, false, false, true, false, false, true, true, true, true, true,
    false, false, false, false, false, false, true, true, true, true, true, false, false, false,
    false, false, false, true, true, true, true, true, false, false, false, false, false, false,
    true, true, true, true, true, true, true, true, true, true, false, false, false, false, false,
    false, false, false, false, false, false, false, true, true, true, true, true, true, true,
    true, true, true, false, false, false, false, false, false, false, false, false, false, false,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, true, true, true, true, true, true,
    true, true, true, true, false, false, false, false, false, false, false, false, false, false,
    false, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, true, true, true, true, true, true, true, true,
    true, true, true, true, true, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, true, true, true, true, true,
    true, true, true, true, true, true, true, true, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, true, true, true, false, false, false, false, true, true, true, true,
    true, true, true, true, true, true, true, true, false, false, false, false, false, false,
    false, false, false, false, false, false, false, true, true, true, true, true, true, true,
    true, true, true, true, true, true, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, true,
    true, false, false, false, false, false]

/-- The states of the search from qubit `0` at the leaves of the splitting. -/
def frontier0 : List (ℕ × ℕ × ℕ) :=
  (SyndromeSearch.expandS 3 synMask (searchList.drop 1) 1 oracle0 (colCode 0) 8).1

theorem frontier0_drop : frontier0.drop 342 = [] := by decide +kernel

/-- The splitting of the search tree from qubit `1`: the nodes split (`true`) and the leaves
(`false`). -/
def oracle1 : List Bool :=
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, true, true, true, true,
    true, true, true, false, false, false, false, false, false, false, false, false, false, false,
    false, true, true, true, true, true, true, true, true, true, false, false, false, false,
    false, false, false, false, false, false, true, true, true, false, false, false, false, false,
    true, true, true, false, false, false, false, false, true, true, true, true, true, true, true,
    false, false, false, false, false, false, false, false, true, true, true, true, true, true,
    false, false, false, false, false, false, false, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, true, true, true, true, true, true, true, true, false, false,
    false, false, false, false, false, false, false, true, true, true, true, true, true, true,
    true, false, false, false, false, false, false, false, false, false, true, true, true, true,
    true, true, true, true, true, true, false, false, false, false, false, false, false, false,
    false, false, false, true, true, true, true, true, true, true, true, true, true, false, false,
    false, false, false, false, false, false, false, false, false, false, true, true, true, true,
    true, true, true, true, true, true, true, true, false, false, false, false, false, false,
    false, false, false, false, false, false, false, true, true, true, true, true, true, true,
    true, true, true, false, false, false, false, false, false, false, false, false, false, false,
    true, true, true, true, true, true, true, true, true, true, true, true, true, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, true, true, true, true, true, true, true, true, true, true, true, true, true, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    true, true, true, true, true, true, true, true, true, true, true, true, false, false, false,
    false, false, false, false, false, false, false, false, false, false, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, true,
    true, true, true, true, true, true, true, true, true, true, true, true, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false]

/-- The states of the search from qubit `1` at the leaves of the splitting. -/
def frontier1 : List (ℕ × ℕ × ℕ) :=
  (SyndromeSearch.expandS 3 synMask (searchList.drop 2) 2 oracle1 (colCode 1) 8).1

theorem frontier1_drop : frontier1.drop 340 = [] := by decide +kernel

end BB126
