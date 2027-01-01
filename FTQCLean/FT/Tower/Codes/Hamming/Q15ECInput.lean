/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Hamming.Q15ECRun

/-!
# The encoded input of error correction of `Q_4`

The initial tableau `Q15.ecT0` of error correction of the `[[15, 7, 3]]` quantum Hamming code
`Q_4` fixes the encoded input (the check `CSS.Numbering.indOK` of `CSS.WNumbering.ecOKR`;
Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 12.4). Two rewritings
make the kernel evaluation cheap:

* the reduced echelon form of the checks `Q15.ecH` is the literal `Q15.ecRows`
  (`Q15.buildRows_ecH`), so the search of every generator reduces against a literal instead of
  rebuilding the echelon form (`Q15.indSearch_ecH`);
* a symplectic product of two masks whose conjunction vanishes is `false` without a pass over the
  positions (`Q15.dotM_eq_false_of_land`, `Q15.dotF_eq`, `Q15.indCheckF_eq`).

The kernel then decides the whole check at once (`Q15.indOKF_ec`).

## Main statements

* `FTQCLean.Tower.Hamming.Q15.indOK_ec`: the initial tableau fixes the encoded input.
-/

set_option Elab.async false

namespace FTQCLean.Tower.Hamming.Q15

open Reflect CSS.Numbering _root_.FTQCLean.Tower.Hamming.Gadgets

/-! ### Faster forms of the check -/

/-- A symplectic product of two masks is `false` when their conjunction vanishes (Gottesman,
Section 3.1: the product counts the common positions). -/
theorem dotM_eq_false_of_land (pos : List ℕ) {a b : ℕ} (h : a &&& b = 0) :
    dotM pos a b = false := by
  induction pos with
  | nil => rfl
  | cons i pos ih =>
    have hi : (a.testBit i && b.testBit i) = false := by
      rw [← Nat.testBit_and, h, Nat.zero_testBit]
    simp only [dotM, List.foldr_cons] at ih ⊢
    rw [hi, ih]
    rfl

/-- The symplectic product of two masks (Gottesman, Section 3.1), `false` at once when their
conjunction vanishes. -/
def dotF (pos : List ℕ) (a b : ℕ) : Bool := if a &&& b = 0 then false else dotM pos a b

/-- `Q15.dotF` is the symplectic product `dotM` (Gottesman, Section 3.1). -/
theorem dotF_eq (pos : List ℕ) (a b : ℕ) : dotF pos a b = dotM pos a b := by
  unfold dotF
  split_ifs with h
  · exact (dotM_eq_false_of_land pos h).symm
  · rfl

/-- The check `indCheck` that a generator fixes the encoded input (Gottesman, Section 12.4),
with `Q15.dotF`. -/
def indCheckF (pos H : List ℕ) (m : MP) (sel : ℕ) : Bool :=
  m.r.isEmpty && H.all (fun h => !dotF pos h m.x) && m.z == xorSel sel H &&
    (m.ph + (if dotF pos m.z m.x then 2 else 0)) % 4 == 0

/-- `Q15.indCheckF` is the check `indCheck` (Gottesman, Section 12.4). -/
theorem indCheckF_eq (pos H : List ℕ) (m : MP) (sel : ℕ) :
    indCheckF pos H m sel = indCheck pos H m sel := by
  simp only [indCheckF, indCheck, dotF_eq]

/-! ### The echelon form of the checks -/

/-- The rows `(pivot, vector, combination)` of the reduced echelon form of the checks
`Q15.ecH` of the encoded input of error correction (Gottesman, Section 12.4). -/
def ecRows : List (ℕ × ℕ × ℕ) :=
  [(15, 32768, 1), (16, 65536, 2), (17, 131072, 4), (18, 262144, 8), (19, 524288, 16),
    (20, 1048576, 32), (21, 2097152, 64), (22, 4194304, 128), (23, 8388608, 256),
    (24, 16777216, 512), (25, 33554432, 1024), (26, 67108864, 2048), (27, 134217728, 4096),
    (28, 268435456, 8192), (29, 536870912, 16384), (30, 1073741824, 32768), (31, 2147483648, 65536),
    (32, 4294967296, 131072), (33, 8589934592, 262144), (34, 17179869184, 524288),
    (35, 34359738368, 1048576), (36, 68719476736, 2097152), (37, 137438953472, 4194304),
    (38, 274877906944, 8388608), (39, 549755813888, 16777216), (40, 1099511627776, 33554432),
    (41, 2199023255552, 67108864), (42, 4398046511104, 134217728), (43, 8796093022208, 268435456),
    (44, 17592186044416, 536870912), (45, 35184372088832, 1073741824),
    (46, 70368744177664, 2147483648), (47, 140737488355328, 4294967296),
    (48, 281474976710656, 8589934592), (49, 562949953421312, 17179869184),
    (50, 1125899906842624, 34359738368), (51, 2251799813685248, 68719476736),
    (52, 4503599627370496, 137438953472), (53, 9007199254740992, 274877906944),
    (54, 18014398509481984, 549755813888), (55, 36028797018963968, 1099511627776),
    (56, 72057594037927936, 2199023255552), (57, 144115188075855872, 4398046511104),
    (58, 288230376151711744, 8796093022208), (59, 576460752303423488, 17592186044416),
    (60, 1152921504606846976, 35184372088832), (61, 2305843009213693952, 70368744177664),
    (62, 4611686018427387904, 140737488355328), (63, 9223372036854775808, 281474976710656),
    (64, 18446744073709551616, 562949953421312), (65, 36893488147419103232, 1125899906842624),
    (66, 73786976294838206464, 2251799813685248), (67, 147573952589676412928, 4503599627370496),
    (68, 295147905179352825856, 9007199254740992), (69, 590295810358705651712, 18014398509481984),
    (70, 1180591620717411303424, 36028797018963968),
    (71, 2361183241434822606848, 72057594037927936),
    (72, 4722366482869645213696, 144115188075855872),
    (73, 9444732965739290427392, 288230376151711744),
    (74, 18889465931478580854784, 576460752303423488),
    (75, 37778931862957161709568, 1152921504606846976),
    (76, 75557863725914323419136, 2305843009213693952),
    (77, 151115727451828646838272, 4611686018427387904),
    (78, 302231454903657293676544, 9223372036854775808),
    (79, 604462909807314587353088, 18446744073709551616),
    (80, 1208925819614629174706176, 36893488147419103232),
    (81, 2417851639229258349412352, 73786976294838206464),
    (82, 4835703278458516698824704, 147573952589676412928),
    (83, 9671406556917033397649408, 295147905179352825856),
    (84, 19342813113834066795298816, 590295810358705651712),
    (85, 38685626227668133590597632, 1180591620717411303424),
    (86, 77371252455336267181195264, 2361183241434822606848),
    (87, 154742504910672534362390528, 4722366482869645213696),
    (88, 309485009821345068724781056, 9444732965739290427392),
    (89, 618970019642690137449562112, 18889465931478580854784),
    (90, 1237940039285380274899124224, 37778931862957161709568),
    (91, 2475880078570760549798248448, 75557863725914323419136),
    (92, 4951760157141521099596496896, 151115727451828646838272),
    (93, 9903520314283042199192993792, 302231454903657293676544),
    (94, 19807040628566084398385987584, 604462909807314587353088),
    (95, 39614081257132168796771975168, 1208925819614629174706176),
    (96, 79228162514264337593543950336, 2417851639229258349412352),
    (97, 158456325028528675187087900672, 4835703278458516698824704),
    (98, 316912650057057350374175801344, 9671406556917033397649408),
    (99, 633825300114114700748351602688, 19342813113834066795298816),
    (100, 1267650600228229401496703205376, 38685626227668133590597632),
    (101, 2535301200456458802993406410752, 77371252455336267181195264),
    (102, 5070602400912917605986812821504, 154742504910672534362390528),
    (103, 10141204801825835211973625643008, 309485009821345068724781056),
    (104, 20282409603651670423947251286016, 618970019642690137449562112),
    (14, 19275, 8665580274997661924293869568), (13, 10965, 11141460353568422474092118016),
    (12, 6630, 12379400392853802748991242240), (10, 2040, 14855280471424563298789490688),
    (105, 40564819207303340847894502572460, 19807040628566084398385987584),
    (106, 81129638414606681695789005144753, 39614081257132168796771975168),
    (107, 162259276829213363391578010288922, 79228162514264337593543950336),
    (108, 324518553658426726783156020578454, 158456325028528675187087900672),
    (109, 649037107316853453566312041154851, 316912650057057350374175801344),
    (110, 1298074214633706907132624082307597, 633825300114114700748351602688),
    (111, 2596148429267413814265248164613056, 1267650600228229401496703205376)]

/-- The reduced echelon form of the checks `Q15.ecH` is `Q15.ecRows` (Gottesman,
Section 12.4). -/
theorem buildRows_ecH : (buildRows ecH).1 = ecRows := by decide +kernel

/-- A combination of the rows with sum `t`, if there is one: the search `solve` on rows given in
reduced echelon form (Gottesman, Section 12.4). -/
def solveRows (rows : List (ℕ × ℕ × ℕ)) (t : ℕ) : Option ℕ :=
  match reduceR rows t 0 with
  | (v, c) => if v = 0 then some c else none

/-- The search of a generator against the checks `Q15.ecH` reduces against `Q15.ecRows`
(Gottesman, Section 12.4). -/
theorem indSearch_ecH (m : MP) : indSearch ecH m = (solveRows ecRows m.z).getD 0 := by
  rw [indSearch, solve, buildRows_ecH]
  rfl

/-! ### The check -/

set_option maxRecDepth 100000 in
/-- The faster form of the check that the initial tableau of error correction fixes the encoded
input (Gottesman, Section 12.4). -/
theorem indOKF_ec : ecT0.all (fun m =>
    indCheckF (wnum.eposR 7) ecH m ((solveRows ecRows m.z).getD 0)) = true := by
  decide +kernel

/-- **The initial tableau of error correction fixes the encoded input** (Gottesman,
Section 12.4). -/
theorem indOK_ec : indOK (wnum.eposR 7) ecH ecT0 = true := by
  unfold indOK
  simp only [indSearch_ecH, ← indCheckF_eq]
  exact indOKF_ec

end FTQCLean.Tower.Hamming.Q15
