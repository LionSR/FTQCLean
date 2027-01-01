/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Transversal.CSSGates
import FTQCLean.Stabilizer.TopologicalCodes.ColorCode
import FTQCLean.Codes.Quantum.Transversal.ReedMuller
import FTQCLean.Stabilizer.Decoding.ClusterSearch
import FTQCLean.Stabilizer.GroupAlgebra.BivariateBicycle

/-!
# The quadratic-residue `[[79, 1, 15]]` code

The binary quadratic-residue code of length `79` is a `[79, 40, 15]` cyclic code; its even-weight
subcode `C`, a `[79, 39, 16]` code spanned by the cyclic shifts of `1 + ∑_{r ∈ Q} x^r` (`Q` the
nonzero squares mod `79`), is doubly even, and `C^⊥ = C ⊕ ⟨1⟩`. The self-dual CSS code `css` of
`C` is the `[[79, 1, 15]]` code of Jain et al. (arXiv:2408.12752, Table II), with transversal
`H` and `S` (`isSelfDual`, `isDoublyEven`, `numLogical`, `distance`).

**Proof of the distance.** `G = [P | I]` (identity on the last `39` coordinates) generates `C`,
and `ker G = C^⊥` is invariant under the cyclic shifts (`rot_mem`) and under the multiplier
`q ↦ 2 q` (`m2_mem`), whose powers are the multiplications by the `39` nonzero squares. A logical
operator outside the stabilizer is `1 + c` with `c ∈ C`, of weight `79 - wt(c) ≡ 3 (mod 4)`; below
`15` it has weight at most `11`. After a cyclic shift its coordinate `0` is `1`. The `39`
multipliers fix `0` and move the other `38` coordinates of an information set `I` of `C` so that
every nonzero coordinate is covered exactly `19` times (`cnt_eq`), so after one of them at most `4`
of those `38` coordinates are `1` (`exists_multiplier`). The vector is then determined by them
(`Hs`, `Pm`), and the search `search` (all `y ∈ F₂^{38}` of weight at most `4`, in chunks) shows
that its weight is never `3`, `7` or `11`.
-/

open Matrix Finset

namespace QR79

/-- The rows of `P`, as bit masks. -/
def pMask : List ℕ :=
  [224341072171, 448682144342, 897364288684, 643807694963, 137172531661, 274345063322, 548690126644,
    1097380253288, 872854488571, 697120068317, 483803872401, 967607744802, 1059381701487,
    933818191861, 579485599425, 248635462825, 497270925650, 994541851300, 1078664215651,
    835120423405, 759569177329, 367361699017, 734723398034, 421345077775, 842690155550,
    808858661143, 329046457093, 658092914186, 26995389759, 53990779518, 107981559036, 215963118072,
    431926236144, 863852472288, 714994112235, 518788592893, 1037577185786, 923738032863,
    661926349973]

/-- `P`, a `39 × 40` binary matrix. -/
def P : Matrix (Fin 39) (Fin 40) F2 :=
  Matrix.of fun i j => if (pMask.getD i 0).testBit j then 1 else 0

/-- The generator matrix `[P | I]`. -/
def G : Matrix (Fin 39) (Fin (40 + 39)) F2 :=
  Matrix.of fun i q => Fin.addCases (fun b => P i b) (fun a => if a = i then 1 else 0) q

theorem G_mul_G_transpose : G * Gᵀ = 0 := by decide +kernel

theorem four_dvd_row (i : Fin 39) : 4 ∣ hammingNorm (G.row i) := by
  revert i
  decide +kernel

/-! ### Cyclic invariance -/

/-- The cyclic shift `x ↦ (q ↦ x (q + r))`. -/
def rot (r : Fin 79) (x : Fin 79 → F2) : Fin 79 → F2 := fun q => x (q + r)

/-- The shifted generator matrix `G_{i, q - 1}`. -/
def Gr : Matrix (Fin 39) (Fin 79) F2 := Matrix.of fun i q => G i (q - 1)

/-- The rows of `N`, as bit masks. -/
def nMask : List ℕ :=
  [2, 4, 9, 17, 32, 64, 128, 257, 513, 1025, 2048, 4097, 8193, 16385, 32769, 65536, 131072, 262145,
    524289, 1048577, 2097153, 4194304, 8388609, 16777216, 33554433, 67108865, 134217728, 268435457,
    536870912, 1073741824, 2147483648, 4294967296, 8589934592, 17179869185, 34359738369,
    68719476736, 137438953473, 274877906945, 1]

/-- `N` with `Gr = N G`. -/
def N : Matrix (Fin 39) (Fin 39) F2 :=
  Matrix.of fun i j => if (nMask.getD i 0).testBit j then 1 else 0

theorem Gr_eq : Gr = N * G := by decide +kernel

theorem G_mulVec_rot_one (x : Fin 79 → F2) : G *ᵥ rot 1 x = Gr *ᵥ x := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Gr, Matrix.of_apply, rot]
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun q => by simp

theorem rot_one_mem {x : Fin 79 → F2} (hx : G *ᵥ x = 0) : G *ᵥ rot 1 x = 0 := by
  rw [G_mulVec_rot_one, Gr_eq, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

theorem rot_mem (r : Fin 79) {x : Fin 79 → F2} (hx : G *ᵥ x = 0) : G *ᵥ rot r x = 0 := by
  induction r using Fin.induction with
  | zero =>
    have : rot 0 x = x := by
      funext q
      simp [rot]
    rw [this]
    exact hx
  | succ i ih =>
    have : rot i.succ x = rot 1 (rot i.castSucc x) := by
      funext q
      simp only [rot]
      congr 1
      rw [← Fin.coeSucc_eq_succ]
      abel
    rw [this]
    exact rot_one_mem ih

theorem hammingNorm_rot (r : Fin 79) (x : Fin 79 → F2) : hammingNorm (rot r x) = hammingNorm x :=
  hammingNorm_comp_equiv (Equiv.addRight r) x

/-! ### The multiplier `q ↦ 2 q` -/

/-- Multiplication by `2` on `ℤ/79`, with inverse multiplication by `40`. -/
def m2 : Equiv.Perm (Fin 79) where
  toFun q := 2 * q
  invFun q := 40 * q
  left_inv q := by revert q; decide +kernel
  right_inv q := by revert q; decide +kernel

/-- `G` with its columns multiplied by `40`. -/
def Gm : Matrix (Fin 39) (Fin 79) F2 := Matrix.of fun i q => G i (40 * q)

/-- The rows of `N2`, as bit masks. -/
def n2Mask : List ℕ :=
  [21743617360, 86974469440, 347897877761, 279463596372, 5726601217, 22906404869, 91625619477,
    366502477909, 344755356676, 292125955393, 90198773845, 360795095380, 365412237313,
    348984198484, 275218976768, 22570861905, 90283447620, 361133790481, 366230114580, 343665869056,
    296358068563, 73303867421, 293215469684, 85966537857, 343866151429, 297696038213, 70065942597,
    280263770388, 336740608, 1346962433, 5387849733, 21551398932, 86205595728, 344822382913,
    292931584085, 93420798981, 373683195924, 382604477697, 417752764756]

/-- `N2` with `Gm = N2 G`. -/
def N2 : Matrix (Fin 39) (Fin 39) F2 :=
  Matrix.of fun i j => if (n2Mask.getD i 0).testBit j then 1 else 0

theorem Gm_eq : Gm = N2 * G := by decide +kernel

theorem G_mulVec_m2 (x : Fin 79 → F2) : G *ᵥ (x ∘ m2) = Gm *ᵥ x := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Gm, Matrix.of_apply, Function.comp_apply]
  refine Fintype.sum_equiv m2 _ _ fun q => ?_
  change G i q * x (2 * q) = G i (40 * (2 * q)) * x (2 * q)
  rw [show 40 * (2 * q) = q by revert q; decide +kernel]

theorem m2_mem {x : Fin 79 → F2} (hx : G *ᵥ x = 0) : G *ᵥ (x ∘ m2) = 0 := by
  rw [G_mulVec_m2, Gm_eq, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

theorem m2_pow_mem (k : ℕ) {x : Fin 79 → F2} (hx : G *ᵥ x = 0) :
    G *ᵥ (x ∘ ⇑(m2 ^ k)) = 0 := by
  induction k with
  | zero =>
    simpa using hx
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.coe_mul, ← Function.comp_assoc]
    exact m2_mem ih

theorem m2_pow_apply (k : ℕ) (q : Fin 79) : (m2 ^ k) q = 2 ^ k * q := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, mul_assoc]
    rfl

/-- The powers of `2` modulo `79`. -/
def pwList : List ℕ :=
  [1, 2, 4, 8, 16, 32, 64, 49, 19, 38, 76, 73, 67, 55, 31, 62, 45, 11, 22, 44, 9, 18, 36, 72, 65,
    51, 23, 46, 13, 26, 52, 25, 50, 21, 42, 5, 10, 20, 40]

/-- `2 ^ k` modulo `79`. -/
def pw (k : Fin 39) : Fin 79 := ⟨pwList.getD k 0 % 79, Nat.mod_lt _ (by norm_num)⟩

theorem two_pow_eq : ∀ k : Fin 39, (2 : Fin 79) ^ (k : ℕ) = pw k := by decide

/-! ### The information set -/

/-- The coordinates in the order `I ++ J`: an information set `I` of `C` (`0` first), then the
other `40`. -/
def lList : List ℕ :=
  [0, 13, 72, 8, 25, 11, 55, 50, 52, 36, 20, 45, 10, 5, 23, 1, 51, 21, 32, 44, 61, 41, 35, 17, 48,
    6, 70, 69, 71, 77, 3, 33, 53, 74, 34, 56, 78, 39, 24, 2, 4, 7, 9, 12, 14, 15, 16, 18, 19, 22,
    26, 27, 28, 29, 30, 31, 37, 38, 40, 42, 43, 46, 47, 49, 54, 57, 58, 59, 60, 62, 63, 64, 65, 66,
    67, 68, 73, 75, 76]

/-- The inverse order. -/
def lInv : List ℕ :=
  [0, 15, 39, 30, 40, 13, 25, 41, 3, 42, 12, 5, 43, 1, 44, 45, 46, 23, 47, 48, 10, 17, 49, 14, 38,
    4, 50, 51, 52, 53, 54, 55, 18, 31, 34, 22, 9, 56, 57, 37, 58, 21, 59, 60, 19, 11, 61, 62, 24,
    63, 7, 16, 8, 32, 64, 6, 35, 65, 66, 67, 68, 20, 69, 70, 71, 72, 73, 74, 75, 27, 26, 28, 2, 76,
    33, 77, 78, 29, 36]

/-- The reordering of the coordinates. -/
def σ : Equiv.Perm (Fin 79) where
  toFun j := ⟨lList.getD j 0 % 79, Nat.mod_lt _ (by norm_num)⟩
  invFun q := ⟨lInv.getD q 0 % 79, Nat.mod_lt _ (by norm_num)⟩
  left_inv j := by revert j; decide +kernel
  right_inv q := by revert q; decide +kernel

theorem σ_zero : σ 0 = 0 := by decide

/-- The coordinates `I \ {0}`. -/
def tau (j : Fin 38) : Fin 79 := σ (Fin.castAdd 40 j.succ)

/-- **Each nonzero coordinate is covered `19` times** by the `39` multiplied copies of
`I \ {0}`. -/
theorem cnt_eq : ∀ q : Fin 79,
    (∑ k : Fin 39, ∑ j : Fin 38, if pw k * tau j = q then 1 else 0) =
      if q = 0 then 0 else 19 := by
  decide +kernel

theorem sum_multiplier (f : Fin 79 → ℕ) :
    ∑ k : Fin 39, ∑ j : Fin 38, f (pw k * tau j) + 19 * f 0 = 19 * ∑ q, f q := by
  have e : ∑ k : Fin 39, ∑ j : Fin 38, f (pw k * tau j) =
      ∑ q, f q * (∑ k : Fin 39, ∑ j : Fin 38, if pw k * tau j = q then 1 else 0) := by
    calc ∑ k : Fin 39, ∑ j : Fin 38, f (pw k * tau j)
        = ∑ k : Fin 39, ∑ j : Fin 38, ∑ q, if pw k * tau j = q then f q else 0 := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = ∑ k : Fin 39, ∑ q, ∑ j : Fin 38, if pw k * tau j = q then f q else 0 :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ q, ∑ k : Fin 39, ∑ j : Fin 38, if pw k * tau j = q then f q else 0 :=
          Finset.sum_comm
      _ = _ := by
          simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [e]
  simp_rw [cnt_eq]
  have h2 : ∑ x : Fin 79, (if x = 0 then 19 * f x else 0) = 19 * f 0 := by simp
  rw [← h2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with hq
  · simp
  · ring

theorem exists_multiplier (y : Fin 79 → F2) (hy : y 0 ≠ 0) (hw : hammingNorm y ≤ 11) :
    ∃ k : Fin 39, hammingNorm (fun j : Fin 38 => y (pw k * tau j)) ≤ 4 := by
  by_contra h
  push Not at h
  have hs := sum_multiplier fun q => if y q ≠ 0 then 1 else 0
  beta_reduce at hs
  have hy' : hammingNorm y = ∑ q, if y q ≠ 0 then 1 else 0 := by
    rw [hammingNorm, Finset.card_filter]
  have hk : ∀ k : Fin 39, hammingNorm (fun j : Fin 38 => y (pw k * tau j)) =
      ∑ j : Fin 38, if y (pw k * tau j) ≠ 0 then 1 else 0 := fun k => by
    rw [hammingNorm, Finset.card_filter]
  have hge := Finset.card_nsmul_le_sum Finset.univ
    (fun k : Fin 39 => hammingNorm (fun j : Fin 38 => y (pw k * tau j))) 5 fun k _ => h k
  simp only [hk, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hge
  rw [show (if y 0 ≠ 0 then (1 : ℕ) else 0) = 1 by simp [hy], ← hy'] at hs
  omega

/-! ### The parity checks in the new order -/

/-- The rows of `Pm`, as bit masks. -/
def pmMask : List ℕ :=
  [114149572874, 280624728953, 371634268664, 495705853267, 368347411928, 186224059968,
    290644141003, 53863960283, 380177697551, 419737108690, 209778579000, 142317991994,
    200390986254, 5169624685, 127233594169, 357471815870, 172096659197, 334525149756, 547682670036,
    46083791211, 314362614069, 389010536277, 399402374112, 283326256129, 256624383861,
    318916960509, 1300614960, 124177791799, 62926855514, 537840351629, 2100651614, 12299072812,
    509566435415, 392725436573, 319082124442, 499448405359, 440684610374, 401072832090,
    173984251386, 529621436824]

/-- `Pm`, a `40 × 39` binary matrix. -/
def Pm : Matrix (Fin 40) (Fin 39) F2 :=
  Matrix.of fun j i => if (pmMask.getD j 0).testBit i then 1 else 0

/-- The parity-check matrix `[Pm | I]` of `C` in the order `I ++ J`. -/
def Hs : Matrix (Fin 40) (Fin (39 + 40)) F2 :=
  Matrix.of fun j q => Fin.addCases (fun i => Pm j i) (fun a => if a = j then 1 else 0) q

theorem Hs_row : ∀ i : Fin 39, Hs *ᵥ (fun q => G i (σ q)) = 0 := by decide +kernel

theorem Hs_mulVec {c : Fin 79 → F2} (hc : c ∈ LinearCode.ofGenerator G) : Hs *ᵥ (c ∘ σ) = 0 := by
  change c ∈ Submodule.span F2 (Set.range G.row) at hc
  induction hc using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    exact Hs_row i
  | zero => exact Matrix.mulVec_zero _
  | add a b _ _ ha hb =>
    change Hs *ᵥ (a ∘ σ + b ∘ σ) = 0
    rw [Matrix.mulVec_add, ha, hb, add_zero]
  | smul t a _ ha =>
    change Hs *ᵥ (t • (a ∘ σ)) = 0
    rw [Matrix.mulVec_smul, ha, smul_zero]

/-- A vector of `ker Hs` is determined by its first `39` coordinates. -/
theorem natAdd_eq_of_Hs {x : Fin (39 + 40) → F2} (hx : Hs *ᵥ x = 0) :
    (fun j : Fin 40 => x (Fin.natAdd 39 j)) = Pm *ᵥ fun i : Fin 39 => x (Fin.castAdd 40 i) := by
  funext j
  have h := congrFun hx j
  simp only [Hs, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_add, Fin.addCases_left,
    Fin.addCases_right, Pi.zero_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at h
  have h' := eq_neg_of_add_eq_zero_right h
  rw [ZMod.neg_eq_self_mod_two] at h'
  simpa [Matrix.mulVec, dotProduct] using h'

theorem hammingNorm_split' (x : Fin (39 + 40) → F2) :
    hammingNorm x = hammingNorm (fun i : Fin 39 => x (Fin.castAdd 40 i)) +
      hammingNorm (fun j : Fin 40 => x (Fin.natAdd 39 j)) := by
  simp only [hammingNorm, Finset.card_filter]
  rw [Fin.sum_univ_add]

/-! ### The search -/

/-- The number of set bits among the first `w` bits of `x`. -/
def popR (x w : ℕ) : ℕ := Nat.rec 0 (fun k r => r + (1 &&& (x >>> k))) w

theorem one_and_shiftRight (x k : ℕ) : (1 &&& (x >>> k)) = if x.testBit k then 1 else 0 := by
  have h : (1 &&& (x >>> k)) ≤ 1 := Nat.and_le_left
  unfold Nat.testBit
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h <;> simp [h]

theorem popR_eq (x w : ℕ) : popR x w = ∑ k ∈ range w, if x.testBit k then 1 else 0 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [Finset.sum_range_succ, ← ih, ← one_and_shiftRight]
    rfl

theorem popR_enc {a : ℕ} (v : Fin a → F2) :
    popR ((SyndromePacking.bitmask a).enc v) a = hammingNorm v := by
  rw [popR_eq]
  change ∑ k ∈ range a, (if (∑ j : Fin a, (v j).val * 2 ^ (j : ℕ)).testBit k then 1 else 0) = _
  rw [← Fin.sum_univ_eq_sum_range (fun k =>
    if (∑ j : Fin a, (v j).val * 2 ^ (j : ℕ)).testBit k then 1 else 0)]
  simp only [hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SyndromePacking.testBit_bitmask_sum v i]
  simp only [i.is_lt, ↓reduceDIte, Fin.eta]
  rcases F2.eq_zero_or_eq_one (v i) with h | h <;> simp [h]

/-- The columns `1, …, 38` of `Pm`. -/
def Pm' : Matrix (Fin 40) (Fin 38) F2 := Matrix.of fun j i => Pm j i.succ

/-- The offset `1 + Pm (0, 1, …, 1)`. -/
def v0 : Fin 40 → F2 := 1 + Pm *ᵥ Fin.cons 0 fun _ => 1

theorem v0_enc : (SyndromePacking.bitmask 40).enc v0 = 53993794288 := by decide +kernel

/-- The columns of `Pm'`, as bit masks. -/
def colMask : List ℕ :=
  [538347871177, 119910412544, 1026263088599, 993734938270, 311642811398, 521090704126,
    850978505428, 930891972959, 207456794082, 467440837816, 1006029609358, 475566926864,
    416244967540, 884312117653, 1097883930854, 791710569850, 30510282136, 986884883544,
    207011746763, 106710489465, 585496850516, 1091496283945, 778440396003, 725523580021,
    910816890623, 557620421894, 673979093736, 81083885091, 152351455816, 750809908282,
    350474885077, 696348240506, 651009233005, 245757268116, 988840677793, 735133877533,
    932561886760, 820925334366]

theorem colMask_length : colMask.length = 38 := rfl

theorem colMask_get (j : Fin colMask.length) :
    colMask.get j = (SyndromePacking.bitmask 40).enc (Pm'.col (finCongr colMask_length j)) := by
  revert j
  decide +kernel

/-- A step of the search: add a column to the syndrome and count it. -/
def step (s : ℕ × ℕ) (a : F2) (c : ℕ) : ℕ × ℕ :=
  ((SyndromePacking.bitmask 40).add s.1 ((SyndromePacking.bitmask 40).smul a c), s.2 + 1)

/-- The test at a leaf: the weight `1 + wt(y) + wt(v0 + Pm' y)` is not `3`, `7` or `11`. -/
def ok (s : ℕ × ℕ) : Bool :=
  let w := s.2 + 1 + popR s.1 40
  w != 3 && w != 7 && w != 11

theorem lowWeightState_step : ∀ (cols : List ℕ) (s : ℕ) (k : ℕ) (x : Fin cols.length → F2),
    lowWeightState step cols (s, k) x =
      (lowWeightState (fun s a c => (SyndromePacking.bitmask 40).add s
        ((SyndromePacking.bitmask 40).smul a c)) cols s x, k + hammingNorm x)
  | [], s, k, x => by
    simp [lowWeightState, hammingNorm]
  | c :: cs, s, k, x => by
    have ih := lowWeightState_step cs
    have hw := hammingNorm_fin_succ x
    simp only [lowWeightState]
    by_cases h0 : x 0 = 0
    · simp only [h0, ↓reduceIte] at hw ⊢
      rw [ih, hw, zero_add]
    · simp only [h0, ↓reduceIte] at hw ⊢
      rw [step, ih, hw]
      congr 1
      ring

/-- The open subproblems of the search after its first `d` columns. -/
def frontier : ℕ → List ℕ → ℕ → ℕ × ℕ → Bool → List (List ℕ × ℕ × (ℕ × ℕ) × Bool)
  | 0, cs, w, s, u => [(cs, w, s, u)]
  | _ + 1, [], w, s, u => [([], w, s, u)]
  | d + 1, c :: cs, w, s, u =>
    frontier d cs w s u ++
      (match w with
       | 0 => []
       | w + 1 => frontier d cs w (step s 1 c) true)

theorem lowWeightCheck_eq_all : ∀ (d : ℕ) (cs : List ℕ) (w : ℕ) (s : ℕ × ℕ) (u : Bool),
    lowWeightCheck step ok [1] cs w s u =
      (frontier d cs w s u).all fun p => lowWeightCheck step ok [1] p.1 p.2.1 p.2.2.1 p.2.2.2
  | 0, cs, w, s, u => by simp only [frontier, List.all_cons, List.all_nil, Bool.and_true]
  | d + 1, [], w, s, u => by simp only [frontier, List.all_cons, List.all_nil, Bool.and_true]
  | d + 1, c :: cs, 0, s, u => by
    change (lowWeightCheck step ok [1] cs 0 s u && true) = (frontier d cs 0 s u ++ []).all _
    rw [Bool.and_true, List.append_nil, lowWeightCheck_eq_all d]
  | d + 1, c :: cs, w + 1, s, u => by
    change (lowWeightCheck step ok [1] cs (w + 1) s u &&
        [1].all fun a => lowWeightCheck step ok [1] cs w (step s a c) true) =
      (frontier d cs (w + 1) s u ++ frontier d cs w (step s 1 c) true).all _
    rw [List.all_append, List.all_cons, List.all_nil, Bool.and_true, lowWeightCheck_eq_all d,
      lowWeightCheck_eq_all d]

/-- The open subproblems after the first `12` columns. -/
def frontierL : List (List ℕ × ℕ × (ℕ × ℕ) × Bool) :=
  frontier 12 colMask 4 (53993794288, 0) true

theorem chunk0 : ∀ x ∈ (frontierL.drop 0).take (1 - 0),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk1 : ∀ x ∈ (frontierL.drop 1).take (8 - 1),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk2 : ∀ x ∈ (frontierL.drop 8).take (33 - 8),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk3 : ∀ x ∈ (frontierL.drop 33).take (114 - 33),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk4 : ∀ x ∈ (frontierL.drop 114).take (260 - 114),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk5 : ∀ x ∈ (frontierL.drop 260).take (562 - 260),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk6 : ∀ x ∈ (frontierL.drop 562).take (794 - 562),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem frontierL_drop : frontierL.drop 794 = [] := by decide +kernel

/-- **The search**, over the words of weight at most `4` on the `38` columns of `Pm'`. -/
theorem search : lowWeightCheck step ok [1] colMask 4 (53993794288, 0) true = true := by
  rw [lowWeightCheck_eq_all 12, List.all_eq_true]
  intro x hx
  exact SyndromeSearch.forall_mem_of_chunks (F := frontierL) (a := 0)
    (P := fun x => lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true)
    (bs := [1, 8, 33, 114, 260, 562, 794])
    ⟨chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, frontierL_drop⟩ x
      (by rw [List.drop_zero]; exact hx)

/-- **`1 + wt(y) + wt(v0 + Pm' y)` is not `3`, `7` or `11`** for `wt(y) ≤ 4`. -/
theorem weight_ne (y : Fin 38 → F2) (hy : hammingNorm y ≤ 4) :
    1 + hammingNorm y + hammingNorm (v0 + Pm' *ᵥ y) ≠ 3 ∧
      1 + hammingNorm y + hammingNorm (v0 + Pm' *ᵥ y) ≠ 7 ∧
      1 + hammingNorm y + hammingNorm (v0 + Pm' *ᵥ y) ≠ 11 := by
  have h := (lowWeightCheck_eq_true_iff' step ok (nz := [1]) (by decide) colMask 4
    (53993794288, 0) true).1 search (y ∘ finCongr colMask_length) (Or.inl rfl)
    (by rw [hammingNorm_comp_equiv]; exact hy)
  have e := LinearCode.lowWeightState_enc (SyndromePacking.bitmask 40) colMask
    (fun j => Pm'.col (finCongr colMask_length j)) colMask_get v0 (y ∘ finCongr colMask_length)
  rw [v0_enc] at e
  rw [lowWeightState_step, e] at h
  have hsum : v0 + ∑ i, (y ∘ finCongr colMask_length) i •
      Pm'.col (finCongr colMask_length i) = v0 + Pm' *ᵥ y := by
    refine congrArg (v0 + ·) ?_
    refine (Equiv.sum_comp (finCongr colMask_length) fun j => y j • Pm'.col j).trans ?_
    funext i
    simp [Matrix.mulVec, dotProduct, Matrix.col, mul_comm]
  rw [hsum] at h
  simp only [ok, popR_enc, zero_add, hammingNorm_comp_equiv, Bool.and_eq_true, bne_iff_ne,
    ne_eq] at h
  refine ⟨fun e => h.1.1 (by omega), fun e => h.1.2 (by omega), fun e => h.2 (by omega)⟩

/-! ### The code -/

/-- The self-dual CSS code of the doubly-even `[79, 39, 16]` code generated by `G`. -/
def css : CSSCode (Fin (40 + 39)) := CSSCode.ofCheck G G G_mul_G_transpose

theorem css_C_X : css.C_X = LinearCode.ofGenerator G := rfl
theorem css_C_Z : css.C_Z = LinearCode.ofGenerator G := rfl

theorem isSelfDual : css.IsSelfDual := rfl

theorem isDoublyEven : css.IsDoublyEven := by
  intro x hx
  exact four_dvd_hammingNorm_of_span (S := Set.range G.row) isSelfDual.isWeaklySelfDual_C_X
    (by rintro _ ⟨i, rfl⟩; exact four_dvd_row i) x hx

/-- A right inverse of `G`. -/
def R : Matrix (Fin (40 + 39)) (Fin 39) F2 :=
  Matrix.of fun q j => if q = Fin.natAdd 40 j then 1 else 0

theorem G_mul_R : G * R = 1 := by decide +kernel

theorem finrank_C : Module.finrank F2 (LinearCode.ofGenerator G) = 39 := by
  rw [LinearCode.finrank_ofGenerator_of_mul_eq_one G_mul_R, Fintype.card_fin]

/-- **The code encodes one qubit.** -/
theorem numLogical : css.toStabCode.numLogical = 1 := by
  have h := css.numLogical_toStabCode_add
  rw [css_C_X, css_C_Z, finrank_C, Fintype.card_fin] at h
  omega

theorem one_mem_dual : (1 : Fin (40 + 39) → F2) ∈ css.C_Z.dual := by
  rw [css_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  decide +kernel

theorem hammingNorm_one : hammingNorm (1 : Fin (40 + 39) → F2) = 79 := by decide

theorem one_notMem : (1 : Fin (40 + 39) → F2) ∉ css.C_X := by
  intro h
  have := isDoublyEven _ h
  rw [hammingNorm_one] at this
  omega

/-- The `X`-logical candidates are the stabilizers and their complements. -/
theorem C_Z_dual_eq : css.C_Z.dual = css.C_X ⊔ Submodule.span F2 {(1 : Fin (40 + 39) → F2)} := by
  have h1ne : (1 : Fin (40 + 39) → F2) ≠ 0 := fun h0 => one_notMem (h0 ▸ css.C_X.zero_mem)
  have hle : css.C_X ⊔ Submodule.span F2 {(1 : Fin (40 + 39) → F2)} ≤ css.C_Z.dual :=
    sup_le css.orth ((Submodule.span_singleton_le_iff_mem _ _).2 one_mem_dual)
  have hinf : css.C_X ⊓ Submodule.span F2 {(1 : Fin (40 + 39) → F2)} = ⊥ := by
    refine eq_bot_iff.2 fun v hv => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv.2
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · simp
    · rw [one_smul] at hv
      exact absurd hv.1 one_notMem
  have hd := LinearCode.finrank_dual_add_finrank css.C_Z
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq css.C_X
    (Submodule.span F2 {(1 : Fin (40 + 39) → F2)})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton h1ne] at hsup
  rw [css_C_Z, finrank_C, Fintype.card_fin] at hd
  rw [css_C_X, finrank_C] at hsup
  have hfr : Module.finrank F2 ↥(css.C_X ⊔ Submodule.span F2 {(1 : Fin (40 + 39) → F2)}) =
      Module.finrank F2 css.C_Z.dual := by
    rw [css_C_X, hsup]
    rw [css_C_Z]
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hfr).symm

/-- The weight splits over the first `40` and the last `39` coordinates. -/
theorem hammingNorm_split (x : Fin (40 + 39) → F2) :
    hammingNorm x = hammingNorm (fun j : Fin 40 => x (Fin.castAdd 39 j)) +
      hammingNorm (fun i : Fin 39 => x (Fin.natAdd 40 i)) := by
  simp only [hammingNorm, Finset.card_filter]
  rw [Fin.sum_univ_add]

/-- A vector of `ker G` is determined by its first `40` coordinates. -/
theorem natAdd_eq_of_mulVec_eq_zero {x : Fin (40 + 39) → F2} (hx : G *ᵥ x = 0) :
    (fun i : Fin 39 => x (Fin.natAdd 40 i)) = P *ᵥ fun j : Fin 40 => x (Fin.castAdd 39 j) := by
  funext i
  have h := congrFun hx i
  simp only [G, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_add, Fin.addCases_left,
    Fin.addCases_right, Pi.zero_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at h
  have h' := eq_neg_of_add_eq_zero_right h
  rw [ZMod.neg_eq_self_mod_two] at h'
  simpa [Matrix.mulVec, dotProduct] using h'

/-- In the order `I ++ J`, a logical operator is determined by its coordinates `1, …, 38`. -/
theorem natAdd_eq_v0 {z : Fin 79 → F2} (hc : 1 + z ∈ LinearCode.ofGenerator G) (hz0 : z 0 = 1) :
    (fun j : Fin 40 => (z ∘ σ) (Fin.natAdd 39 j)) = v0 + Pm' *ᵥ fun j => z (tau j) := by
  have h := natAdd_eq_of_Hs (Hs_mulVec hc)
  have hcons : (fun i : Fin 39 => ((1 + z) ∘ σ) (Fin.castAdd 40 i)) =
      (Fin.cons 0 fun _ => 1) + Fin.cons 0 fun j => z (tau j) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change 1 + z (σ 0) = 0 + 0
      rw [σ_zero, hz0]
      rfl
    · change 1 + z (tau j) = 1 + z (tau j)
      rfl
  rw [hcons, Matrix.mulVec_add] at h
  have hP : Pm *ᵥ (Fin.cons 0 fun j => z (tau j)) = Pm' *ᵥ fun j => z (tau j) := by
    funext a
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      mul_zero, zero_add, Pm', Matrix.of_apply]
  rw [hP] at h
  funext a
  have ha := congrFun h a
  change 1 + z (σ (Fin.natAdd 39 a)) = _ at ha
  change z (σ (Fin.natAdd 39 a)) = (1 + (Pm *ᵥ Fin.cons 0 fun _ => 1) a) + (Pm' *ᵥ _) a
  rw [Pi.add_apply] at ha
  rw [add_assoc, ← ha, ← add_assoc, show (1 : F2) + 1 = 0 from rfl, zero_add]

/-- **Every `X`-logical operator outside the stabilizer has weight at least `15`.** -/
theorem xDistGE : css.XDistGE 15 := by
  intro x hx hlt
  have hker : G *ᵥ x = 0 := by
    have := hx
    rwa [css_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at this
  rw [C_Z_dual_eq, Submodule.mem_sup] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · simpa using hy
  · exfalso
    rw [one_smul] at hlt hker
    have hw := hammingNorm_one_add_add_hammingNorm y
    rw [Fintype.card_fin, add_comm (1 : Fin (40 + 39) → F2)] at hw
    obtain ⟨m, hm⟩ := isDoublyEven y hy
    -- a nonzero coordinate
    obtain ⟨r, hr⟩ : ∃ r : Fin 79, (y + 1) r ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : y + 1 = 0 := funext h
      rw [h0, hammingNorm_zero] at hw
      omega
    -- shift it to `0`
    have hx1 := rot_mem r hker
    have hw1 := hammingNorm_rot r (y + 1)
    have h10 : rot r (y + 1) 0 ≠ 0 := by simpa [rot] using hr
    obtain ⟨k, hk⟩ := exists_multiplier (rot r (y + 1)) h10 (by omega)
    -- multiply
    set z := rot r (y + 1) ∘ ⇑(m2 ^ (k : ℕ)) with hzdef
    have hzker : G *ᵥ z = 0 := m2_pow_mem k hx1
    have hzw : hammingNorm z = hammingNorm (rot r (y + 1)) := hammingNorm_comp_equiv _ _
    have hz0 : z 0 = 1 := by
      have : z 0 = rot r (y + 1) 0 := by
        simp only [hzdef, Function.comp_apply, m2_pow_apply, mul_zero]
      rw [this]
      exact F2.eq_one_of_ne_zero h10
    have hzt : (fun j : Fin 38 => z (tau j)) = fun j => rot r (y + 1) (pw k * tau j) := by
      funext j
      simp only [hzdef, Function.comp_apply, m2_pow_apply, two_pow_eq]
    rw [← hzt] at hk
    -- `1 + z ∈ C`
    have hzmem : z ∈ css.C_Z.dual := by
      rw [css_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
      exact hzker
    rw [C_Z_dual_eq] at hzmem
    have hc : 1 + z ∈ LinearCode.ofGenerator G := by
      obtain ⟨c, hcC, w, hw', hcw⟩ := Submodule.mem_sup.1 hzmem
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw'
      rcases F2.eq_zero_or_eq_one a with rfl | rfl
      · exfalso
        rw [zero_smul, add_zero] at hcw
        rw [← hcw] at hzw
        obtain ⟨t, ht⟩ := isDoublyEven c hcC
        omega
      · rw [one_smul] at hcw
        rw [← hcw, add_comm c, ← add_assoc, show (1 : Fin (40 + 39) → F2) + 1 = 0 by
          funext q; rfl, zero_add]
        exact hcC
    -- the weight
    have hs := hammingNorm_split' (z ∘ σ)
    have hσ : hammingNorm (z ∘ σ) = hammingNorm z := hammingNorm_comp_equiv σ z
    rw [natAdd_eq_v0 hc hz0] at hs
    have hfirst := hammingNorm_fin_succ (fun i : Fin 39 => (z ∘ σ) (Fin.castAdd 40 i))
    have hf0 : (z ∘ σ) (Fin.castAdd 40 (0 : Fin 39)) = 1 := by
      change z (σ 0) = 1
      rw [σ_zero, hz0]
    simp only [hf0, one_ne_zero, ↓reduceIte] at hfirst
    have hft : (fun j : Fin 38 => (z ∘ σ) (Fin.castAdd 40 j.succ)) = fun j => z (tau j) := rfl
    rw [hft] at hfirst
    have hne := weight_ne _ hk
    omega

/-- A weight-`15` `X`-logical operator. -/
def logicalX : Fin (40 + 39) → F2 :=
  fun q => if (2435276502086810667120 : ℕ).testBit q then 1 else 0

theorem logicalX_mem_dual : logicalX ∈ css.C_X.dual := by
  rw [css_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  decide +kernel

theorem hammingNorm_logicalX : hammingNorm logicalX = 15 := by decide +kernel

/-- **The distance is `15`.** -/
theorem distance : css.toStabCode.distance = 15 := by
  rw [isSelfDual.distance_toStabCode]
  refine le_antisymm ?_ (CSSCode.le_xDistance_iff.2 xDistGE)
  have hle := CSSCode.xDistance_le_of_anticomm G_mul_G_transpose (x := logicalX) (z := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [hammingNorm_logicalX] at hle
  exact hle

/-- Transversal `H` preserves the code space. -/
theorem transversalH_codeSpace :
    css.toStabCode.codeSpace.map (Clifford.transversalH (Fin (40 + 39))).mulVecLin =
      css.toStabCode.codeSpace :=
  isSelfDual.map_codeSpace_transversalH

/-- Transversal `S` preserves the code space. -/
theorem transversalS_codeSpace :
    css.toStabCode.codeSpace.map (Clifford.transversalS (Fin (40 + 39))).mulVecLin =
      css.toStabCode.codeSpace :=
  isSelfDual.map_codeSpace_transversalS isDoublyEven

end QR79

