/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Transversal
import FTQCLean.Stabilizer.ColorCode
import FTQCLean.Codes.Quantum.ReedMuller
import FTQCLean.Stabilizer.ClusterSearch
import FTQCLean.Stabilizer.BivariateBicycle

/-!
# The quadratic-residue `[[79, 1, 15]]` code

The binary quadratic-residue code of length `79` is a `[79, 40, 15]` cyclic code; its even-weight
subcode `C`, a `[79, 39, 16]` code spanned by the cyclic shifts of `1 + ∑_{r ∈ Q} x^r` (`Q` the
nonzero squares mod `79`), is doubly even, and `C^⊥ = C ⊕ ⟨1⟩`. The self-dual CSS code `css` of
`C` is the `[[79, 1, 15]]` code of Jain et al. (arXiv:2408.12752, Table II), with transversal
`H` and `S` (`isSelfDual`, `isDoublyEven`, `numLogical`, `distance`).

**Proof of the distance.** `G = [P | I]` (identity on the last `39` coordinates) generates `C`,
and `ker G = C^⊥` is invariant under the cyclic shift (`G_mulVec_rot_one`, `Gr_eq`). A logical
operator outside the stabilizer is `1 + c` with `c ∈ C`, of weight `79 - wt(c) ≡ 3 (mod 4)`; below
`15` it has weight at most `11`. The `79` windows of `40` cyclically consecutive coordinates cover
every coordinate `40` times (`sum_window`), so one of them carries weight at most `5`
(`exists_window_le`); after a cyclic shift this is the first window, which determines the vector
through `P`. The search `search` (all `y ∈ F₂^{40}` of weight at most `5`, in chunks) shows that
`wt(y) + wt(P y)` is never `3`, `7` or `11`.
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

/-! ### Windows -/

/-- The window of `40` cyclically consecutive coordinates starting at `r`. -/
def window (r : Fin 79) (x : Fin 79 → F2) : Fin 40 → F2 :=
  fun j => x (⟨j, by omega⟩ + r)

theorem sum_window (x : Fin 79 → F2) :
    ∑ r : Fin 79, hammingNorm (window r x) = 40 * hammingNorm x := by
  have h1 : ∀ r : Fin 79, hammingNorm (window r x) =
      ∑ j : Fin 40, if x (⟨j, by omega⟩ + r) ≠ 0 then 1 else 0 := fun r => by
    rw [hammingNorm, Finset.card_filter]
    rfl
  have h2 : hammingNorm x = ∑ q : Fin 79, if x q ≠ 0 then 1 else 0 := by
    rw [hammingNorm, Finset.card_filter]
  have h3 : ∀ j : Fin 40, ∑ r : Fin 79, (if x (⟨j, by omega⟩ + r) ≠ 0 then 1 else 0) =
      ∑ q : Fin 79, (if x q ≠ 0 then 1 else 0) := fun j =>
    Fintype.sum_equiv (Equiv.addLeft (⟨j, by omega⟩ : Fin 79)) _ _ fun r => rfl
  rw [Finset.sum_congr rfl fun r _ => h1 r, Finset.sum_comm, Finset.sum_congr rfl fun j _ => h3 j,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, h2]

theorem exists_window_le (x : Fin 79 → F2) (hx : hammingNorm x ≤ 11) :
    ∃ r : Fin 79, hammingNorm (window r x) ≤ 5 := by
  by_contra h
  push Not at h
  have hs := Finset.card_nsmul_le_sum univ (fun r => hammingNorm (window r x)) 6
    fun r _ => h r
  rw [sum_window, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  omega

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

/-- The columns of `P`, as bit masks. -/
def colMask : List ℕ :=
  [464237950745, 224341072171, 448682144342, 261886612405, 523773224810, 137172531661, 274345063322,
    548690126644, 84125759857, 168251519714, 336503039428, 483803872401, 57434082875, 114868165750,
    229736331500, 459472663000, 248635462825, 497270925650, 49827063229, 99654126458, 199308252916,
    398616505832, 367361699017, 305048694411, 421345077775, 172377744135, 344755488270,
    329046457093, 503313858835, 26995389759, 53990779518, 107981559036, 215963118072, 431926236144,
    159838785785, 319677571570, 518788592893, 126749220579, 253498441158, 506996882316]

theorem colMask_length : colMask.length = 40 := rfl

theorem colMask_get (j : Fin colMask.length) :
    colMask.get j = (SyndromePacking.bitmask 39).enc (P.col (finCongr colMask_length j)) := by
  revert j
  decide +kernel

/-- A step of the search: add a column to the syndrome and count it. -/
def step (s : ℕ × ℕ) (a : F2) (c : ℕ) : ℕ × ℕ :=
  ((SyndromePacking.bitmask 39).add s.1 ((SyndromePacking.bitmask 39).smul a c), s.2 + 1)

/-- The test at a leaf: the weight `wt(y) + wt(P y)` is not `3`, `7` or `11`. -/
def ok (s : ℕ × ℕ) : Bool :=
  let w := s.2 + popR s.1 39
  w != 3 && w != 7 && w != 11

theorem lowWeightState_step : ∀ (cols : List ℕ) (s : ℕ) (k : ℕ) (x : Fin cols.length → F2),
    lowWeightState step cols (s, k) x =
      (lowWeightState (fun s a c => (SyndromePacking.bitmask 39).add s
        ((SyndromePacking.bitmask 39).smul a c)) cols s x, k + hammingNorm x)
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

/-- The open subproblems after the first `20` columns. -/
def frontierL : List (List ℕ × ℕ × (ℕ × ℕ) × Bool) := frontier 20 colMask 5 (0, 0) true

theorem chunk0 : ∀ x ∈ (frontierL.drop 0).take (1 - 0),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk1 : ∀ x ∈ (frontierL.drop 1).take (2 - 1),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk2 : ∀ x ∈ (frontierL.drop 2).take (4 - 2),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk3 : ∀ x ∈ (frontierL.drop 4).take (8 - 4),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk4 : ∀ x ∈ (frontierL.drop 8).take (16 - 8),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk5 : ∀ x ∈ (frontierL.drop 16).take (24 - 16),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk6 : ∀ x ∈ (frontierL.drop 24).take (36 - 24),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk7 : ∀ x ∈ (frontierL.drop 36).take (63 - 36),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk8 : ∀ x ∈ (frontierL.drop 63).take (71 - 63),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk9 : ∀ x ∈ (frontierL.drop 71).take (120 - 71),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk10 : ∀ x ∈ (frontierL.drop 120).take (128 - 120),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk11 : ∀ x ∈ (frontierL.drop 128).take (219 - 128),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk12 : ∀ x ∈ (frontierL.drop 219).take (227 - 219),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk13 : ∀ x ∈ (frontierL.drop 227).take (326 - 227),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk14 : ∀ x ∈ (frontierL.drop 326).take (388 - 326),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk15 : ∀ x ∈ (frontierL.drop 388).take (485 - 388),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk16 : ∀ x ∈ (frontierL.drop 485).take (639 - 485),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk17 : ∀ x ∈ (frontierL.drop 639).take (695 - 639),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk18 : ∀ x ∈ (frontierL.drop 695).take (902 - 695),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk19 : ∀ x ∈ (frontierL.drop 902).take (1028 - 902),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk20 : ∀ x ∈ (frontierL.drop 1028).take (1123 - 1028),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk21 : ∀ x ∈ (frontierL.drop 1123).take (1410 - 1123),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk22 : ∀ x ∈ (frontierL.drop 1410).take (1587 - 1410),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk23 : ∀ x ∈ (frontierL.drop 1587).take (1643 - 1587),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk24 : ∀ x ∈ (frontierL.drop 1643).take (1850 - 1643),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk25 : ∀ x ∈ (frontierL.drop 1850).take (2380 - 1850),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk26 : ∀ x ∈ (frontierL.drop 2380).take (2388 - 2380),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk27 : ∀ x ∈ (frontierL.drop 2388).take (2487 - 2388),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk28 : ∀ x ∈ (frontierL.drop 2487).take (2808 - 2487),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk29 : ∀ x ∈ (frontierL.drop 2808).take (3452 - 2808),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk30 : ∀ x ∈ (frontierL.drop 3452).take (3481 - 3452),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk31 : ∀ x ∈ (frontierL.drop 3481).take (3580 - 3481),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk32 : ∀ x ∈ (frontierL.drop 3580).take (3901 - 3580),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk33 : ∀ x ∈ (frontierL.drop 3901).take (4545 - 3901),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk34 : ∀ x ∈ (frontierL.drop 4545).take (4944 - 4545),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk35 : ∀ x ∈ (frontierL.drop 4944).take (4952 - 4944),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk36 : ∀ x ∈ (frontierL.drop 4952).take (5051 - 4952),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk37 : ∀ x ∈ (frontierL.drop 5051).take (5372 - 5051),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk38 : ∀ x ∈ (frontierL.drop 5372).take (6016 - 5372),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk39 : ∀ x ∈ (frontierL.drop 6016).take (6756 - 6016),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk40 : ∀ x ∈ (frontierL.drop 6756).take (6893 - 6756),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk41 : ∀ x ∈ (frontierL.drop 6893).take (6992 - 6893),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk42 : ∀ x ∈ (frontierL.drop 6992).take (7313 - 6992),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk43 : ∀ x ∈ (frontierL.drop 7313).take (7957 - 7313),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk44 : ∀ x ∈ (frontierL.drop 7957).take (8697 - 7957),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk45 : ∀ x ∈ (frontierL.drop 8697).take (9402 - 8697),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk46 : ∀ x ∈ (frontierL.drop 9402).take (9410 - 9402),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk47 : ∀ x ∈ (frontierL.drop 9410).take (9509 - 9410),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk48 : ∀ x ∈ (frontierL.drop 9509).take (9830 - 9509),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk49 : ∀ x ∈ (frontierL.drop 9830).take (10474 - 9830),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk50 : ∀ x ∈ (frontierL.drop 10474).take (11214 - 10474),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk51 : ∀ x ∈ (frontierL.drop 11214).take (12049 - 11214),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk52 : ∀ x ∈ (frontierL.drop 12049).take (12618 - 12049),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk53 : ∀ x ∈ (frontierL.drop 12618).take (12675 - 12618),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk54 : ∀ x ∈ (frontierL.drop 12675).take (12947 - 12675),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk55 : ∀ x ∈ (frontierL.drop 12947).take (13414 - 12947),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk56 : ∀ x ∈ (frontierL.drop 13414).take (14097 - 13414),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk57 : ∀ x ∈ (frontierL.drop 14097).take (15133 - 14097),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk58 : ∀ x ∈ (frontierL.drop 15133).take (15960 - 15133),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk59 : ∀ x ∈ (frontierL.drop 15960).take (16666 - 15960),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk60 : ∀ x ∈ (frontierL.drop 16666).take (16723 - 16666),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk61 : ∀ x ∈ (frontierL.drop 16723).take (16995 - 16723),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk62 : ∀ x ∈ (frontierL.drop 16995).take (17462 - 16995),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk63 : ∀ x ∈ (frontierL.drop 17462).take (18145 - 17462),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk64 : ∀ x ∈ (frontierL.drop 18145).take (19181 - 18145),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk65 : ∀ x ∈ (frontierL.drop 19181).take (20008 - 19181),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk66 : ∀ x ∈ (frontierL.drop 20008).take (21334 - 20008),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem chunk67 : ∀ x ∈ (frontierL.drop 21334).take (21700 - 21334),
    lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true := by
  decide +kernel

theorem frontierL_drop : frontierL.drop 21700 = [] := by decide +kernel

/-- **The search**, over the words of weight at most `5` on the `40` columns of `P`. -/
theorem search : lowWeightCheck step ok [1] colMask 5 (0, 0) true = true := by
  rw [lowWeightCheck_eq_all 20, List.all_eq_true]
  intro x hx
  exact SyndromeSearch.forall_mem_of_chunks (F := frontierL) (a := 0)
    (P := fun x => lowWeightCheck step ok [1] x.1 x.2.1 x.2.2.1 x.2.2.2 = true)
    (bs := [1, 2, 4, 8, 16, 24, 36, 63, 71, 120, 128, 219, 227, 326, 388, 485, 639, 695, 902, 1028,
      1123, 1410, 1587, 1643, 1850, 2380, 2388, 2487, 2808, 3452, 3481, 3580, 3901, 4545, 4944,
      4952, 5051, 5372, 6016, 6756, 6893, 6992, 7313, 7957, 8697, 9402, 9410, 9509, 9830, 10474,
      11214, 12049, 12618, 12675, 12947, 13414, 14097, 15133, 15960, 16666, 16723, 16995, 17462,
      18145, 19181, 20008, 21334, 21700])
    ⟨chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9,
      chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18,
      chunk19, chunk20, chunk21, chunk22, chunk23, chunk24, chunk25, chunk26, chunk27,
      chunk28, chunk29, chunk30, chunk31, chunk32, chunk33, chunk34, chunk35, chunk36,
      chunk37, chunk38, chunk39, chunk40, chunk41, chunk42, chunk43, chunk44, chunk45,
      chunk46, chunk47, chunk48, chunk49, chunk50, chunk51, chunk52, chunk53, chunk54,
      chunk55, chunk56, chunk57, chunk58, chunk59, chunk60, chunk61, chunk62, chunk63,
      chunk64, chunk65, chunk66, chunk67, frontierL_drop⟩ x (by rw [List.drop_zero]; exact hx)

/-- **`wt(y) + wt(P y)` is not `3`, `7` or `11`** for `wt(y) ≤ 5`. -/
theorem weight_ne (y : Fin 40 → F2) (hy : hammingNorm y ≤ 5) :
    hammingNorm y + hammingNorm (P *ᵥ y) ≠ 3 ∧ hammingNorm y + hammingNorm (P *ᵥ y) ≠ 7 ∧
      hammingNorm y + hammingNorm (P *ᵥ y) ≠ 11 := by
  have h := (lowWeightCheck_eq_true_iff' step ok (nz := [1]) (by decide) colMask 5 (0, 0)
    true).1 search (y ∘ finCongr colMask_length) (Or.inl rfl)
    (by rw [hammingNorm_comp_equiv]; exact hy)
  have e := LinearCode.lowWeightState_enc (SyndromePacking.bitmask 39) colMask
    (fun j => P.col (finCongr colMask_length j)) colMask_get 0 (y ∘ finCongr colMask_length)
  have e0 : (SyndromePacking.bitmask 39).enc 0 = 0 := by simp [SyndromePacking.bitmask]
  rw [e0] at e
  rw [lowWeightState_step, e] at h
  have hsum : (0 : Fin 39 → F2) + ∑ i, (y ∘ finCongr colMask_length) i •
      P.col (finCongr colMask_length i) = P *ᵥ y := by
    rw [zero_add]
    refine (Equiv.sum_comp (finCongr colMask_length) fun j => y j • P.col j).trans ?_
    funext i
    simp [Matrix.mulVec, dotProduct, Matrix.col, mul_comm]
  rw [hsum] at h
  simp only [ok, popR_enc, zero_add, hammingNorm_comp_equiv, Bool.and_eq_true, bne_iff_ne,
    ne_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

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
    obtain ⟨r, hr⟩ := exists_window_le (y + 1) (by omega)
    have hz := rot_mem r hker
    have hzw := hammingNorm_rot r (y + 1)
    have hs := hammingNorm_split (rot r (y + 1))
    have e := congrArg hammingNorm (natAdd_eq_of_mulVec_eq_zero hz)
    have hwin : (fun j : Fin 40 => rot r (y + 1) (Fin.castAdd 39 j)) = window r (y + 1) := rfl
    rw [hwin] at hs e
    have hne := weight_ne _ hr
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

