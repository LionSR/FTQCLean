/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.HammingFive

/-!
# The quantum Hamming bound for every qubit code of distance 3, 4, 6, 7 and 8

Zhang and Chen (*Degeneracy Cannot Violate the Quantum Hamming Bound*, arXiv:2606.15558) prove:

> **Theorem 1.** Every exact binary quantum subspace code ((n, K, d)) with K > 1 satisfies
> Eq. (1),

where Eq. (1) is `K V_t(n) ≤ 2ⁿ`, with `V_t(n) = ∑_{j ≤ t} 3^j (n choose j)` and
`t = ⌊(d − 1)/2⌋`. This file proves the cases `t = 1` and `t = 3`
(`QCode.hamming_bound_three`, `QCode.hamming_bound_seven`). The case `t = 2` is
`QCode.hamming_bound_five`. The even distances follow as in the source ("It suffices to prove the
case d = 2t + 1, since a code of distance 2t + 2 also has distance at least 2t + 1"):
`QCode.hamming_bound_four`, `QCode.hamming_bound_six`, `QCode.hamming_bound_eight`.

**Proof, for every `t` (`QCode.hamming_bound_of_lloyd`).** The Li–Xing linear program
`QCode.liXing` with `f i = L_t(i)²` and the two-centre identity
`Pauli.sum_lloyd_sq_mul_krawtchouk` reduce the bound to `V_t(n) c(s) ≤ L_t(s)²` for
`1 ≤ s ≤ 2t`. Here `c(s)` is the number of words within distance `t` of both `0` and a word `z` of
weight `s`. It is bounded by counting each word `y` according to its exact set `Q` of nonzero
coordinates off the support `T` of `z`, and its exact set `R` of coordinates of `T` where it is
neither `0` nor `z`:
`#T + #R + 2 #Q ≤ wt y + wt (y + z) ≤ 2 t`, and there are at most `2^#T 3^#Q` words with given
`Q` and `R` (`QHBGen.card_inter_le`). The resulting inequalities
`V_t(n) B_t(n, s) ≤ L_t(s)²` are, for `t = 1, 3` and `n ≥ 6 t − 1`, polynomial inequalities in
`n − (6t − 1)` with nonnegative coefficients. For `n < 6 t − 1` no code with `K ≥ 2` exists, by
Rains' bound, here proved by exact shadow certificates (`QCode.not_distGE_three_of_card_le_four`,
`QCode.not_distGE_seven_of_card_le_sixteen`).

Zhang–Chen's general proof of `R_{n,t}(s) ≤ 1` (their supplementary sections S2–S8) is not used.
The bound for other `t` is not proved here.
-/

open Finset Module

namespace QHBGen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The words within distance `t` of both `0` and `z`. -/
def inter (t : ℕ) (z : ι → F2 × F2) : Finset (ι → F2 × F2) :=
  univ.filter fun y => hammingNorm y ≤ t ∧ hammingNorm (y + z) ≤ t

/-- The nonzero coordinates of `y` off the support of `z`. -/
def outS (z y : ι → F2 × F2) : Finset ι := univ.filter fun q => z q = 0 ∧ y q ≠ 0

/-- The coordinates of the support of `z` where `y` is neither `0` nor `z`. -/
def badS (z y : ι → F2 × F2) : Finset ι := univ.filter fun p => z p ≠ 0 ∧ y p ≠ 0 ∧ y p ≠ z p

theorem card_sdiff_pair (a : F2 × F2) (ha : a ≠ 0) : #(univ \ {0, a}) = 2 := by
  revert a; decide

theorem card_sdiff_zero : #((univ : Finset (F2 × F2)) \ {0}) = 3 := by decide

/-- **The count of `c(z)`.** With `T` the support of `z`:
`#(inter t z) ≤ ∑_{Q ⊆ Tᶜ} ∑_{R ⊆ T} [#T + #R + 2 #Q ≤ 2t] 2^#T 3^#Q`. -/
theorem card_inter_le (t : ℕ) (z : ι → F2 × F2) :
    #(inter t z) ≤ ∑ Q ∈ (univ.filter fun q => z q = 0).powerset,
      ∑ R ∈ (univ.filter fun p => z p ≠ 0).powerset,
        if #{p | z p ≠ 0} + #R + 2 * #Q ≤ 2 * t then 2 ^ #{p | z p ≠ 0} * 3 ^ #Q else 0 := by
  set T := univ.filter fun p => z p ≠ 0
  set A := univ.filter fun q => z q = 0
  have hmaps : ∀ y ∈ inter t z, (outS z y, badS z y) ∈ A.powerset ×ˢ T.powerset := by
    intro y _
    simp only [mem_product, mem_powerset]
    exact ⟨fun q hq => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2.1⟩,
      fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.1⟩⟩
  rw [card_eq_sum_card_fiberwise hmaps, sum_product]
  refine sum_le_sum fun Q hQ => sum_le_sum fun R hR => ?_
  have hQA := mem_powerset.1 hQ
  have hRT := mem_powerset.1 hR
  split_ifs with hadm
  · -- the fibre lies in a box of `2^#T 3^#Q` words
    set S : ι → Finset (F2 × F2) := fun p => if z p ≠ 0 then
      (if p ∈ R then univ \ {0, z p} else {0, z p}) else (if p ∈ Q then univ \ {0} else {0})
    refine (QHBFive.card_le_prod S fun y hy p => ?_).trans ?_
    · obtain ⟨-, hyQR⟩ := mem_filter.1 hy
      simp only [Prod.mk.injEq] at hyQR
      obtain ⟨hO, hB⟩ := hyQR
      have hO' : ∀ q, q ∈ Q ↔ z q = 0 ∧ y q ≠ 0 := fun q => by rw [← hO]; simp [outS]
      have hB' : ∀ p, p ∈ R ↔ z p ≠ 0 ∧ y p ≠ 0 ∧ y p ≠ z p := fun p => by
        rw [← hB]; simp [badS]
      simp only [S]
      split_ifs with hp hpR hpQ
      · obtain ⟨-, h1, h2⟩ := (hB' p).1 hpR
        simp [h1, h2]
      · have h := hB' p
        simp only [hpR, false_iff, not_and, not_not] at h
        by_cases hy0 : y p = 0
        · simp [hy0]
        · simp [h hp hy0]
      · obtain ⟨-, h1⟩ := (hO' p).1 hpQ
        simp [h1]
      · have h := hO' p
        simp only [hpQ, false_iff, not_and, not_not] at h
        simp [h (not_not.1 hp)]
    · have hc : ∀ p, #(S p) = if z p ≠ 0 then 2 else if p ∈ Q then 3 else 1 := by
        intro p
        by_cases hp : z p ≠ 0
        · simp only [S]
          split_ifs
          · exact card_sdiff_pair _ hp
          · exact card_pair (Ne.symm hp)
        · simp only [S]
          split_ifs
          · exact card_sdiff_zero
          · rfl
      rw [prod_congr rfl fun p _ => hc p, prod_ite, prod_const]
      refine Nat.mul_le_mul le_rfl ?_
      rw [prod_ite, prod_const, prod_const_one, mul_one, filter_filter]
      refine (Nat.pow_le_pow_right (by norm_num) (card_le_card fun q hq => ?_))
      obtain ⟨-, -, hq⟩ := mem_filter.1 hq
      exact hq
  · -- an inadmissible pair has an empty fibre
    refine le_of_eq (card_eq_zero.2 (eq_empty_of_forall_notMem fun y hy => hadm ?_))
    obtain ⟨hyi, hyQR⟩ := mem_filter.1 hy
    simp only [Prod.mk.injEq] at hyQR
    obtain ⟨hO, hB⟩ := hyQR
    have key := QHBFive.card_add_card_add_two_mul_le y z
    have h := (mem_filter.1 hyi).2
    rw [← hO, ← hB]
    have key' : #T + #(badS z y) + 2 * #(outS z y) ≤ hammingNorm y + hammingNorm (y + z) := key
    omega

/-- The bound `B_t(n, s) = ∑_{j ≤ n - s} ∑_{r ≤ s} (n-s choose j) (s choose r)
[s + r + 2 j ≤ 2 t] 2^s 3^j`. -/
def B (t n s : ℕ) : ℕ :=
  ∑ j ∈ range (n - s + 1), ∑ r ∈ range (s + 1),
    (n - s).choose j * s.choose r * (if s + r + 2 * j ≤ 2 * t then 2 ^ s * 3 ^ j else 0)

theorem card_inter_le_B (t : ℕ) (z : ι → F2 × F2) :
    #(inter t z) ≤ B t (Fintype.card ι) #{p | z p ≠ 0} := by
  refine (card_inter_le t z).trans (le_of_eq ?_)
  have hA : #{q | z q = 0} = Fintype.card ι - #{p | z p ≠ 0} := by
    have := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun p : ι => z p ≠ 0)
    simp only [not_not, card_univ] at this
    omega
  rw [B, ← hA]
  rw [sum_powerset_apply_card (f := fun j => ∑ R ∈ (univ.filter fun p => z p ≠ 0).powerset,
    if #{p | z p ≠ 0} + #R + 2 * j ≤ 2 * t then 2 ^ #{p | z p ≠ 0} * 3 ^ j else 0)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_powerset_apply_card (f := fun r =>
    if #{p | z p ≠ 0} + r + 2 * j ≤ 2 * t then 2 ^ #{p | z p ≠ 0} * 3 ^ j else 0)]
  simp only [smul_eq_mul, mul_sum]
  refine sum_congr rfl fun r _ => by ring

theorem inter_eq_empty (t : ℕ) (z : ι → F2 × F2) (h : 2 * t < #{p | z p ≠ 0}) :
    inter t z = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy => ?_
  have key := QHBFive.card_add_card_add_two_mul_le y z
  have := (mem_filter.1 hy).2
  omega

/-! ### From words to Pauli vectors -/

theorem card_inter_symp (t : ℕ) (z : Symp ι F2) :
    #{y : Symp ι F2 | Symp.weight y ≤ t ∧ Symp.weight (y + z) ≤ t} =
      #(inter t (Pauli.sympWord ι z)) := by
  refine card_equiv (Pauli.sympWord ι) fun y => ?_
  simp [inter, ← Pauli.hammingNorm_sympWord, QHBFive.sympWord_add]

theorem card_ball (t : ℕ) :
    #{y : Symp ι F2 | Symp.weight y ≤ t ∧ Symp.weight (y + 0) ≤ t} =
      ∑ i ∈ range (t + 1), 3 ^ i * (Fintype.card ι).choose i := by
  have h := Symp.card_weight_lt (ι := ι) (t + 1)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  simp only [add_zero, and_self]
  rw [show (univ.filter fun y : Symp ι F2 => Symp.weight y ≤ t) =
    univ.filter fun y => Symp.weight y < t + 1 from by ext; simp, h]
  exact sum_congr rfl fun i _ => mul_comm _ _


theorem cast_choose_three (a : ℕ) : (a.choose 3 : ℝ) = a * (a - 1) * (a - 2) / 6 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, ih, Nat.cast_choose_two]
    push_cast; ring

/-- Only `j ≤ t` contributes to `B_t(n, s)`. -/
theorem B_eq {t n s : ℕ} (h : t ≤ n - s) : B t n s = ∑ j ∈ range (t + 1),
    ∑ r ∈ range (s + 1), (n - s).choose j * s.choose r *
      (if s + r + 2 * j ≤ 2 * t then 2 ^ s * 3 ^ j else 0) := by
  unfold B
  refine (sum_subset (range_mono (by omega : t + 1 ≤ n - s + 1)) fun j _ hj => ?_).symm
  refine sum_eq_zero fun r _ => ?_
  rw [mem_range] at hj
  split_ifs <;> omega

/-! ### Rains' bound at `t = 1, 3` for every code -/

/-- Shadow certificates for `((n, K ≥ 2, 7))`, `1 ≤ n ≤ 16` (found by a floating-point linear
program, `docs/research/qhb/rains_d.py`, checked here by `decide`). -/
def rainsBSeven : ℕ → ℕ → ℤ
  | 1, 0 => 30000
  | 1, 1 => 10000
  | 2, 0 => 180000
  | 2, 1 => 20001
  | 2, 2 => 20000
  | 3, 0 => 90000
  | 3, 1 => 9999
  | 3, 2 => 10000
  | 3, 3 => 10000
  | 4, 0 => 3240000
  | 4, 1 => 353241
  | 4, 2 => 133350
  | 4, 3 => 206661
  | 4, 4 => 280000
  | 5, 0 => 1620000
  | 5, 1 => 396900
  | 5, 2 => 29241
  | 5, 3 => 69228
  | 5, 4 => 60000
  | 5, 5 => 100000
  | 6, 0 => 145800000
  | 6, 1 => 21268170
  | 6, 2 => -1299024
  | 6, 3 => 4249449
  | 6, 4 => 2449620
  | 6, 5 => 3100000
  | 6, 6 => 6200000
  | 7, 0 => 4050000
  | 7, 1 => 1071630
  | 7, 2 => 126090
  | 7, 3 => 128817
  | 7, 4 => 90000
  | 7, 5 => 50000
  | 7, 6 => 26065
  | 8, 0 => 1224720000
  | 8, 1 => 396049500
  | 8, 2 => 24812244
  | 8, 3 => 35047809
  | 8, 4 => 27432000
  | 8, 5 => 11430000
  | 8, 6 => 7620000
  | 9, 0 => 256823784000
  | 9, 1 => 184159186848
  | 9, 2 => 29025843588
  | 9, 3 => 25254678474
  | 9, 4 => 6416820000
  | 9, 5 => 2138940000
  | 9, 6 => 1069470000
  | 10, 0 => 3936600000
  | 10, 1 => 2180891790
  | 10, 2 => 645699600
  | 10, 3 => 337874733
  | 10, 4 => 118260000
  | 10, 5 => 32850000
  | 10, 6 => 13140000
  | 11, 0 => 344101158450000
  | 11, 1 => 147917260621053
  | 11, 2 => 29124255938085
  | 11, 3 => 31084824205638
  | 11, 4 => 6271222371939
  | 11, 5 => 3135548475000
  | 11, 6 => 1045182825000
  | 12, 0 => 2422520654400000
  | 12, 1 => 838536178001445
  | 12, 2 => 409065528231360
  | 12, 3 => 198022058537184
  | 12, 4 => 56323306138176
  | 12, 5 => 25766407800000
  | 12, 6 => 7361830800000
  | 13, 0 => 1239755603130000
  | 13, 1 => 645944876622045
  | 13, 2 => 221573341836000
  | 13, 3 => 151475593691520
  | 13, 4 => 31417160173056
  | 13, 5 => 16233238350000
  | 13, 6 => 4058309587500
  | 14, 0 => 73924103298525480000
  | 14, 1 => 39795690177870404778
  | 14, 2 => 18649369197277883064
  | 14, 3 => 10492343286440093793
  | 14, 4 => 3458427499386400068
  | 14, 5 => 1244665478797380000
  | 14, 6 => 276592328621640000
  | 15, 0 => 253720647188558550000
  | 15, 1 => 134470423138960093185
  | 15, 2 => 68922337161190267755
  | 15, 3 => 39587670122763378330
  | 15, 4 => 13763576478578986521
  | 15, 5 => 5696231563895850000
  | 15, 6 => 1139246312779170000
  | 16, 0 => 17079636665520000000
  | 16, 1 => 10775370511374388920
  | 16, 2 => 3306489449196538125
  | 16, 3 => 2489458577372987220
  | 16, 4 => 815742099308752308
  | 16, 5 => 391090200930313830
  | 16, 6 => 95865803370000000
  | _, _ => 0

/-- Shadow certificates for `((n, K ≥ 2, 7))`: the shadow weights. -/
def rainsSSeven : ℕ → ℕ → ℤ
  | 1, 0 => 9999
  | 3, 0 => 9990
  | 3, 2 => 10000
  | 4, 1 => 649971
  | 4, 3 => 210000
  | 5, 0 => 1071630
  | 5, 2 => 270000
  | 5, 4 => 60000
  | 6, 1 => 43038540
  | 6, 3 => 8370000
  | 6, 5 => 3100000
  | 7, 2 => 216405
  | 7, 4 => 90000
  | 7, 6 => 50000
  | 8, 0 => 217755216
  | 8, 1 => 49902237
  | 8, 3 => 43472862
  | 8, 5 => 11430000
  | 8, 7 => 8890000
  | 9, 1 => 8489452860
  | 9, 2 => 39839789493
  | 9, 4 => 5701344570
  | 9, 6 => 1069470000
  | 9, 8 => 1109080000
  | 10, 0 => 1005801300
  | 10, 2 => 78974028
  | 10, 3 => 117964350
  | 10, 5 => 16362585
  | 10, 7 => 7665000
  | 10, 9 => 10220000
  | 11, 1 => 8533708729560
  | 11, 2 => 37690546888890
  | 11, 4 => 6297560979129
  | 11, 8 => 127270751286
  | 11, 10 => 541946650000
  | 12, 3 => 62695854115272
  | 12, 4 => 2943554427072
  | 12, 9 => 1145173680000
  | 12, 11 => 1512095809840
  | 13, 1 => 65087169164325
  | 13, 2 => 98353944514980
  | 13, 4 => 26376739665381
  | 13, 10 => 300615525000
  | 13, 12 => 227211894140
  | 14, 2 => 2217993883216931160
  | 14, 3 => 1681978694772839463
  | 14, 5 => 232254578343591108
  | 14, 11 => 9390480292710000
  | 14, 13 => 12055707277120936
  | 15, 1 => 27711369085934364831
  | 15, 2 => 13635753042285163647
  | 15, 3 => 4567808091088082115
  | 15, 4 => 4620441270738479769
  | 15, 6 => 25974815931365076
  | 15, 12 => 17190273581030000
  | 15, 14 => 19553936198421625
  | 16, 0 => 5596484546190938400
  | 16, 2 => 1342119905058752820
  | 16, 3 => 559944564912543096
  | 16, 4 => 191731415008393260
  | 16, 5 => 184104571356784485
  | 16, 9 => 1525435126267052
  | _, _ => 0

/-- Shadow certificates for `((n, K ≥ 2, 3))`, `1 ≤ n ≤ 4`. -/
def rainsBThree : ℕ → ℕ → ℤ
  | 1, 0 => 30000
  | 1, 1 => 10000
  | 2, 0 => 180000
  | 2, 1 => 20001
  | 2, 2 => 20000
  | 3, 0 => 90000
  | 3, 1 => 26667
  | 3, 2 => 10000
  | 4, 0 => 1080000
  | 4, 1 => 260001
  | 4, 2 => 140000
  | _, _ => 0

/-- Shadow certificates for `((n, K ≥ 2, 3))`: the shadow weights. -/
def rainsSThree : ℕ → ℕ → ℤ
  | 1, 0 => 9999
  | 3, 2 => 6667
  | 4, 0 => 279720
  | 4, 3 => 19999
  | _, _ => 0

end QHBGen

namespace QCode

open QHBGen

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

/-- The volume `V_t(n) = ∑_{i ≤ t} 3^i (n choose i)`. -/
def volume (t n : ℕ) : ℕ := ∑ i ∈ range (t + 1), 3 ^ i * n.choose i

/-- The Lloyd polynomial `L_t(s) = ∑_{k ≤ t} K_k(s)`, as a real number. -/
noncomputable def lloyd (t n s : ℕ) : ℝ := ((∑ k ∈ range (t + 1), krawtchouk 3 n k s : ℤ) : ℝ)

/-- The zero word is in every Hamming ball. -/
theorem volume_pos (t n : ℕ) : 0 < volume t n := by
  refine lt_of_lt_of_le ?_ (single_le_sum (fun i _ => Nat.zero_le _) (mem_range.2 (Nat.succ_pos t)))
  simp

/-- At weight zero the Lloyd polynomial equals the size of the ball. -/
theorem lloyd_zero (t n : ℕ) : lloyd t n 0 = volume t n := by
  simp only [lloyd, krawtchouk_zero_right, volume]
  push_cast
  exact sum_congr rfl fun i _ => by ring

omit [DecidableEq ι] in
/-- The Krawtchouk transform of the squared Lloyd polynomial counts the
intersection of two balls. This form works with either ordinary or
entanglement-assisted weight enumerators. -/
theorem exists_lloyd_transform (t j : ℕ) (hj : j ≤ Fintype.card ι) :
    ∃ c : ℕ, (∑ i ∈ range (Fintype.card ι + 1),
      lloyd t (Fintype.card ι) i ^ 2 * (krawtchouk 3 (Fintype.card ι) i j : ℝ)) =
        4 ^ Fintype.card ι * c ∧ (2 * t < j → c = 0) ∧
      (j = 0 → c = volume t (Fintype.card ι)) ∧
      (1 ≤ j → c ≤ B t (Fintype.card ι) j) := by
  classical
  obtain ⟨z, hz⟩ := Pauli.exists_weight_eq (ι := ι) hj
  have h2 := Pauli.sum_lloyd_sq_mul_krawtchouk t z
  rw [hz] at h2
  refine ⟨#{y : Symp ι F2 | Symp.weight y ≤ t ∧ Symp.weight (y + z) ≤ t}, ?_, ?_, ?_, ?_⟩
  · have := congrArg (fun x : ℤ => (x : ℝ)) h2
    push_cast at this
    simpa [lloyd] using this
  · intro hj2
    rw [card_inter_symp, inter_eq_empty, card_empty]
    rwa [← QHBFive.weight_eq_card, hz]
  · intro h0
    have : z = 0 := by rw [← Symp.weight_eq_zero, hz, h0]
    subst this
    exact card_ball t
  · intro _
    rw [card_inter_symp]
    refine (card_inter_le_B t _).trans (le_of_eq ?_)
    rw [← QHBFive.weight_eq_card, hz]

/-- **The quantum Hamming bound from the Lloyd inequalities**, for every `t`: if
`V_t(n) B_t(n, s) ≤ L_t(s)²` for `1 ≤ s ≤ 2 t`, then every qubit code of distance at least
`2 t + 1` and positive dimension `K` has `K V_t(n) ≤ 2ⁿ`. -/
theorem hamming_bound_of_lloyd (t : ℕ) (hQ : Q ≠ ⊥)
    (hd : DistGE (X := fun _ : ι => F2) Q (2 * t + 1))
    (hpoly : ∀ s, 1 ≤ s → s ≤ 2 * t → s ≤ Fintype.card ι →
      (volume t (Fintype.card ι) : ℝ) * B t (Fintype.card ι) s ≤
        lloyd t (Fintype.card ι) s ^ 2) :
    finrank ℂ Q * volume t (Fintype.card ι) ≤ 2 ^ Fintype.card ι := by
  set n := Fintype.card ι
  set Vn := volume t n
  have hVpos : (0 : ℝ) < Vn := by exact_mod_cast volume_pos t n
  have hL0 : lloyd t n 0 = Vn := lloyd_zero t n
  have hF := exists_lloyd_transform (ι := ι) t
  have hlx := Q.liXing hQ hd (fun i => lloyd t n i ^ 2) (4 ^ n / Vn) (fun i _ => sq_nonneg _)
    (by rw [hL0]; positivity) ?_ ?_
  · rw [le_div_iff₀ hVpos] at hlx
    have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    rw [h4] at hlx
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have : (finrank ℂ Q : ℝ) * Vn ≤ 2 ^ n := by nlinarith
    exact_mod_cast this
  · intro j hj h5
    obtain ⟨c, hc, h0, -⟩ := hF j hj
    rw [hc, h0 (by omega)]; simp
  · intro j hj h5
    obtain ⟨c, hc, _, hc0, hcB⟩ := hF j hj
    rw [hc, div_mul_eq_mul_div, le_div_iff₀ hVpos]
    suffices hkey : (Vn : ℝ) * c ≤ lloyd t n j ^ 2 by
      have h4 : (0 : ℝ) < 4 ^ n := by positivity
      nlinarith
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [hc0 rfl, hL0]; nlinarith
    · have hcB' : (c : ℝ) ≤ B t n j := by exact_mod_cast hcB hj0
      exact (mul_le_mul_of_nonneg_left hcB' hVpos.le).trans (hpoly j hj0 (by omega) hj)

/-! ### `t = 3` and `t = 1` -/

/-- `V₃(n) B₃(n, s) ≤ L₃(s)²` for `n ≥ 17` and `1 ≤ s ≤ 6`: the difference is a polynomial in
`m = n − 17` with nonnegative coefficients. -/
theorem lloyd_poly_seven (s : ℕ) (hs1 : 1 ≤ s) (hs : s ≤ 6) (m : ℕ) :
    (volume 3 (m + 17) : ℝ) * B 3 (m + 17) s ≤ lloyd 3 (m + 17) s ^ 2 := by
  rw [B_eq (by omega)]
  simp only [volume, lloyd, krawtchouk, sum_range_succ, sum_range_zero,
    show m + 17 - s = m + (17 - s) by omega]
  interval_cases s <;> simp only [sum_range_succ, sum_range_zero] <;>
    push_cast [Nat.cast_choose_two, cast_choose_three, Nat.choose_zero_right,
      Nat.choose_one_right] <;> norm_num <;>
    rw [← sub_nonneg] <;> ring_nf <;> positivity

/-- `V₁(n) B₁(n, s) ≤ L₁(s)²` for `n ≥ 5` and `s = 1, 2`. -/
theorem lloyd_poly_three (s : ℕ) (hs1 : 1 ≤ s) (hs : s ≤ 2) (m : ℕ) :
    (volume 1 (m + 5) : ℝ) * B 1 (m + 5) s ≤ lloyd 1 (m + 5) s ^ 2 := by
  rw [B_eq (by omega)]
  simp only [volume, lloyd, krawtchouk, sum_range_succ, sum_range_zero,
    show m + 5 - s = m + (5 - s) by omega]
  interval_cases s <;> simp only [sum_range_succ, sum_range_zero] <;>
    push_cast [Nat.choose_zero_right, Nat.choose_one_right] <;> norm_num <;>
    rw [← sub_nonneg] <;> ring_nf <;> positivity

omit [DecidableEq ι] in
theorem finrank_le_one_of_card_eq_zero (h0 : Fintype.card ι = 0) : finrank ℂ Q ≤ 1 := by
  classical
  have := Submodule.finrank_le Q
  simpa [Module.finrank_fintype_fun_eq_card, h0] using this

/-- **Rains' bound at `t = 3`, for every qubit code:** there is no `((n, K, 7))` code with
`K ≥ 2` and `n ≤ 16` (E. M. Rains, *Quantum shadow enumerators*, quant-ph/9611001, Theorem 15,
at `t = 3`; `n ≥ 6 t − 1 = 17`). -/
theorem not_distGE_seven_of_card_le_sixteen (hn : Fintype.card ι ≤ 16)
    (hK : 2 ≤ finrank ℂ Q) : ¬ DistGE (X := fun _ : ι => F2) Q 7 := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
  · have := Q.finrank_le_one_of_card_eq_zero h0; omega
  refine Q.not_distGE_of_shadowLP_le (r := Fintype.card ι - 1) (by omega)
    (by rw [show Fintype.card ι - (Fintype.card ι - 1) = 1 by omega]; simpa using hK)
    (rainsBSeven (Fintype.card ι)) (rainsSSeven (Fintype.card ι)) ?_ ?_ ?_ ?_ <;>
    generalize Fintype.card ι = n at hn h0 <;> interval_cases n <;> decide

/-- **Rains' bound at `t = 1`, for every qubit code:** there is no `((n, K, 3))` code with
`K ≥ 2` and `n ≤ 4` (Rains, quant-ph/9611001, Theorem 15, at `t = 1`). -/
theorem not_distGE_three_of_card_le_four (hn : Fintype.card ι ≤ 4)
    (hK : 2 ≤ finrank ℂ Q) : ¬ DistGE (X := fun _ : ι => F2) Q 3 := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
  · have := Q.finrank_le_one_of_card_eq_zero h0; omega
  refine Q.not_distGE_of_shadowLP_le (r := Fintype.card ι - 1) (by omega)
    (by rw [show Fintype.card ι - (Fintype.card ι - 1) = 1 by omega]; simpa using hK)
    (rainsBThree (Fintype.card ι)) (rainsSThree (Fintype.card ι)) ?_ ?_ ?_ ?_ <;>
    generalize Fintype.card ι = n at hn h0 <;> interval_cases n <;> decide

omit [Fintype ι] [DecidableEq ι] in
theorem ne_bot_of_two_le (hK : 2 ≤ finrank ℂ Q) : Q ≠ ⊥ := by
  intro h; rw [h, finrank_bot] at hK; omega

/-- **The quantum Hamming bound for every qubit code of distance 7** (Zhang–Chen,
arXiv:2606.15558, Theorem 1, at `d = 7`): a code `((n, K, 7))` with `K ≥ 2`, degenerate or not,
stabilizer or not, satisfies `K (1 + 3 n + 9 (n choose 2) + 27 (n choose 3)) ≤ 2ⁿ`. -/
theorem hamming_bound_seven (hK : 2 ≤ finrank ℂ Q) (hd : DistGE (X := fun _ : ι => F2) Q 7) :
    finrank ℂ Q * (1 + 3 * Fintype.card ι + 9 * (Fintype.card ι).choose 2 +
      27 * (Fintype.card ι).choose 3) ≤ 2 ^ Fintype.card ι := by
  have hn : 17 ≤ Fintype.card ι := by
    by_contra h
    exact Q.not_distGE_seven_of_card_le_sixteen (by omega) hK hd
  have := Q.hamming_bound_of_lloyd 3 (Q.ne_bot_of_two_le hK) hd fun s hs1 hs _ => by
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 17 := ⟨_, (Nat.sub_add_cancel hn).symm⟩
    rw [hm]; exact lloyd_poly_seven s hs1 hs m
  simpa [volume, sum_range_succ, Nat.choose_one_right, add_assoc] using this

/-- **The quantum Hamming bound for every qubit code of distance 3** (Zhang–Chen,
arXiv:2606.15558, Theorem 1, at `d = 3`): a code `((n, K, 3))` with `K ≥ 2` satisfies
`K (1 + 3 n) ≤ 2ⁿ`. -/
theorem hamming_bound_three (hK : 2 ≤ finrank ℂ Q) (hd : DistGE (X := fun _ : ι => F2) Q 3) :
    finrank ℂ Q * (1 + 3 * Fintype.card ι) ≤ 2 ^ Fintype.card ι := by
  have hn : 5 ≤ Fintype.card ι := by
    by_contra h
    exact Q.not_distGE_three_of_card_le_four (by omega) hK hd
  have := Q.hamming_bound_of_lloyd 1 (Q.ne_bot_of_two_le hK) hd fun s hs1 hs _ => by
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 5 := ⟨_, (Nat.sub_add_cancel hn).symm⟩
    rw [hm]; exact lloyd_poly_three s hs1 hs m
  simpa [volume, sum_range_succ, Nat.choose_one_right] using this

/-- The quantum Hamming bound at distance 4 (Zhang–Chen, Theorem 1, at `d = 4`, `t = 1`): it
follows from distance 3, as in the source. -/
theorem hamming_bound_four (hK : 2 ≤ finrank ℂ Q) (hd : DistGE (X := fun _ : ι => F2) Q 4) :
    finrank ℂ Q * (1 + 3 * Fintype.card ι) ≤ 2 ^ Fintype.card ι :=
  Q.hamming_bound_three hK (hd.mono (by norm_num))

/-- The quantum Hamming bound at distance 6 (Zhang–Chen, Theorem 1, at `d = 6`, `t = 2`): it
follows from `QCode.hamming_bound_five`, as in the source. -/
theorem hamming_bound_six (hK : 2 ≤ finrank ℂ Q) (hd : DistGE (X := fun _ : ι => F2) Q 6) :
    finrank ℂ Q * (1 + 3 * Fintype.card ι + 9 * (Fintype.card ι).choose 2) ≤
      2 ^ Fintype.card ι :=
  Q.hamming_bound_five hK (hd.mono (by norm_num))

/-- The quantum Hamming bound at distance 8 (Zhang–Chen, Theorem 1, at `d = 8`, `t = 3`): it
follows from distance 7, as in the source. -/
theorem hamming_bound_eight (hK : 2 ≤ finrank ℂ Q) (hd : DistGE (X := fun _ : ι => F2) Q 8) :
    finrank ℂ Q * (1 + 3 * Fintype.card ι + 9 * (Fintype.card ι).choose 2 +
      27 * (Fintype.card ι).choose 3) ≤ 2 ^ Fintype.card ι :=
  Q.hamming_bound_seven hK (hd.mono (by norm_num))

end QCode
