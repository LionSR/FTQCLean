/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.CoveringRadius
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Perfect binary codes carry Steiner systems; no perfect `2`-error-correcting code of length `90`

Let `C ⊆ 𝔽₂ⁿ` be a perfect `e`-error-correcting code containing `0`: distinct codewords are at
distance `≥ 2e + 1`, and every word lies within distance `e` of a codeword.

**The minimum-weight words form a Steiner system** (`PerfectCode.steiner`). For an
`(e + 1)`-set `T`, its indicator lies within distance `e` of a codeword `c`. Since `c ≠ 0`,
`wt c ≥ 2e + 1`, and the triangle inequality gives `wt c ≤ e + (e + 1)`; hence `wt c = 2e + 1`,
and counting the symmetric difference of `T` and `supp c` forces `T ⊆ supp c`. Two codewords
of weight `2e + 1` whose supports contain `T` are both at distance `e` from its indicator, hence
at distance `≤ 2e` from each other, hence equal. So the supports of the weight-`(2e + 1)`
codewords form an `S(e + 1, 2e + 1, n)`.

**Divisibility** (`PerfectCode.succ_dvd_sub`, `ClassicalCode.IsPerfect.succ_dvd_sub`). In an
`S(t + 1, k, N)`, the blocks through a fixed `t`-set `S` partition the remaining `N - t`
points into pieces `b \ S` of size `k - t` (`PerfectCode.card_filter_mul`). For a perfect
`e`-error-correcting code this gives `(e + 1) ∣ n - e`; translating, the condition holds for
every perfect code, not only those containing `0`. More generally, double counting the pairs
`S ⊆ T ⊆ b` gives `#{b ⊇ S} · C(k - s, t - s) = C(N - s, t - s)` for an `s`-set `S`
(`PerfectCode.card_filter_mul_choose`), hence `C(2e + 1 - i, e + 1 - i) ∣ C(n - i, e + 1 - i)`
for all `i ≤ e + 1` (`PerfectCode.choose_dvd_choose`), and a perfect code containing `0` has
`C(n, e + 1) / C(2e + 1, e + 1)` words of weight `2e + 1` (`PerfectCode.card_weight_mul`).

**Length `90`.** Since `1 + 90 + C(90, 2) = 2¹²` (`PerfectCode.hammingBallCard_ninety`), the
sphere-packing bound allows a perfect `[90, 78, 5]` code. Golay's argument rules it out:
`3 ∤ 88` (`PerfectCode.not_isPerfect_ninety`).

## References

* M. J. E. Golay, *Notes on digital coding*, Proc. IRE 37 (1949).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 6, §10,
  Theorem 22 and Problem 6.
-/

open Finset ClassicalCode

namespace PerfectCode

/-! ### Derived designs -/

/-- **Derived design count.** If every `(t + 1)`-set lies in exactly one block of a family of
`k`-sets, then the blocks through a `t`-set `S` number `(N - t) / (k - t)`. -/
theorem card_filter_mul {X : Type*} [Fintype X] [DecidableEq X] (B : Finset (Finset X))
    {t k : ℕ} (hk : ∀ b ∈ B, #b = k) (hB : ∀ T : Finset X, #T = t + 1 → ∃! b ∈ B, T ⊆ b)
    (S : Finset X) (hS : #S = t) :
    #(B.filter (S ⊆ ·)) * (k - t) = Fintype.card X - t := by
  have hU : (univ \ S) = (B.filter (S ⊆ ·)).biUnion fun b => b \ S := by
    ext x
    simp only [mem_sdiff, mem_univ, true_and, mem_biUnion, mem_filter]
    constructor
    · intro hx
      obtain ⟨b, ⟨hb, hTb⟩, _⟩ := hB (insert x S) (by rw [card_insert_of_notMem hx, hS])
      exact ⟨b, ⟨hb, (subset_insert x S).trans hTb⟩, hTb (mem_insert_self x S), hx⟩
    · rintro ⟨_, _, _, hx⟩
      exact hx
  have hdisj : ((B.filter (S ⊆ ·)) : Set (Finset X)).PairwiseDisjoint fun b => b \ S := by
    intro b hb b' hb' hne
    rw [Function.onFun, disjoint_left]
    intro x hx hx'
    rw [mem_sdiff] at hx hx'
    simp only [coe_filter, Set.mem_ofPred_eq] at hb hb'
    have hcard : #(insert x S) = t + 1 := by rw [card_insert_of_notMem hx.2, hS]
    obtain ⟨_, _, huniq⟩ := hB _ hcard
    have h1 := huniq b ⟨hb.1, insert_subset hx.1 hb.2⟩
    have h2 := huniq b' ⟨hb'.1, insert_subset hx'.1 hb'.2⟩
    exact hne (h1.trans h2.symm)
  have := congrArg card hU
  rw [card_biUnion hdisj, card_sdiff_of_subset (subset_univ S), card_univ, hS] at this
  rw [this, sum_congr rfl fun b hb => by
    rw [card_sdiff_of_subset (mem_filter.1 hb).2, hk b (mem_filter.1 hb).1, hS], sum_const,
    smul_eq_mul]

/-- **Derived designs, in general.** If every `t`-set lies in exactly one block of a family of
`k`-sets, then for an `s`-set `S` with `s ≤ t`, the blocks through `S` number
`C(N - s, t - s) / C(k - s, t - s)`. -/
theorem card_filter_mul_choose {X : Type*} [Fintype X] [DecidableEq X] (B : Finset (Finset X))
    {t k : ℕ} (hk : ∀ b ∈ B, #b = k) (hB : ∀ T : Finset X, #T = t → ∃! b ∈ B, T ⊆ b)
    (S : Finset X) (hS : #S ≤ t) :
    #(B.filter (S ⊆ ·)) * (k - #S).choose (t - #S) = (Fintype.card X - #S).choose (t - #S) := by
  set P := (univ \ S).powersetCard (t - #S) with hP
  set B' := B.filter (S ⊆ ·) with hB'
  have h1 : ∀ b ∈ B', #(P.filter fun U => U ⊆ b) = (k - #S).choose (t - #S) := by
    intro b hb
    have hb' := mem_filter.1 hb
    have : (P.filter fun U => U ⊆ b) = (b \ S).powersetCard (t - #S) := by
      ext U
      simp only [hP, mem_filter, mem_powersetCard, subset_sdiff, subset_univ, true_and]
      tauto
    rw [this, card_powersetCard, card_sdiff_of_subset hb'.2, hk b hb'.1]
  have h2 : ∀ U ∈ P, #(B'.filter fun b => U ⊆ b) = 1 := by
    intro U hU
    rw [hP, mem_powersetCard, subset_sdiff] at hU
    have hcard : #(S ∪ U) = t := by
      rw [card_union_of_disjoint hU.1.2.symm, hU.2]
      omega
    obtain ⟨b, ⟨hb, hSUb⟩, huniq⟩ := hB _ hcard
    rw [card_eq_one]
    refine ⟨b, ?_⟩
    ext b'
    simp only [hB', mem_filter, mem_singleton]
    constructor
    · rintro ⟨⟨hb', hSb'⟩, hUb'⟩
      exact huniq b' ⟨hb', union_subset hSb' hUb'⟩
    · rintro rfl
      exact ⟨⟨hb, subset_union_left.trans hSUb⟩, subset_union_right.trans hSUb⟩
  have key := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := B') (t := P)
    (r := fun b U => U ⊆ b)
  simp only [bipartiteAbove, bipartiteBelow] at key
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    mul_one, hP, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ] at key
  exact key

/-! ### Supports and indicators -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The support of a binary word. -/
def supp (c : ι → ZMod 2) : Finset ι := univ.filter fun i => c i ≠ 0

/-- The indicator word of a set. -/
def ind (T : Finset ι) : ι → ZMod 2 := fun i => if i ∈ T then 1 else 0

omit [DecidableEq ι] in
theorem card_supp (c : ι → ZMod 2) : #(supp c) = hammingNorm c := rfl

theorem eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

/-- The distance from an indicator is the size of the symmetric difference. -/
theorem hammingDist_ind (T : Finset ι) (c : ι → ZMod 2) :
    hammingDist (ind T) c = #(T \ supp c) + #(supp c \ T) := by
  rw [← card_union_of_disjoint (disjoint_sdiff_sdiff)]
  unfold hammingDist
  congr 1
  ext i
  rw [mem_filter, mem_union, mem_sdiff, mem_sdiff]
  simp only [mem_univ, true_and, supp, mem_filter, ind]
  by_cases hi : i ∈ T <;> by_cases hc : c i = 0 <;> simp [hi, hc, eq_one_of_ne_zero]

theorem hammingNorm_ind (T : Finset ι) : hammingNorm (ind T) = #T := by
  rw [← hammingDist_zero_right, hammingDist_ind]
  have : supp (0 : ι → ZMod 2) = ∅ := by simp [supp]
  simp [this]

/-! ### The Steiner system of a perfect code -/

variable {C : ClassicalCode (ZMod 2) ι} {e : ℕ}

/-- A codeword within distance `e` of an `(e + 1)`-set's indicator has weight `2e + 1` and its
support contains the set. -/
theorem weight_and_subset (h0 : (0 : ι → ZMod 2) ∈ C)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * e + 1 ≤ hammingDist x y)
    {T : Finset ι} (hT : #T = e + 1) {c : ι → ZMod 2} (hc : c ∈ C)
    (hdist : hammingDist (ind T) c ≤ e) : hammingNorm c = 2 * e + 1 ∧ T ⊆ supp c := by
  have hne : c ≠ 0 := by
    rintro rfl
    rw [hammingDist_zero_right, hammingNorm_ind] at hdist
    omega
  have hlow : 2 * e + 1 ≤ hammingNorm c := by
    have := hd c hc 0 h0 hne
    rwa [hammingDist_zero_right] at this
  rw [hammingDist_ind] at hdist
  have hsplit : #(supp c \ T) + #(supp c ∩ T) = #(supp c) := card_sdiff_add_card_inter _ _
  have hsplit' : #(T \ supp c) + #(T ∩ supp c) = #T := card_sdiff_add_card_inter _ _
  rw [inter_comm] at hsplit'
  rw [card_supp] at hsplit
  have hempty : #(T \ supp c) = 0 := by omega
  refine ⟨by omega, ?_⟩
  rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hempty
  exact hempty

/-- The supports of the codewords of weight `2e + 1`. -/
noncomputable def blocks (C : ClassicalCode (ZMod 2) ι) (e : ℕ) : Finset (Finset ι) := by
  classical
  exact (univ.filter fun c => c ∈ C ∧ hammingNorm c = 2 * e + 1).image supp

theorem mem_blocks {b : Finset ι} :
    b ∈ blocks C e ↔ ∃ c ∈ C, hammingNorm c = 2 * e + 1 ∧ supp c = b := by
  classical
  simp only [blocks, mem_image, mem_filter, mem_univ, true_and, and_assoc]

theorem card_of_mem_blocks {b : Finset ι} (hb : b ∈ blocks C e) : #b = 2 * e + 1 := by
  obtain ⟨c, _, hw, rfl⟩ := mem_blocks.1 hb
  rw [card_supp, hw]

/-- **The weight-`(2e + 1)` words of a perfect `e`-error-correcting code containing `0` form a
Steiner system `S(e + 1, 2e + 1, n)`.** -/
theorem steiner (h0 : (0 : ι → ZMod 2) ∈ C)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * e + 1 ≤ hammingDist x y) (hcov : Covers C e)
    (T : Finset ι) (hT : #T = e + 1) : ∃! b ∈ blocks C e, T ⊆ b := by
  obtain ⟨c, hc, hdist⟩ := hcov (ind T)
  obtain ⟨hw, hsub⟩ := weight_and_subset h0 hd hT hc hdist
  refine ⟨supp c, ⟨mem_blocks.2 ⟨c, hc, hw, rfl⟩, hsub⟩, ?_⟩
  rintro b ⟨hb, hTb⟩
  obtain ⟨c', hc', hw', rfl⟩ := mem_blocks.1 hb
  have hdist' : ∀ {x : ι → ZMod 2}, hammingNorm x = 2 * e + 1 → T ⊆ supp x →
      hammingDist (ind T) x = e := by
    intro x hx hTx
    rw [hammingDist_ind, sdiff_eq_empty_iff_subset.2 hTx, card_empty, zero_add,
      card_sdiff_of_subset hTx, card_supp, hx, hT]
    omega
  by_contra hne
  have hcc : c' ≠ c := fun h => hne (by rw [h])
  have h1 := hd c' hc' c hc hcc
  have h2 := hammingDist_triangle c' (ind T) c
  rw [hammingDist_comm c' (ind T), hdist' hw' hTb, hdist' hw hsub] at h2
  omega

omit [DecidableEq ι] in
/-- Translating a code by a fixed word preserves distances. -/
theorem hammingDist_add_add (x y a : ι → ZMod 2) :
    hammingDist (x + a) (y + a) = hammingDist x y := by
  unfold hammingDist
  congr 1
  ext i
  simp

omit [DecidableEq ι] in
/-- A perfect code can be translated to contain `0`. -/
theorem exists_translate (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * e + 1 ≤ hammingDist x y)
    (hcov : Covers C e) : ∃ C' : ClassicalCode (ZMod 2) ι, (0 : ι → ZMod 2) ∈ C' ∧
      (∀ x ∈ C', ∀ y ∈ C', x ≠ y → 2 * e + 1 ≤ hammingDist x y) ∧ Covers C' e := by
  obtain ⟨c₀, hc₀, -⟩ := hcov 0
  have hcc : c₀ + c₀ = 0 := by
    funext i
    simp only [Pi.add_apply, Pi.zero_apply]
    generalize c₀ i = a
    fin_cases a <;> rfl
  refine ⟨{x | x + c₀ ∈ C}, by simpa using hc₀, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [← hammingDist_add_add x y c₀]
    exact hd _ hx _ hy fun h => hxy (add_right_cancel h)
  · intro y
    obtain ⟨c, hc, hdist⟩ := hcov (y + c₀)
    refine ⟨c + c₀, ?_, ?_⟩
    · change c + c₀ + c₀ ∈ C
      rwa [add_assoc, hcc, add_zero]
    · rwa [← hammingDist_add_add y (c + c₀) c₀, add_assoc c, hcc, add_zero]

omit [DecidableEq ι] in
/-- **Perfect `e`-error-correcting binary codes have `(e + 1) ∣ n - e`.** -/
theorem succ_dvd_sub (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * e + 1 ≤ hammingDist x y)
    (hcov : Covers C e) (hn : e ≤ Fintype.card ι) : e + 1 ∣ Fintype.card ι - e := by
  classical
  obtain ⟨C', h0, hd', hcov'⟩ := exists_translate hd hcov
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (n := e) (s := (univ : Finset ι))
    (by rwa [card_univ])
  have := card_filter_mul (blocks C' e) (fun b hb => card_of_mem_blocks hb)
    (steiner h0 hd' hcov') S hS
  rw [show 2 * e + 1 - e = e + 1 by omega] at this
  exact ⟨_, by rw [← this, mul_comm]⟩

omit [DecidableEq ι] in
/-- **All divisibility conditions of the Steiner system.** For a perfect `e`-error-correcting
binary code of length `n` and every `i ≤ e + 1`,
`C(2e + 1 - i, e + 1 - i) ∣ C(n - i, e + 1 - i)`. -/
theorem choose_dvd_choose (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * e + 1 ≤ hammingDist x y)
    (hcov : Covers C e) {i : ℕ} (hi : i ≤ e + 1) (hn : i ≤ Fintype.card ι) :
    (2 * e + 1 - i).choose (e + 1 - i) ∣ (Fintype.card ι - i).choose (e + 1 - i) := by
  classical
  obtain ⟨C', h0, hd', hcov'⟩ := exists_translate hd hcov
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (n := i) (s := (univ : Finset ι))
    (by rwa [card_univ])
  have := card_filter_mul_choose (blocks C' e) (fun b hb => card_of_mem_blocks hb)
    (steiner h0 hd' hcov') S (by omega)
  rw [hS] at this
  exact ⟨_, by rw [← this, mul_comm]⟩

omit [DecidableEq ι] in
/-- Binary words are determined by their supports. -/
theorem supp_injective : Function.Injective (supp : (ι → ZMod 2) → Finset ι) := by
  intro c c' h
  funext i
  have hi : (c i ≠ 0) ↔ (c' i ≠ 0) := by
    have := congrArg (i ∈ ·) h
    simpa [supp] using this
  by_cases hc : c i = 0
  · rw [hc, eq_comm]
    by_contra h'
    exact hi.2 h' hc
  · rw [eq_one_of_ne_zero hc, eq_one_of_ne_zero (hi.1 hc)]

/-- **The number of minimum-weight words of a perfect code.** A perfect `e`-error-correcting
binary code containing `0` has exactly `C(n, e + 1) / C(2e + 1, e + 1)` words of weight
`2e + 1`. -/
theorem card_weight_mul (h0 : (0 : ι → ZMod 2) ∈ C)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * e + 1 ≤ hammingDist x y) (hcov : Covers C e) :
    #(blocks C e) * (2 * e + 1).choose (e + 1) = (Fintype.card ι).choose (e + 1) := by
  have := card_filter_mul_choose (blocks C e) (fun b hb => card_of_mem_blocks hb)
    (steiner h0 hd hcov) ∅ (by simp)
  simpa using this

theorem card_blocks [DecidablePred (· ∈ C)] :
    #(blocks C e) = #(univ.filter fun c => c ∈ C ∧ hammingNorm c = 2 * e + 1) := by
  classical
  rw [blocks, card_image_of_injective _ supp_injective]
  congr 1
  ext c
  simp

omit [DecidableEq ι] in
/-- The perfect-code condition in the sense of `ClassicalCode.IsPerfect` gives
`(e + 1) ∣ n - e`. -/
theorem _root_.ClassicalCode.IsPerfect.succ_dvd_sub (h : IsPerfect C e) (hn : e ≤ Fintype.card ι) :
    e + 1 ∣ Fintype.card ι - e := by
  classical
  exact PerfectCode.succ_dvd_sub (natCast_le_minDist_iff.1 h.1) h.covers hn

omit [DecidableEq ι] in
/-- A perfect single-error-correcting binary code has odd length. -/
theorem _root_.ClassicalCode.IsPerfect.odd_card (h : IsPerfect C 1) (hn : 1 ≤ Fintype.card ι) :
    Odd (Fintype.card ι) := by
  obtain ⟨k, hk⟩ := h.succ_dvd_sub hn
  exact ⟨k, by omega⟩

/-- The sphere-packing count allows a perfect `2`-error-correcting code of length `90`. -/
theorem hammingBallCard_ninety : hammingBallCard 2 90 2 = 2 ^ 12 := by
  simp [hammingBallCard, sum_range_succ, Nat.choose_two_right]

/-- **Golay (1949): there is no perfect `2`-error-correcting binary code of length `90`**, although
`1 + 90 + C(90, 2) = 2¹²`. -/
theorem not_isPerfect_ninety (C : ClassicalCode (ZMod 2) (Fin 90)) : ¬ IsPerfect C 2 := by
  intro h
  have := h.succ_dvd_sub (by simp)
  simp only [Fintype.card_fin] at this
  omega

end PerfectCode
