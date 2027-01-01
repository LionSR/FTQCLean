/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Enumerators.LiXing
import FTQCLean.Quantum.Code.Enumerators.LinearProgramming
import FTQCLean.Stabilizer.Bounds.Counting

/-!
# The quantum Hamming bound for every qubit code of distance 5

Zhang and Chen (*Degeneracy Cannot Violate the Quantum Hamming Bound*, arXiv:2606.15558) prove:

> **Theorem 1.** Every exact binary quantum subspace code ((n, K, d)) with K > 1 satisfies
> Eq. (1),

where Eq. (1) is `K V_t(n) ≤ 2ⁿ`, with `V_t(n) = ∑_{j ≤ t} 3^j (n choose j)` and
`t = ⌊(d − 1)/2⌋`. Their sources are the Li–Xing linear program (S. Li and C. Xing), Rains'
length bound `n ≥ 6t − 1` for `K > 1` (E. M. Rains, *Quantum shadow enumerators*,
quant-ph/9611001, Theorem 15), and their inequality `R_{n,t}(s) ≤ 1`.

This file proves the case `d = 5` (`t = 2`): `QCode.hamming_bound_five`. Every qubit code
`((n, K, 5))` with `K ≥ 2` satisfies `K (1 + 3n + 9 (n choose 2)) ≤ 2ⁿ`. The code need not be
nondegenerate and need not be a stabilizer code. Unlike `QCode.hamming_bound`, there is no
nondegeneracy hypothesis.

**Proof.**
* `n ≤ 10`: no `((n, K ≥ 2, 5))` code exists. This is Rains' bound at `t = 2`, by exact shadow
  certificates (`QCode.not_distGE_five_of_card_le_ten`; `n = 10` is
  `QCode.not_distGE_five_of_card_ten`).
* `n ≥ 11`: the Li–Xing linear program `QCode.liXing` with `f i = L₂(i)²`, where `L₂` is the
  Lloyd polynomial. By the two-centre identity `Pauli.sum_lloyd_sq_mul_krawtchouk`, the function
  `F` is `4ⁿ` times the size `c(s)` of the intersection of two Hamming balls of radius 2 whose
  centres are at distance `s`. Here `c(s)` is bounded directly:
  - `c(s) = 0` for `s ≥ 5`;
  - `c(4) ≤ 16`, `c(3) ≤ 64`, `c(2) ≤ 16n − 16`, `c(1) ≤ 16n − 12`;
  - these come from `s + #bad + 2 #outside ≤ wt y + wt(y + z) ≤ 4`, see
    `QHBFive.card_add_card_add_two_mul_le`.

  The resulting polynomial inequalities `V(n) c(s) ≤ L₂(s)²`, for `n ≥ 11`, are Zhang–Chen's
  `R_{n,2}(s) ≤ 1`. Their general proof of `R ≤ 1` (supplementary sections S2–S8) is not used.
-/

open Finset Module

namespace QHBFive

/-! ### Intersections of two balls of radius 2 in `F₄ⁿ` -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The pointwise form of `s + #bad + 2 #outside ≤ wt y + wt (y + z)`. -/
theorem pointwise (a b : F2 × F2) :
    (if b ≠ 0 then 1 else 0) + (if b ≠ 0 ∧ a ≠ 0 ∧ a ≠ b then 1 else 0) +
        2 * (if b = 0 ∧ a ≠ 0 then 1 else 0) ≤
      (if a ≠ 0 then 1 else 0) + (if a + b ≠ 0 then 1 else 0) := by
  revert a b; decide

omit [DecidableEq ι] in
/-- **Counting the coordinates.** With `T` the support of `z`, the coordinates of `T` where `y` is
neither `0` nor `z`, and the coordinates outside `T` where `y` is not `0`:
`#T + #bad + 2 #outside ≤ wt y + wt (y + z)`. -/
theorem card_add_card_add_two_mul_le (y z : ι → F2 × F2) :
    #{p | z p ≠ 0} + #{p | z p ≠ 0 ∧ y p ≠ 0 ∧ y p ≠ z p} + 2 * #{q | z q = 0 ∧ y q ≠ 0} ≤
      hammingNorm y + hammingNorm (y + z) := by
  simp only [hammingNorm, card_filter, mul_sum, ← sum_add_distrib, Pi.add_apply]
  exact sum_le_sum fun p _ => pointwise (y p) (z p)

omit [DecidableEq ι] in
/-- Vectors whose coordinates lie in given sets. -/
theorem card_le_prod {C : Finset (ι → F2 × F2)} (S : ι → Finset (F2 × F2))
    (h : ∀ y ∈ C, ∀ p, y p ∈ S p) : #C ≤ ∏ p, #(S p) := by
  classical
  refine (card_le_card fun y hy => ?_).trans (Fintype.card_piFinset S).le
  exact Fintype.mem_piFinset.2 (h y hy)

/-- The product bound for the box `{y : y p ∈ S p on T, y q = 0 off T, except at one q}`. -/
theorem prod_card_le {z : ι → F2 × F2} {m : ℕ} (S : ι → Finset (F2 × F2))
    (hS : ∀ p, z p ≠ 0 → #(S p) ≤ m) (q : Option ι) :
    ∏ p, #(if z p ≠ 0 then S p else if some p = q then univ else {0}) ≤
      m ^ #{p | z p ≠ 0} * q.elim 1 (fun _ => 4) := by
  have hc : ∀ p, #(if z p ≠ 0 then S p else if some p = q then (univ : Finset (F2 × F2))
      else {0}) = if z p ≠ 0 then #(S p) else if some p = q then 4 else 1 := fun p => by
    split_ifs <;> simp
  rw [prod_congr rfl fun p _ => hc p, prod_ite]
  refine Nat.mul_le_mul (prod_le_pow_card _ _ _ fun p hp => hS p (mem_filter.1 hp).2) ?_
  rcases q with _ | q
  · simp
  · simp only [Option.some.injEq]
    rw [prod_ite_eq']
    split_ifs <;> simp

omit [DecidableEq ι] in
/-- **The intersection bound.** If every `y` of `C` either vanishes off `T` and has `y p ∈ S p`
on `T`, or vanishes off `T` except at one `q ∉ T` and has `y p ∈ S' p` on `T`, then
`#C ≤ m^s + (n - s) * (m'^s * 4)`, where `s = #T`. -/
theorem card_le_of_box {z : ι → F2 × F2} {C : Finset (ι → F2 × F2)} {m m' : ℕ}
    (S S' : ι → Finset (F2 × F2)) (hS : ∀ p, z p ≠ 0 → #(S p) ≤ m)
    (hS' : ∀ p, z p ≠ 0 → #(S' p) ≤ m')
    (h : ∀ y ∈ C, ((∀ q, z q = 0 → y q = 0) ∧ ∀ p, z p ≠ 0 → y p ∈ S p) ∨
      ∃ q, z q = 0 ∧ (∀ r, z r = 0 → r ≠ q → y r = 0) ∧ ∀ p, z p ≠ 0 → y p ∈ S' p) :
    #C ≤ m ^ #{p | z p ≠ 0} +
      #{q | z q = 0} * (m' ^ #{p | z p ≠ 0} * 4) := by
  classical
  set A := C.filter fun y => (∀ q, z q = 0 → y q = 0) ∧ ∀ p, z p ≠ 0 → y p ∈ S p
  set Bq := fun q => C.filter fun y => (∀ r, z r = 0 → r ≠ q → y r = 0) ∧
    ∀ p, z p ≠ 0 → y p ∈ S' p
  have hsub : C ⊆ A ∪ (univ.filter fun q => z q = 0).biUnion Bq := by
    intro y hy
    rcases h y hy with h1 | ⟨q, hq, h2⟩
    · exact mem_union_left _ (mem_filter.2 ⟨hy, h1⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨q, mem_filter.2 ⟨mem_univ _, hq⟩,
        mem_filter.2 ⟨hy, h2⟩⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · refine (card_le_prod (fun p => if z p ≠ 0 then S p else
      if some p = (none : Option ι) then univ else {0}) fun y hy p => ?_).trans
      ((prod_card_le S hS none).trans (by simp))
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hy
    by_cases hp : z p ≠ 0
    · simpa [hp] using h2 p hp
    · simp [hp, h1 p (not_not.1 hp)]
  · refine (card_biUnion_le).trans ?_
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun q hq => ?_
    refine (card_le_prod (fun p => if z p ≠ 0 then S' p else
      if some p = some q then univ else {0}) fun y hy p => ?_).trans
      (prod_card_le S' hS' (some q))
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hy
    by_cases hp : z p ≠ 0
    · simpa [hp] using h2 p hp
    · by_cases hpq : p = q
      · subst hpq
        simp [not_not.1 hp]
      · simp [hp, hpq, h1 p (not_not.1 hp) hpq]

/-- The two-element set `{0, a}`. -/
theorem card_pair_le (a : F2 × F2) : #({0, a} : Finset (F2 × F2)) ≤ 2 := card_insert_le _ _

omit [DecidableEq ι] in
/-- The set of the two-centre identity, for words. -/
def inter (z : ι → F2 × F2) : Finset (ι → F2 × F2) :=
  univ.filter fun y => hammingNorm y ≤ 2 ∧ hammingNorm (y + z) ≤ 2

theorem sum_le_four {z y : ι → F2 × F2} (hy : y ∈ inter z) :
    #{p | z p ≠ 0} + #{p | z p ≠ 0 ∧ y p ≠ 0 ∧ y p ≠ z p} + 2 * #{q | z q = 0 ∧ y q ≠ 0} ≤
      4 := by
  have := card_add_card_add_two_mul_le y z
  have h := (mem_filter.1 hy).2
  omega

omit [DecidableEq ι] in
theorem eq_zero_of_card_eq_zero {z y : ι → F2 × F2} (h : #{q | z q = 0 ∧ y q ≠ 0} = 0) :
    ∀ q, z q = 0 → y q = 0 := by
  intro q hq
  by_contra hy
  have : q ∈ (univ.filter fun q => z q = 0 ∧ y q ≠ 0) := mem_filter.2 ⟨mem_univ _, hq, hy⟩
  rw [card_eq_zero.1 h] at this
  simp at this

omit [DecidableEq ι] in
theorem mem_pair_of_card_eq_zero {z y : ι → F2 × F2}
    (h : #{p | z p ≠ 0 ∧ y p ≠ 0 ∧ y p ≠ z p} = 0) :
    ∀ p, z p ≠ 0 → y p ∈ ({0, z p} : Finset _) := by
  intro p hp
  by_contra hy
  simp only [mem_insert, mem_singleton, not_or] at hy
  have : p ∈ (univ.filter fun p => z p ≠ 0 ∧ y p ≠ 0 ∧ y p ≠ z p) :=
    mem_filter.2 ⟨mem_univ _, hp, hy.1, hy.2⟩
  rw [card_eq_zero.1 h] at this
  simp at this

omit [DecidableEq ι] in
/-- The one outside coordinate when `#outside = 1`. -/
theorem exists_of_card_eq_one {z y : ι → F2 × F2} (h : #{q | z q = 0 ∧ y q ≠ 0} = 1) :
    ∃ q, z q = 0 ∧ ∀ r, z r = 0 → r ≠ q → y r = 0 := by
  obtain ⟨q, hq⟩ := card_eq_one.1 h
  have hqm : q ∈ (univ.filter fun q => z q = 0 ∧ y q ≠ 0) := hq ▸ mem_singleton_self q
  refine ⟨q, (mem_filter.1 hqm).2.1, fun r hr hrq => ?_⟩
  by_contra hy
  have : r ∈ (univ.filter fun q => z q = 0 ∧ y q ≠ 0) := mem_filter.2 ⟨mem_univ _, hr, hy⟩
  rw [hq, mem_singleton] at this
  exact hrq this

/-- **Bounds on `c(s) = #(B₂ ∩ (B₂ + z))`** for `s = wt z`. -/
theorem card_inter_le (z : ι → F2 × F2) :
    (5 ≤ #{p | z p ≠ 0} → #(inter z) = 0) ∧
    (#{p | z p ≠ 0} = 4 → #(inter z) ≤ 16) ∧
    (#{p | z p ≠ 0} = 3 → #(inter z) ≤ 64) ∧
    (#{p | z p ≠ 0} = 2 → #(inter z) ≤ 16 * Fintype.card ι - 16) ∧
    (#{p | z p ≠ 0} = 1 → #(inter z) ≤ 16 * Fintype.card ι - 12) := by
  have hcard : #{q | z q = 0} = Fintype.card ι - #{p | z p ≠ 0} := by
    have := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun p : ι => z p ≠ 0)
    simp only [not_not, card_univ] at this
    omega
  have hpair := fun p (_ : z p ≠ 0) => card_pair_le (z p)
  have huniv : ∀ p, z p ≠ 0 → #(univ : Finset (F2 × F2)) ≤ 4 := fun _ _ => by simp
  refine ⟨fun h5 => card_eq_zero.2 (eq_empty_of_forall_notMem fun y hy => ?_), fun h4 => ?_,
    fun h3 => ?_, fun h2 => ?_, fun h1 => ?_⟩
  · have := sum_le_four hy; omega
  · -- `s = 4`: no bad and no outside coordinate
    have h := card_le_of_box (C := inter z) (m := 2) (m' := 0) (fun p => {0, z p})
      (fun _ => ∅) hpair (fun p _ => by simp) fun y hy => by
        have := sum_le_four hy
        exact Or.inl ⟨eq_zero_of_card_eq_zero (by omega),
          mem_pair_of_card_eq_zero (by omega)⟩
    rw [h4] at h
    simpa using h
  · -- `s = 3`: no outside coordinate
    have h := card_le_of_box (C := inter z) (m := 4) (m' := 0) (fun _ => univ) (fun _ => ∅)
      huniv (fun p _ => by simp) fun y hy => by
        have := sum_le_four hy
        exact Or.inl ⟨eq_zero_of_card_eq_zero (by omega), fun _ _ => mem_univ _⟩
    rw [h3] at h
    simpa using h
  · -- `s = 2`: at most one outside coordinate, and then no bad one
    have h := card_le_of_box (C := inter z) (m := 4) (m' := 2) (fun _ => univ)
      (fun p => {0, z p}) huniv hpair fun y hy => by
        have := sum_le_four hy
        rcases Nat.lt_or_ge #{q | z q = 0 ∧ y q ≠ 0} 1 with h0 | h1
        · exact Or.inl ⟨eq_zero_of_card_eq_zero (by omega), fun _ _ => mem_univ _⟩
        · obtain ⟨q, hq, hr⟩ := exists_of_card_eq_one (z := z) (y := y) (by omega)
          exact Or.inr ⟨q, hq, hr, mem_pair_of_card_eq_zero (by omega)⟩
    rw [h2, hcard, h2] at h
    have hn : 2 ≤ Fintype.card ι := by
      have := card_le_univ (univ.filter fun p : ι => z p ≠ 0); omega
    norm_num at h
    omega
  · -- `s = 1`: at most one outside coordinate
    have h := card_le_of_box (C := inter z) (m := 4) (m' := 4) (fun _ => univ)
      (fun _ => univ) huniv huniv fun y hy => by
        have := sum_le_four hy
        rcases Nat.lt_or_ge #{q | z q = 0 ∧ y q ≠ 0} 1 with h0 | h1
        · exact Or.inl ⟨eq_zero_of_card_eq_zero (by omega), fun _ _ => mem_univ _⟩
        · obtain ⟨q, hq, hr⟩ := exists_of_card_eq_one (z := z) (y := y) (by omega)
          exact Or.inr ⟨q, hq, hr, fun _ _ => mem_univ _⟩
    rw [h1, hcard, h1] at h
    have hn : 1 ≤ Fintype.card ι := by
      have := card_le_univ (univ.filter fun p : ι => z p ≠ 0); omega
    norm_num at h
    omega

/-! ### From words to Pauli vectors -/

omit [Fintype ι] [DecidableEq ι] in
theorem sympWord_add (y z : Symp ι F2) :
    Pauli.sympWord ι (y + z) = Pauli.sympWord ι y + Pauli.sympWord ι z := rfl

/-- `c(z)` for Pauli vectors is the intersection count for words. -/
theorem card_inter_symp (z : Symp ι F2) :
    #{y : Symp ι F2 | Symp.weight y ≤ 2 ∧ Symp.weight (y + z) ≤ 2} =
      #(inter (Pauli.sympWord ι z)) := by
  refine card_equiv (Pauli.sympWord ι) fun y => ?_
  simp [inter, ← Pauli.hammingNorm_sympWord, sympWord_add]

omit [DecidableEq ι] in
theorem weight_eq_card (z : Symp ι F2) :
    Symp.weight z = #{p | Pauli.sympWord ι z p ≠ 0} := by
  rw [← Pauli.hammingNorm_sympWord]; rfl

/-- The ball of radius `2` has `V(n) = 1 + 3 n + 9 (n choose 2)` points. -/
theorem card_ball (z : Symp ι F2) (hz : z = 0) :
    #{y : Symp ι F2 | Symp.weight y ≤ 2 ∧ Symp.weight (y + z) ≤ 2} =
      1 + 3 * Fintype.card ι + 9 * (Fintype.card ι).choose 2 := by
  subst hz
  have h := Symp.card_weight_lt (ι := ι) 3
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  simp only [add_zero, and_self]
  rw [show (univ.filter fun y : Symp ι F2 => Symp.weight y ≤ 2) =
    univ.filter fun y => Symp.weight y < 3 from by ext; simp [Nat.lt_succ_iff], h]
  simp [sum_range_succ]
  ring

/-! ### The Lloyd polynomial `L₂` and `V(n)` -/

/-- The closed form of `L₂(s)` as a real function of `n` and `s`. -/
noncomputable def lloydR (n s : ℝ) : ℝ :=
  1 + (3 * (n - s) - s) + (9 * ((n - s) * (n - s - 1) / 2) - 3 * s * (n - s) + s * (s - 1) / 2)

/-- `L₂(s) = ∑_{k ≤ 2} K_k(s)` in closed form. -/
theorem lloyd_eq (n s : ℕ) (hs : s ≤ n) :
    ((∑ k ∈ range 3, krawtchouk 3 n k s : ℤ) : ℝ) = lloydR n s := by
  simp only [krawtchouk, sum_range_succ, sum_range_zero, lloydR]
  push_cast [Nat.cast_sub hs, Nat.cast_choose_two]
  simp [Nat.cast_sub hs]
  ring

/-- **The polynomial inequalities `V(n) c(s) ≤ L₂(s)²`** for `n ≥ 11`, with the bounds of
`QHBFive.card_inter_le` (Zhang–Chen's `R_{n,2}(s) ≤ 1`). -/
theorem poly_le (x : ℝ) (hx : 0 ≤ x) :
    (1 + 3 * (x + 11) + 9 * ((x + 11) * (x + 11 - 1) / 2)) * (16 * (x + 11) - 12) ≤
        lloydR (x + 11) 1 ^ 2 ∧
      (1 + 3 * (x + 11) + 9 * ((x + 11) * (x + 11 - 1) / 2)) * (16 * (x + 11) - 16) ≤
        lloydR (x + 11) 2 ^ 2 ∧
      (1 + 3 * (x + 11) + 9 * ((x + 11) * (x + 11 - 1) / 2)) * 64 ≤ lloydR (x + 11) 3 ^ 2 ∧
      (1 + 3 * (x + 11) + 9 * ((x + 11) * (x + 11 - 1) / 2)) * 16 ≤ lloydR (x + 11) 4 ^ 2 := by
  have h2 := pow_nonneg hx 2
  have h3 := pow_nonneg hx 3
  have h4 := pow_nonneg hx 4
  simp only [lloydR]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [show (1 + (3 * (x + 11 - 1) - 1) + (9 * ((x + 11 - 1) * (x + 11 - 1 - 1) / 2) -
      3 * 1 * (x + 11 - 1) + 1 * (1 - 1) / 2)) ^ 2 - (1 + 3 * (x + 11) + 9 * ((x + 11) *
      (x + 11 - 1) / 2)) * (16 * (x + 11) - 12) = 81 / 4 * x ^ 4 + 1395 / 2 * x ^ 3 +
      34629 / 4 * x ^ 2 + 44801 * x + 77269 by ring]
  · nlinarith [show (1 + (3 * (x + 11 - 2) - 2) + (9 * ((x + 11 - 2) * (x + 11 - 2 - 1) / 2) -
      3 * 2 * (x + 11 - 2) + 2 * (2 - 1) / 2)) ^ 2 - (1 + 3 * (x + 11) + 9 * ((x + 11) *
      (x + 11 - 1) / 2)) * (16 * (x + 11) - 16) = 81 / 4 * x ^ 4 + 1179 / 2 * x ^ 3 +
      23181 / 4 * x ^ 2 + 19595 * x + 3569 by ring]
  · nlinarith [show (1 + (3 * (x + 11 - 3) - 3) + (9 * ((x + 11 - 3) * (x + 11 - 3 - 1) / 2) -
      3 * 3 * (x + 11 - 3) + 3 * (3 - 1) / 2)) ^ 2 - (1 + 3 * (x + 11) + 9 * ((x + 11) *
      (x + 11 - 1) / 2)) * 64 = 81 / 4 * x ^ 4 + 1107 / 2 * x ^ 3 +
      21357 / 4 * x ^ 2 + 18975 * x + 8169 by ring]
  · nlinarith [show (1 + (3 * (x + 11 - 4) - 4) + (9 * ((x + 11 - 4) * (x + 11 - 4 - 1) / 2) -
      3 * 4 * (x + 11 - 4) + 4 * (4 - 1) / 2)) ^ 2 - (1 + 3 * (x + 11) + 9 * ((x + 11) *
      (x + 11 - 1) / 2)) * 16 = 81 / 4 * x ^ 4 + 891 / 2 * x ^ 3 +
      14157 / 4 * x ^ 2 + 11211 * x + 8177 by ring]

/-! ### Rains' bound at `t = 2` for every code -/

/-- Shadow certificates for `((n, K ≥ 2, 5))`, `1 ≤ n ≤ 9` (found by a floating-point linear
program, checked here by `decide`). -/
def rainsB : ℕ → ℕ → ℤ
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
  | 5, 0 => 270000
  | 5, 1 => 125010
  | 5, 2 => 25002
  | 5, 3 => 15000
  | 5, 4 => 10000
  | 6, 0 => 72900000
  | 6, 1 => 39736575
  | 6, 2 => 12459582
  | 6, 3 => 4185000
  | 6, 4 => 1860000
  | 7, 0 => 38070000
  | 7, 1 => 14058765
  | 7, 2 => 2793069
  | 7, 3 => 2538000
  | 7, 4 => 846000
  | 8, 0 => 1224720000
  | 8, 1 => 479291904
  | 8, 2 => 192449196
  | 8, 3 => 88848819
  | 8, 4 => 27432000
  | 9, 0 => 256823784000
  | 9, 1 => 123363045036
  | 9, 2 => 59971920561
  | 9, 3 => 28875690000
  | 9, 4 => 6416820000
  | _, _ => 0

/-- The shadow part of the certificates. -/
def rainsS : ℕ → ℕ → ℤ
  | 1, 0 => 9999
  | 3, 0 => 9990
  | 3, 2 => 10000
  | 4, 1 => 649971
  | 4, 3 => 210000
  | 5, 0 => 14985
  | 5, 2 => 42498
  | 5, 4 => 10000
  | 6, 0 => 5649750
  | 6, 1 => 3289410
  | 6, 3 => 4185000
  | 6, 5 => 1550000
  | 7, 2 => 4357746
  | 7, 6 => 463279
  | 8, 0 => 217755216
  | 8, 3 => 24873966
  | 8, 7 => 8890000
  | 9, 1 => 25710914376
  | 9, 2 => 19121481918
  | 9, 6 => 371213037
  | 9, 8 => 989742992
  | _, _ => 0

end QHBFive

namespace QCode

open QHBFive

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

/-- **Rains' bound at `t = 2`, for every qubit code:** there is no `((n, K, 5))` code with
`K ≥ 2` and `n ≤ 10` (E. M. Rains, *Quantum shadow enumerators*, quant-ph/9611001, Theorem 15,
at `t = 2`; `n ≥ 6 t − 1 = 11`). -/
theorem not_distGE_five_of_card_le_ten (hn : Fintype.card ι ≤ 10) (hK : 2 ≤ finrank ℂ Q) :
    ¬ DistGE (X := fun _ : ι => F2) Q 5 := by
  rcases Nat.lt_or_ge (Fintype.card ι) 10 with h | h
  · rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
    · have : finrank ℂ Q ≤ 1 := by
        have := Submodule.finrank_le Q
        simpa [Module.finrank_fintype_fun_eq_card, h0] using this
      omega
    refine Q.not_distGE_of_shadowLP_le (r := Fintype.card ι - 1) (by omega)
      (by rw [show Fintype.card ι - (Fintype.card ι - 1) = 1 by omega]; simpa using hK)
      (rainsB (Fintype.card ι)) (rainsS (Fintype.card ι)) ?_ ?_ ?_ ?_ <;>
      generalize Fintype.card ι = n at h h0 <;> interval_cases n <;> decide
  · exact Q.not_distGE_five_of_card_ten (by omega) hK

/-- **The quantum Hamming bound for every qubit code of distance 5** (Zhang–Chen,
arXiv:2606.15558, Theorem 1, at `d = 5`): a code `((n, K, 5))` with `K ≥ 2`, degenerate or not,
stabilizer or not, satisfies `K (1 + 3 n + 9 (n choose 2)) ≤ 2ⁿ`. -/
theorem hamming_bound_five (hK : 2 ≤ finrank ℂ Q) (hd : DistGE (X := fun _ : ι => F2) Q 5) :
    finrank ℂ Q * (1 + 3 * Fintype.card ι + 9 * (Fintype.card ι).choose 2) ≤
      2 ^ Fintype.card ι := by
  have hn : 11 ≤ Fintype.card ι := by
    by_contra h
    exact Q.not_distGE_five_of_card_le_ten (by omega) hK hd
  have hQ : Q ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hK; omega
  set n := Fintype.card ι with hn_def
  set L : ℕ → ℝ := fun i => ((∑ k ∈ range 3, krawtchouk 3 n k i : ℤ) : ℝ)
  set Vn : ℕ := 1 + 3 * n + 9 * n.choose 2
  have hVpos : (0 : ℝ) < Vn := by positivity
  -- `F j = 4ⁿ c(z)` for `z` of weight `j`
  have hF : ∀ j ≤ n, ∃ c : ℕ, (∑ i ∈ range (n + 1), L i ^ 2 * (krawtchouk 3 n i j : ℝ)) =
      4 ^ n * c ∧ (5 ≤ j → c = 0) ∧ (j = 0 → c = Vn) ∧ (j = 4 → c ≤ 16) ∧ (j = 3 → c ≤ 64) ∧
      (j = 2 → c ≤ 16 * n - 16) ∧ (j = 1 → c ≤ 16 * n - 12) := by
    intro j hj
    obtain ⟨z, hz⟩ := Pauli.exists_weight_eq (ι := ι) hj
    have h2 := Pauli.sum_lloyd_sq_mul_krawtchouk 2 z
    rw [hz] at h2
    refine ⟨#{y : Symp ι F2 | Symp.weight y ≤ 2 ∧ Symp.weight (y + z) ≤ 2}, ?_, ?_⟩
    · have := congrArg (fun x : ℤ => (x : ℝ)) h2
      push_cast at this
      simpa [L] using this
    have hb := card_inter_le (Pauli.sympWord ι z)
    rw [← weight_eq_card, hz, ← card_inter_symp] at hb
    refine ⟨hb.1, fun h0 => card_ball z ?_, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩
    rw [← Symp.weight_eq_zero, hz, h0]
  -- the linear program
  have hlx := Q.liXing hQ hd (fun i => L i ^ 2) (4 ^ n / Vn) (fun i _ => sq_nonneg _) ?_ ?_ ?_
  · -- `2ⁿ K ≤ 4ⁿ / V` gives `K V ≤ 2ⁿ`
    rw [le_div_iff₀ hVpos] at hlx
    have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    rw [h4] at hlx
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have : (finrank ℂ Q : ℝ) * Vn ≤ 2 ^ n := by nlinarith
    exact_mod_cast this
  · -- `f 0 = V² > 0`
    have : L 0 = Vn := by
      simp only [L, sum_range_succ, sum_range_zero, krawtchouk_zero_right, Vn,
        Nat.choose_zero_right, Nat.choose_one_right]
      push_cast; ring
    rw [this]; positivity
  · intro j hj h5
    obtain ⟨c, hc, h0, -⟩ := hF j hj
    rw [hc, h0 h5]; simp
  · intro j hj h5
    obtain ⟨c, hc, _, hc0, hc4, hc3, hc2, hc1⟩ := hF j hj
    rw [hc, div_mul_eq_mul_div, le_div_iff₀ hVpos]
    suffices hkey : (Vn : ℝ) * c ≤ L j ^ 2 by
      have h4 : (0 : ℝ) < 4 ^ n := by positivity
      nlinarith
    -- `V c ≤ L(j)²`
    have h11 : (11 : ℝ) ≤ n := by exact_mod_cast hn
    have hx : (0 : ℝ) ≤ (n : ℝ) - 11 := by linarith
    have hP := poly_le ((n : ℝ) - 11) hx
    simp only [sub_add_cancel] at hP
    have hVr : (Vn : ℝ) = 1 + 3 * n + 9 * ((n : ℝ) * (n - 1) / 2) := by
      simp [Vn, Nat.cast_choose_two]
    have hV0 : (0 : ℝ) ≤ Vn := hVpos.le
    have hL : ∀ s ≤ n, L s = lloydR n s := fun s hs => lloyd_eq n s hs
    interval_cases j
    · rw [hc0 rfl, show L 0 = Vn by
        simp only [L, sum_range_succ, sum_range_zero, krawtchouk_zero_right, Vn,
        Nat.choose_zero_right, Nat.choose_one_right]
        push_cast; ring]
      nlinarith
    · have hc' : (c : ℝ) ≤ 16 * n - 12 := by
        have : (c : ℝ) ≤ ((16 * n - 12 : ℕ) : ℝ) := by exact_mod_cast hc1 rfl
        rwa [Nat.cast_sub (by omega), Nat.cast_mul] at this
      rw [hL 1 (by omega), Nat.cast_one]
      calc (Vn : ℝ) * c ≤ Vn * (16 * n - 12) := mul_le_mul_of_nonneg_left hc' hV0
        _ ≤ lloydR n 1 ^ 2 := by rw [hVr]; exact hP.1
    · have hc' : (c : ℝ) ≤ 16 * n - 16 := by
        have : (c : ℝ) ≤ ((16 * n - 16 : ℕ) : ℝ) := by exact_mod_cast hc2 rfl
        rwa [Nat.cast_sub (by omega), Nat.cast_mul] at this
      rw [hL 2 (by omega), Nat.cast_ofNat]
      calc (Vn : ℝ) * c ≤ Vn * (16 * n - 16) := mul_le_mul_of_nonneg_left hc' hV0
        _ ≤ lloydR n 2 ^ 2 := by rw [hVr]; exact hP.2.1
    · have hc' : (c : ℝ) ≤ 64 := by exact_mod_cast hc3 rfl
      rw [hL 3 (by omega), Nat.cast_ofNat]
      calc (Vn : ℝ) * c ≤ Vn * 64 := mul_le_mul_of_nonneg_left hc' hV0
        _ ≤ lloydR n 3 ^ 2 := by rw [hVr]; exact hP.2.2.1
    · have hc' : (c : ℝ) ≤ 16 := by exact_mod_cast hc4 rfl
      rw [hL 4 (by omega), Nat.cast_ofNat]
      calc (Vn : ℝ) * c ≤ Vn * 16 := mul_le_mul_of_nonneg_left hc' hV0
        _ ≤ lloydR n 4 ^ 2 := by rw [hVr]; exact hP.2.2.2

end QCode
