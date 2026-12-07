/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Classical.Linear
import FTQCSkel.ForMathlib.Combinatorics.BinomialEntropy

/-!
# The Hamming bound and the Gilbert-Varshamov bound

The Hamming (sphere-packing) bound and the Gilbert-Varshamov bound for codes over an arbitrary
finite alphabet, and perfect codes.

The exact bounds are stated with the volume `hammingBallCard q n t` of a Hamming ball. The
asymptotic forms are stated as inequalities valid for every length, with natural logarithms:
dividing by `n * log q` gives the book's form.

Source: Gottesman, Sections 4.5.1 and 4.5.2 (Theorems 4.16 and 4.18, Definition 4.14).

## Main definitions

* `ClassicalCode.IsPerfect C t`: equality in the Hamming bound (Definition 4.14).

## Main statements

* `ClassicalCode.hamming_bound`, `ClassicalCode.hamming_bound_entropy`: Theorem 4.16.
* `ClassicalCode.gilbert_varshamov`, `ClassicalCode.gilbert_varshamov_entropy`,
  `LinearCode.gilbert_varshamov`: Theorem 4.18 and the remark on linear codes after it.
* `LinearCode.isPerfect_one_iff`: the perfect codes of distance 3.
-/

open Finset Function Module

namespace ClassicalCode

variable {α ι : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-! ### The Hamming bound -/

/-- The Hamming balls of radius `t` around two words at distance more than `2 * t` are
disjoint. -/
theorem disjoint_hammingBall [DecidableEq ι] {x x' : ι → α} {t : ℕ}
    (h : 2 * t + 1 ≤ hammingDist x x') :
    Disjoint (univ.filter fun y : ι → α => hammingDist x y ≤ t)
      (univ.filter fun y : ι → α => hammingDist x' y ≤ t) := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  simp only [mem_filter, mem_univ, true_and] at hy hy'
  have := hammingDist_triangle x y x'
  rw [hammingDist_comm y x'] at this
  omega

/-- If distinct words of `s` are at distance more than `2 * t`, the balls of radius `t` around
them contain `#s` times the volume of one ball. -/
theorem card_biUnion_hammingBall [DecidableEq ι] {s : Finset (ι → α)} {t : ℕ}
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 * t + 1 ≤ hammingDist x y) :
    #(s.biUnion fun x => univ.filter fun y : ι → α => hammingDist x y ≤ t) =
      #s * hammingBallCard (Fintype.card α) (Fintype.card ι) t := by
  rw [card_biUnion fun x hx x' hx' hxx' => disjoint_hammingBall (hs x hx x' hx' hxx')]
  simp [card_hammingDist_le]

/-- The Hamming bound: a code of distance at least `2 * t + 1` with `K` words of length `n`
over `q` letters satisfies `K * ∑ j ≤ t, (q - 1) ^ j * (n choose j) ≤ q ^ n`
(Gottesman, Theorem 4.16, equation (4.20), p. 72). -/
theorem hamming_bound {C : ClassicalCode α ι} {t : ℕ}
    (hC : ((2 * t + 1 : ℕ) : ℕ∞) ≤ minDist C) :
    C.ncard * hammingBallCard (Fintype.card α) (Fintype.card ι) t ≤
      Fintype.card α ^ Fintype.card ι := by
  classical
  have hs : ∀ x ∈ (Set.toFinite C).toFinset, ∀ y ∈ (Set.toFinite C).toFinset, x ≠ y →
      2 * t + 1 ≤ hammingDist x y := fun x hx y hy =>
    natCast_le_minDist_iff.1 hC x (by simpa using hx) y (by simpa using hy)
  rw [Set.ncard_eq_toFinset_card C, ← card_biUnion_hammingBall hs]
  exact (card_le_univ _).trans_eq (by simp)

omit [DecidableEq α] in
/-- The volume of a Hamming ball is at most the number of all words. -/
theorem hammingBallCard_le_card_pow [Nonempty α] (t : ℕ) :
    hammingBallCard (Fintype.card α) (Fintype.card ι) t ≤ Fintype.card α ^ Fintype.card ι := by
  classical
  rw [← card_hammingDist_le (fun _ => Classical.arbitrary α) t]
  exact (card_le_univ _).trans_eq (by simp)

/-- The entropy form of the Hamming bound, valid for every length:
`log K + n * H_q(t / n) ≤ n * log q + log (n + 1)`, with `H_q` the `q`-ary entropy in natural
units (Gottesman, Theorem 4.16, equation (4.21), p. 72).

**Book erratum:** equation (4.21) is printed without an error term, as
`log_q K / n ≤ 1 - (t / n) log_q (q - 1) - h_q (t / n)` "for large `n`". As printed it is
false: the binary Hamming codes violate it for every `r ≥ 3` (for the [7,4,3] code the left
side is `4 / 7` and the right side is about `0.41`). The inequality holds with the additional
term `log_q (n + 1) / n` on the right, which is what is stated here after multiplication by
`n * log q`. -/
theorem hamming_bound_entropy {C : ClassicalCode α ι} {t : ℕ} (hα : 2 ≤ Fintype.card α)
    (ht : t ≤ Fintype.card ι) (hC : ((2 * t + 1 : ℕ) : ℕ∞) ≤ minDist C) :
    Real.log C.ncard +
        Fintype.card ι * Real.qaryEntropy (Fintype.card α) (t / Fintype.card ι) ≤
      Fintype.card ι * Real.log (Fintype.card α) + Real.log ((Fintype.card ι : ℝ) + 1) := by
  set n := Fintype.card ι
  set q := Fintype.card α
  have hV := exp_qaryEntropy_le_succ_mul_hammingBallCard hα ht
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have key : ∀ K : ℕ, 1 ≤ K → (K : ℝ) * hammingBallCard q n t ≤ (q : ℝ) ^ n →
      Real.log K + n * Real.qaryEntropy q (t / n) ≤ n * Real.log q + Real.log ((n : ℝ) + 1) := by
    intro K hK hKV
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    have h1 : (K : ℝ) * Real.exp (n * Real.qaryEntropy q (t / n)) ≤ ((n : ℝ) + 1) * q ^ n :=
      calc (K : ℝ) * Real.exp (n * Real.qaryEntropy q (t / n))
          ≤ K * (((n : ℝ) + 1) * hammingBallCard q n t) := mul_le_mul_of_nonneg_left hV hK0.le
        _ = ((n : ℝ) + 1) * (K * hammingBallCard q n t) := by ring
        _ ≤ ((n : ℝ) + 1) * q ^ n := by gcongr
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul hK0.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
    linarith
  rcases Nat.eq_zero_or_pos C.ncard with h0 | h0
  · have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
    have h1 := key 1 le_rfl (by simpa using (show ((hammingBallCard q n t : ℕ) : ℝ) ≤
      ((q ^ n : ℕ) : ℝ) by exact_mod_cast hammingBallCard_le_card_pow t))
    simpa [h0] using h1
  · exact key _ h0 (by exact_mod_cast hamming_bound hC)

/-- A code of distance at least `2 * t + 1` is perfect if it meets the Hamming bound with
equality: the balls of radius `t` around the codewords cover all words
(Gottesman, Definition 4.14, p. 73). -/
def IsPerfect (C : ClassicalCode α ι) (t : ℕ) : Prop :=
  ((2 * t + 1 : ℕ) : ℕ∞) ≤ minDist C ∧
    C.ncard * hammingBallCard (Fintype.card α) (Fintype.card ι) t =
      Fintype.card α ^ Fintype.card ι

/-- A code of distance at least `2 * t + 1` is perfect if and only if every word is within
distance `t` of a codeword (Gottesman, text after Definition 4.14, p. 73). -/
theorem isPerfect_iff_forall_exists {C : ClassicalCode α ι} {t : ℕ}
    (hC : ((2 * t + 1 : ℕ) : ℕ∞) ≤ minDist C) :
    IsPerfect C t ↔ ∀ y : ι → α, ∃ x ∈ C, hammingDist x y ≤ t := by
  classical
  have hs : ∀ x ∈ (Set.toFinite C).toFinset, ∀ y ∈ (Set.toFinite C).toFinset, x ≠ y →
      2 * t + 1 ≤ hammingDist x y := fun x hx y hy =>
    natCast_le_minDist_iff.1 hC x (by simpa using hx) y (by simpa using hy)
  rw [IsPerfect, and_iff_right hC, Set.ncard_eq_toFinset_card C,
    ← card_biUnion_hammingBall hs, ← Fintype.card_fun,
    card_eq_iff_eq_univ, eq_univ_iff_forall]
  simp

/-! ### The Gilbert-Varshamov bound -/

/-- The greedy construction behind the Gilbert-Varshamov bound: if
`K * ∑ j ≤ d, (q - 1) ^ j * (n choose j) ≤ q ^ n`, there are `K` words, any two distinct ones
at distance more than `d`. -/
theorem exists_finset_card_eq_of_mul_hammingBallCard_le {K d : ℕ}
    (h : K * hammingBallCard (Fintype.card α) (Fintype.card ι) d ≤
      Fintype.card α ^ Fintype.card ι) :
    ∃ s : Finset (ι → α), #s = K ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → d + 1 ≤ hammingDist x y := by
  classical
  induction K with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ K ih =>
    obtain ⟨s, hs, hsd⟩ := ih (le_trans (Nat.mul_le_mul_right _ K.le_succ) h)
    have hV := hammingBallCard_pos (Fintype.card α) (Fintype.card ι) d
    have hlt : #(s.biUnion fun x => {y : ι → α | hammingDist x y ≤ d}) <
        #(univ : Finset (ι → α)) :=
      calc #(s.biUnion fun x => {y : ι → α | hammingDist x y ≤ d})
          ≤ ∑ x ∈ s, #{y : ι → α | hammingDist x y ≤ d} := card_biUnion_le
        _ = K * hammingBallCard (Fintype.card α) (Fintype.card ι) d := by
          simp [card_hammingDist_le, hs]
        _ < (K + 1) * hammingBallCard (Fintype.card α) (Fintype.card ι) d :=
          Nat.mul_lt_mul_of_pos_right K.lt_succ_self hV
        _ ≤ _ := h
        _ = _ := by simp
    obtain ⟨y, -, hy⟩ := exists_mem_notMem_of_card_lt_card hlt
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, not_exists, not_and, not_le] at hy
    have hys : y ∉ s := fun hy' => by simpa using hy y hy'
    refine ⟨insert y s, by rw [card_insert_of_notMem hys, hs], ?_⟩
    intro a ha b hb hab
    rw [mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · rw [hammingDist_comm]
      exact hy b hb
    · exact hy a ha
    · exact hsd a ha b hb hab

/-- The Gilbert-Varshamov bound: if `K * ∑ j ≤ d, (q - 1) ^ j * (n choose j) ≤ q ^ n`, there is
a code with `K` words of length `n` over `q` letters and distance at least `d + 1`
(Gottesman, Theorem 4.18, equation (4.30), p. 73, with `d + 1` in place of the book's `d`).

**Book ambiguity:** the book claims a code of distance `d`; the proof gives distance at least
`d`, which is the statement here. -/
theorem gilbert_varshamov (α ι : Type*) [Fintype ι] [Fintype α] [DecidableEq α] {K d : ℕ}
    (h : K * hammingBallCard (Fintype.card α) (Fintype.card ι) d ≤
      Fintype.card α ^ Fintype.card ι) :
    ∃ C : ClassicalCode α ι, C.ncard = K ∧ ((d + 1 : ℕ) : ℕ∞) ≤ minDist C := by
  classical
  obtain ⟨s, hs, hsd⟩ := exists_finset_card_eq_of_mul_hammingBallCard_le h
  exact ⟨s, by rw [Set.ncard_coe_finset, hs], natCast_le_minDist_iff.2 fun x hx y hy hxy =>
    hsd x hx y hy hxy⟩

/-- The entropy form of the Gilbert-Varshamov bound, valid for every length: if
`d / n ≤ 1 - 1 / q` and `log K + n * H_q(d / n) ≤ n * log q`, there is a code with `K` words
and distance at least `d` (Gottesman, Theorem 4.18, equation (4.31), p. 73).

**Book erratum:** equation (4.31) is printed without the restriction `d / n ≤ 1 - 1 / q`.
Without it the statement is false: for `q = 2` and `d = n` it would give a binary code with
`2 ^ n` words and distance `n`. With the restriction it holds for every `n`, not only for
large `n`. -/
theorem gilbert_varshamov_entropy (α ι : Type*) [Fintype ι] [Fintype α] [DecidableEq α]
    {K d : ℕ} (hα : 2 ≤ Fintype.card α)
    (hd : d * Fintype.card α + Fintype.card ι ≤ Fintype.card ι * Fintype.card α)
    (h : Real.log K + Fintype.card ι * Real.qaryEntropy (Fintype.card α) (d / Fintype.card ι) ≤
      Fintype.card ι * Real.log (Fintype.card α)) :
    ∃ C : ClassicalCode α ι, C.ncard = K ∧ (d : ℕ∞) ≤ minDist C := by
  set n := Fintype.card ι
  set q := Fintype.card α
  have hball := hammingBallCard_le_exp_qaryEntropy hα hd
  have hKV : K * hammingBallCard q n (d - 1) ≤ q ^ n := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hR : (K : ℝ) * hammingBallCard q n d ≤ (q : ℝ) ^ n :=
      calc (K : ℝ) * hammingBallCard q n d
          ≤ K * Real.exp (n * Real.qaryEntropy q (d / n)) := by gcongr
        _ = Real.exp (Real.log K + n * Real.qaryEntropy q (d / n)) := by
          rw [Real.exp_add, Real.exp_log hK0]
        _ ≤ Real.exp (n * Real.log q) := Real.exp_le_exp.2 h
        _ = (q : ℝ) ^ n := by rw [← Real.log_pow, Real.exp_log (by positivity)]
    have : K * hammingBallCard q n d ≤ q ^ n := by exact_mod_cast hR
    exact le_trans (Nat.mul_le_mul_left _ (hammingBallCard_mono _ _ (Nat.sub_le d 1))) this
  obtain ⟨C, hC, hCd⟩ := gilbert_varshamov α ι hKV
  exact ⟨C, hC, le_trans (by exact_mod_cast (by omega : d ≤ d - 1 + 1)) hCd⟩

end ClassicalCode

namespace LinearCode

open scoped Matrix

variable {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι]

/-- For a nonzero message `c`, all fibers of the map `G ↦ c ᵥ* G` on generator matrices have
the same size. -/
theorem card_filter_vecMul_eq [Fintype K] [DecidableEq ι] {k : ℕ} {c : Fin k → K} (hc : c ≠ 0)
    (x : ι → K) :
    #{G : Matrix (Fin k) ι K | c ᵥ* G = x} = #{G : Matrix (Fin k) ι K | c ᵥ* G = 0} := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  rw [Pi.zero_apply] at hi
  set M : Matrix (Fin k) ι K := Matrix.of fun i' j => if i' = i then (c i)⁻¹ * x j else 0
  have hM : c ᵥ* M = x := by
    ext j
    simp [M, Matrix.vecMul, dotProduct, mul_ite, mul_inv_cancel_left₀ hi]
  refine card_nbij' (· - M) (· + M) ?_ ?_ ?_ ?_ <;> intro G hG <;>
    simp_all [Matrix.vecMul_sub, Matrix.vecMul_add]

/-- For a nonzero message `c`, the map `G ↦ c ᵥ* G` takes each value equally often:
`q ^ n` times the size of a fiber is the number of generator matrices. -/
theorem card_pow_mul_card_filter_vecMul_eq_zero [Fintype K] [DecidableEq ι] {k : ℕ}
    {c : Fin k → K} (hc : c ≠ 0) :
    Fintype.card K ^ Fintype.card ι * #{G : Matrix (Fin k) ι K | c ᵥ* G = 0} =
      Fintype.card (Matrix (Fin k) ι K) := by
  have h := card_eq_sum_card_fiberwise (f := fun G : Matrix (Fin k) ι K => c ᵥ* G)
    (s := univ) (t := univ) (by simp)
  rw [card_univ] at h
  rw [h, sum_congr rfl fun x _ => card_filter_vecMul_eq hc x, sum_const, card_univ,
    Fintype.card_fun, smul_eq_mul]

/-- For a nonzero message `c`, the number of generator matrices `G` for which `c ᵥ* G` has weight
at most `d`, times `q ^ n`, is the volume of a ball of radius `d` times the number of all
generator matrices. -/
theorem card_pow_mul_card_filter_hammingNorm_vecMul_le [Fintype K] [DecidableEq ι] {k : ℕ}
    {c : Fin k → K} (hc : c ≠ 0) (d : ℕ) :
    Fintype.card K ^ Fintype.card ι * #{G : Matrix (Fin k) ι K | hammingNorm (c ᵥ* G) ≤ d} =
      hammingBallCard (Fintype.card K) (Fintype.card ι) d * Fintype.card (Matrix (Fin k) ι K) := by
  classical
  have hfib : ∀ x ∈ ({x : ι → K | hammingNorm x ≤ d} : Finset (ι → K)),
      #{G ∈ ({G : Matrix (Fin k) ι K | hammingNorm (c ᵥ* G) ≤ d} : Finset _) | c ᵥ* G = x} =
        #{G : Matrix (Fin k) ι K | c ᵥ* G = 0} := by
    intro x hx
    rw [filter_filter, ← card_filter_vecMul_eq hc x]
    congr 1
    ext G
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp] at hx ⊢
    rintro rfl
    exact hx
  have hball := card_hammingDist_le (0 : ι → K) d
  simp only [hammingDist_zero_left] at hball
  rw [card_eq_sum_card_fiberwise (f := fun G => c ᵥ* G) (t := {x : ι → K | hammingNorm x ≤ d})
    (fun G hG => by simpa using hG), sum_congr rfl hfib, sum_const, smul_eq_mul, hball,
    ← card_pow_mul_card_filter_vecMul_eq_zero hc]
  ring

/-- The Gilbert-Varshamov bound for linear codes: if
`q ^ k * ∑ j ≤ d, (q - 1) ^ j * (n choose j) ≤ q ^ n`, there is a linear code of dimension `k`
and distance at least `d + 1` (Gottesman, remark after Theorem 4.18, p. 74, stated there
without proof for `q = 2`). -/
theorem gilbert_varshamov (K ι : Type*) [Field K] [Fintype K] [DecidableEq K] [Fintype ι]
    {k d : ℕ}
    (h : Fintype.card K ^ k * hammingBallCard (Fintype.card K) (Fintype.card ι) d ≤
      Fintype.card K ^ Fintype.card ι) :
    ∃ C : LinearCode K ι, finrank K C = k ∧
      ((d + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set (ι → K)) := by
  classical
  set q := Fintype.card K
  set n := Fintype.card ι
  set N := Fintype.card (Matrix (Fin k) ι K)
  set bad := (univ.filter fun c : Fin k → K => c ≠ 0).biUnion
    fun c => {G : Matrix (Fin k) ι K | hammingNorm (c ᵥ* G) ≤ d}
  have hV := hammingBallCard_pos q n d
  have hqk : 1 ≤ q ^ k := Nat.one_le_pow _ _ Fintype.card_pos
  have h1 : q ^ n * #bad ≤ (q ^ k - 1) * hammingBallCard q n d * N :=
    calc q ^ n * #bad
        ≤ q ^ n * ∑ c ∈ univ.filter fun c : Fin k → K => c ≠ 0,
          #{G : Matrix (Fin k) ι K | hammingNorm (c ᵥ* G) ≤ d} :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ c ∈ univ.filter fun c : Fin k → K => c ≠ 0, hammingBallCard q n d * N := by
          rw [mul_sum]
          exact sum_congr rfl fun c hc =>
            card_pow_mul_card_filter_hammingNorm_vecMul_le (mem_filter.1 hc).2 d
      _ = (q ^ k - 1) * hammingBallCard q n d * N := by
          rw [sum_const, smul_eq_mul, filter_ne', card_erase_of_mem (mem_univ _), card_univ,
            Fintype.card_fun, Fintype.card_fin, mul_assoc]
  have h2 : (q ^ k - 1) * hammingBallCard q n d < q ^ n :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hqk one_pos) hV) h
  have hbad : #bad < #(univ : Finset (Matrix (Fin k) ι K)) := by
    rw [card_univ]
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ n) (lt_of_le_of_lt h1 ?_)
    exact Nat.mul_lt_mul_of_pos_right h2 Fintype.card_pos
  obtain ⟨G, -, hG⟩ := exists_mem_notMem_of_card_lt_card hbad
  have hgood : ∀ c : Fin k → K, c ≠ 0 → d + 1 ≤ hammingNorm (c ᵥ* G) := by
    intro c hc
    by_contra hlt
    exact hG (mem_biUnion.2 ⟨c, by simpa using hc, by simpa using (by omega :
      hammingNorm (c ᵥ* G) ≤ d)⟩)
  have hli : LinearIndependent K G.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc0 : c = 0 := by
      by_contra hc0
      have h3 := hgood c hc0
      rw [Matrix.vecMul_eq_sum] at h3
      rw [show (∑ i, c i • G i) = 0 from hc] at h3
      simp at h3
    simp [hc0]
  refine ⟨ofGenerator G, ?_, natCast_le_minDist_ofGenerator G hgood⟩
  rw [← card_eq_finrank_of_ofGenerator_eq hli rfl, Fintype.card_fin]

/-- A linear code of dimension `n - r` and distance at least 3 is perfect if and only if
`1 + (q - 1) * n = q ^ r` (Gottesman, text after Definition 4.14, p. 73). -/
theorem isPerfect_one_iff [Fintype K] (C : LinearCode K ι) {r : ℕ}
    (hr : finrank K C + r = Fintype.card ι)
    (hC : (3 : ℕ∞) ≤ ClassicalCode.minDist (C : Set (ι → K))) :
    ClassicalCode.IsPerfect (C : Set (ι → K)) 1 ↔
      1 + (Fintype.card K - 1) * Fintype.card ι = Fintype.card K ^ r := by
  have hcard : (C : Set (ι → K)).ncard = Fintype.card K ^ finrank K C := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
    exact Module.natCard_eq_pow_finrank (K := K) (V := C)
  have hq : 0 < Fintype.card K ^ finrank K C := pow_pos Fintype.card_pos _
  rw [ClassicalCode.IsPerfect, and_iff_right (by simpa using hC), hcard, ← hr, pow_add,
    Nat.mul_left_cancel_iff hq]
  simp [hammingBallCard, sum_range_succ]

end LinearCode
