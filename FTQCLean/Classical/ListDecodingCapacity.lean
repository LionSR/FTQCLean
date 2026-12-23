/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.BinomialEntropy
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# The list-decoding capacity theorem

A code `f : μ → (ι → α)` (an encoding map; `M = |μ|` messages, length `n = |ι|`, alphabet of
`q = |α|` letters) is *`(e, L)`-list-decodable* if every Hamming ball of radius `e` contains the
codewords of at most `L` messages. Then a decoder outputs a list of at most `L` candidates and
corrects every pattern of `e` errors, far beyond half the minimum distance.

**Theorems.**

* `ListDecoding.card_bad_le`, `ListDecoding.exists_isListDecodable`. *Random codes are good.*
  Of the `Q ^ M` encoding maps (`Q = q ^ n`), at most `Q · C(M, L+1) · V^(L+1) · Q^(M-L-1)` fail,
  where `V = V_q(n, e)` is the volume of a ball. So if `Q · C(M, L+1) · V^(L+1) < Q^(L+1)`, an
  `(e, L)`-list-decodable code with `M` messages exists.
* `ListDecoding.exists_isListDecodable_of_entropy`. In rate form: if
  `n log q + (L+1)(log M + n H_q(e/n)) < (L+1) n log q`, that is,
  `R < 1 - H_q(e/n) / log q - 1/(L+1)` for `M = q^(R n)`, such a code exists (`e/n ≤ 1 - 1/q`).
* `ListDecoding.exists_card_ge`, `ListDecoding.exists_card_ge_entropy`. *The converse.* Every code
  `C` has a ball of radius `e` containing at least `|C| V / Q` codewords, so at least
  `|C| exp(n H_q(e/n)) / ((n + 1) Q)` of them. If the rate exceeds `1 - H_q(e/n) / log q` by `ε`,
  some list has exponential size `e^(ε n log q) / (n + 1)`.

Together: the **list-decoding capacity** at radius `p n` is `1 - H_q(p)` (in `q`-ary units),
twice the radius reachable by unique decoding at the Gilbert–Varshamov rate.

**Proof.** A map fails iff some ball `B(y, e)` contains `f(S)` for some `(L+1)`-set of messages
`S`; for fixed `y` and `S` these maps form a box of size `V^(L+1) Q^(M-L-1)`, and there are `Q`
centres and `C(M, L+1)` sets. The converse is double counting: `∑_y |C ∩ B(y, e)| = |C| V`.

## References

* P. Elias, *List decoding for noisy channels*, MIT RLE Tech. Rep. 335 (1957).
* V. V. Zyablov and M. S. Pinsker, *List cascade decoding*, Probl. Inf. Transm. 17 (1981).
* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, Theorem 7.4.1.
-/

open Finset Real

namespace ListDecoding

variable {μ ι α : Type*} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι] [Fintype α]
  [DecidableEq α]

/-- The Hamming ball of radius `e` around `y`. -/
def ball (y : ι → α) (e : ℕ) : Finset (ι → α) := {x | hammingDist y x ≤ e}

theorem card_ball (y : ι → α) (e : ℕ) :
    #(ball y e) = hammingBallCard (Fintype.card α) (Fintype.card ι) e :=
  card_hammingDist_le y e

/-- An encoding map is `(e, L)`-list-decodable if every ball of radius `e` contains the codewords
of at most `L` messages. -/
def IsListDecodable (f : μ → ι → α) (e L : ℕ) : Prop :=
  ∀ y : ι → α, #{m | hammingDist y (f m) ≤ e} ≤ L

instance (e L : ℕ) : DecidablePred fun f : μ → ι → α => IsListDecodable f e L := fun f => by
  unfold IsListDecodable; infer_instance

/-- The maps sending every message of `S` into the ball `B(y, e)`. -/
def box (y : ι → α) (e : ℕ) (S : Finset μ) : Finset (μ → ι → α) :=
  Fintype.piFinset fun m => if m ∈ S then ball y e else univ

theorem card_box (y : ι → α) (e : ℕ) (S : Finset μ) :
    #(box y e S) = hammingBallCard (Fintype.card α) (Fintype.card ι) e ^ #S *
      (Fintype.card α ^ Fintype.card ι) ^ (Fintype.card μ - #S) := by
  rw [box, Fintype.card_piFinset]
  simp only [apply_ite card]
  rw [prod_ite]
  simp only [prod_const, card_ball, card_univ, Fintype.card_fun]
  congr 2
  · congr 1; ext m; simp
  · rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ]
    congr 2; ext m; simp

/-- **Counting bad codes.** -/
theorem card_bad_le (e L : ℕ) :
    #{f : μ → ι → α | ¬ IsListDecodable f e L} ≤
      Fintype.card α ^ Fintype.card ι * (Fintype.card μ).choose (L + 1) *
        hammingBallCard (Fintype.card α) (Fintype.card ι) e ^ (L + 1) *
          (Fintype.card α ^ Fintype.card ι) ^ (Fintype.card μ - (L + 1)) := by
  have hsub : ({f : μ → ι → α | ¬ IsListDecodable f e L} : Finset _) ⊆
      (univ : Finset (ι → α)).biUnion fun y =>
        (powersetCard (L + 1) (univ : Finset μ)).biUnion fun S => box y e S := by
    intro f hf
    simp only [IsListDecodable, mem_filter, mem_univ, true_and, not_forall, not_le] at hf
    obtain ⟨y, hy⟩ := hf
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (s := {m | hammingDist y (f m) ≤ e})
      (n := L + 1) hy
    simp only [mem_biUnion, mem_univ, true_and, mem_powersetCard, subset_univ]
    refine ⟨y, S, hcard, ?_⟩
    simp only [box, Fintype.mem_piFinset]
    intro m
    split_ifs with hm
    · have := hS hm
      simp only [mem_filter, mem_univ, true_and] at this
      simpa [ball] using this
    · exact mem_univ _
  refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
  calc ∑ y : ι → α, #((powersetCard (L + 1) (univ : Finset μ)).biUnion fun S => box y e S)
      ≤ ∑ _y : ι → α, (Fintype.card μ).choose (L + 1) *
          (hammingBallCard (Fintype.card α) (Fintype.card ι) e ^ (L + 1) *
            (Fintype.card α ^ Fintype.card ι) ^ (Fintype.card μ - (L + 1))) := by
        refine sum_le_sum fun y _ => (card_biUnion_le).trans (le_of_eq ?_)
        calc ∑ S ∈ powersetCard (L + 1) (univ : Finset μ), #(box y e S)
            = ∑ _S ∈ powersetCard (L + 1) (univ : Finset μ),
                hammingBallCard (Fintype.card α) (Fintype.card ι) e ^ (L + 1) *
                  (Fintype.card α ^ Fintype.card ι) ^ (Fintype.card μ - (L + 1)) := by
              refine sum_congr rfl fun S hS => ?_
              rw [card_box, (mem_powersetCard.1 hS).2]
          _ = _ := by rw [sum_const, card_powersetCard, card_univ, smul_eq_mul]
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fun, smul_eq_mul]; ring

omit [DecidableEq μ] [DecidableEq ι] in
/-- **Random codes are list-decodable.** If `Q · C(M, L+1) · V^(L+1) < Q^(L+1)`, with
`Q = q ^ n`, an `(e, L)`-list-decodable code with `M` messages exists. -/
theorem exists_isListDecodable [Nonempty α] (e L : ℕ)
    (h : Fintype.card α ^ Fintype.card ι * (Fintype.card μ).choose (L + 1) *
        hammingBallCard (Fintype.card α) (Fintype.card ι) e ^ (L + 1) <
      (Fintype.card α ^ Fintype.card ι) ^ (L + 1)) :
    ∃ f : μ → ι → α, IsListDecodable f e L := by
  classical
  by_contra hcon
  push Not at hcon
  have hbad := card_bad_le (μ := μ) (ι := ι) (α := α) e L
  set Q := Fintype.card α ^ Fintype.card ι
  have hQ : 0 < Q := pow_pos Fintype.card_pos _
  have hall : #{f : μ → ι → α | ¬ IsListDecodable f e L} = Q ^ Fintype.card μ := by
    rw [filter_true_of_mem fun f _ => hcon f, card_univ, Fintype.card_fun, Fintype.card_fun]
  rw [hall] at hbad
  rcases le_or_gt (L + 1) (Fintype.card μ) with hle | hlt
  · have hsplit : Q ^ Fintype.card μ = Q ^ (L + 1) * Q ^ (Fintype.card μ - (L + 1)) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hsplit] at hbad
    have := Nat.mul_lt_mul_of_pos_right h (pow_pos hQ (Fintype.card μ - (L + 1)))
    omega
  · rw [Nat.choose_eq_zero_of_lt hlt] at hbad
    simp only [mul_zero, zero_mul, nonpos_iff_eq_zero] at hbad
    exact (pow_pos hQ _).ne' hbad

omit [DecidableEq μ] [DecidableEq ι] in
/-- **List-decoding capacity, achievability**, in entropy form: if `e / n ≤ 1 - 1/q` and
`n log q + (L+1)(log M + n H_q(e/n)) < (L+1) n log q`, an `(e, L)`-list-decodable code with
`M` messages exists. -/
theorem exists_isListDecodable_of_entropy [Nonempty μ] (e L : ℕ)
    (hq : 2 ≤ Fintype.card α)
    (he : e * Fintype.card α + Fintype.card ι ≤ Fintype.card ι * Fintype.card α)
    (hrate : (Fintype.card ι : ℝ) * log (Fintype.card α) + (L + 1) * (log (Fintype.card μ) +
        Fintype.card ι * qaryEntropy (Fintype.card α) (e / Fintype.card ι)) <
      (L + 1) * (Fintype.card ι * log (Fintype.card α))) :
    ∃ f : μ → ι → α, IsListDecodable f e L := by
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  refine exists_isListDecodable e L ?_
  set n := Fintype.card ι
  set q := Fintype.card α
  set M := Fintype.card μ
  set H := qaryEntropy q (e / n)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast Fintype.card_pos
  have hV := hammingBallCard_le_exp_qaryEntropy hq he
  have hVnn : (0 : ℝ) ≤ hammingBallCard q n e := Nat.cast_nonneg _
  have hC : ((M.choose (L + 1) : ℕ) : ℝ) ≤ (M : ℝ) ^ (L + 1) := by
    exact_mod_cast Nat.choose_le_pow M (L + 1)
  have hQ : ((q ^ n : ℕ) : ℝ) = exp (n * log q) := by
    rw [Nat.cast_pow, ← exp_log hq0, ← exp_natCast_mul, exp_log hq0]
  have key : ((q ^ n * M.choose (L + 1) * hammingBallCard q n e ^ (L + 1) : ℕ) : ℝ) <
      (((q ^ n) ^ (L + 1) : ℕ) : ℝ) := by
    calc ((q ^ n * M.choose (L + 1) * hammingBallCard q n e ^ (L + 1) : ℕ) : ℝ)
        = ((q ^ n : ℕ) : ℝ) * (M.choose (L + 1) : ℝ) * (hammingBallCard q n e : ℝ) ^ (L + 1) := by
          push_cast; ring
      _ ≤ exp (n * log q) * (M : ℝ) ^ (L + 1) * exp (n * H) ^ (L + 1) := by
          rw [hQ]
          gcongr
      _ = exp (n * log q + (L + 1) * (log M + n * H)) := by
          rw [← exp_log hM0, ← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, ← exp_add,
            exp_log hM0]
          congr 1; push_cast; ring
      _ < exp ((L + 1) * (n * log q)) := exp_lt_exp.2 hrate
      _ = (((q ^ n) ^ (L + 1) : ℕ) : ℝ) := by
          rw [Nat.cast_pow, hQ, ← exp_natCast_mul]; push_cast; ring_nf
  exact_mod_cast key

omit [DecidableEq ι] in
/-- **The converse, by double counting**: some ball of radius `e` contains at least `|C| V / Q`
codewords of any code `C`. -/
theorem exists_card_ge [Nonempty α] (C : Finset (ι → α)) (e : ℕ) :
    ∃ y : ι → α, #C * hammingBallCard (Fintype.card α) (Fintype.card ι) e ≤
      Fintype.card α ^ Fintype.card ι * #{c ∈ C | hammingDist y c ≤ e} := by
  classical
  have hsum : ∑ y : ι → α, #{c ∈ C | hammingDist y c ≤ e} =
      #C * hammingBallCard (Fintype.card α) (Fintype.card ι) e := by
    simp only [card_filter]
    rw [sum_comm]
    calc ∑ c ∈ C, ∑ y : ι → α, (if hammingDist y c ≤ e then 1 else 0)
        = ∑ _c ∈ C, hammingBallCard (Fintype.card α) (Fintype.card ι) e := by
          refine sum_congr rfl fun c _ => ?_
          rw [← card_filter, ← card_hammingDist_le c e]
          congr 1; ext y; simp [hammingDist_comm]
      _ = _ := by rw [sum_const, smul_eq_mul]
  by_contra hcon
  push Not at hcon
  have hlt := sum_lt_sum_of_nonempty (univ_nonempty (α := ι → α)) fun y _ => hcon y
  rw [← mul_sum, hsum, sum_const, card_univ, Fintype.card_fun, smul_eq_mul] at hlt
  exact lt_irrefl _ hlt

omit [DecidableEq ι] in
/-- **List-decoding capacity, converse**, in entropy form: some ball of radius `e ≤ n` contains
at least `|C| exp(n H_q(e/n)) / ((n + 1) q^n)` codewords of `C`. -/
theorem exists_card_ge_entropy [Nonempty α] (C : Finset (ι → α)) {e : ℕ}
    (hq : 2 ≤ Fintype.card α) (he : e ≤ Fintype.card ι) :
    ∃ y : ι → α, (#C : ℝ) * exp (Fintype.card ι *
        qaryEntropy (Fintype.card α) (e / Fintype.card ι)) ≤
      (Fintype.card ι + 1) *
        (Fintype.card α ^ Fintype.card ι * #{c ∈ C | hammingDist y c ≤ e}) := by
  obtain ⟨y, hy⟩ := exists_card_ge C e
  refine ⟨y, ?_⟩
  have h1 := exp_qaryEntropy_le_succ_mul_hammingBallCard hq he
  have hy' : (#C : ℝ) * hammingBallCard (Fintype.card α) (Fintype.card ι) e ≤
      Fintype.card α ^ Fintype.card ι * #{c ∈ C | hammingDist y c ≤ e} := by exact_mod_cast hy
  calc (#C : ℝ) * exp (Fintype.card ι * qaryEntropy (Fintype.card α) (e / Fintype.card ι))
      ≤ #C * ((Fintype.card ι + 1) * hammingBallCard (Fintype.card α) (Fintype.card ι) e) := by
        gcongr
    _ = (Fintype.card ι + 1) * (#C * hammingBallCard (Fintype.card α) (Fintype.card ι) e) := by
        ring
    _ ≤ _ := by gcongr

end ListDecoding
