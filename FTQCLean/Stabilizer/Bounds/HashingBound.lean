/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Bounds.CodeCounting
import FTQCLean.Stabilizer.Decoding.MLDecoding
import FTQCLean.ForMathlib.Coding.ShannonEntropy

/-!
# The hashing bound: random stabilizer codes achieve rate `1 - H(p)` on Pauli channels

Gottesman's Chapter 19 ("Wholesale error correction: channel capacity") studies the rate at
which quantum information can be sent reliably through many uses of a noisy channel. For the
independent Pauli channel, which applies to each qubit the Pauli error `(x, z)` with probability
`q (x, z)`, independently, the basic achievability result is the *hashing bound*: random
stabilizer codes, decoded by maximum likelihood, achieve every rate `R < 1 - H(q)`, where
`H(q)` is the Shannon entropy of `q` in bits. For the depolarizing channel with error
probability `p` this is `1 - h(p) - p log₂ 3`.

The proof is the random-coding argument of Bennett-DiVincenzo-Smolin-Wootters, made finite:

* **Counting codes.** By Gottesman's eq. (7.3) (`StabCode.card_sub_one_mul_card_logical`) a fixed
  nonzero Pauli class is a nontrivial logical operator for the same number of `[[n, k]]` codes,
  at most the fraction `2^k / 2^n` of them (`StabCode.card_logical_mul_le`).
* **Typical-set decoding.** For a set `T` of errors, the decoder that maps each syndrome to an
  element of `T` with that syndrome succeeds on every `e ∈ T` that no `f ∈ T` differs from by a
  nontrivial logical operator (`CosetDecoding.sum_sub_le_succProb_typicalDecoder`). Averaging
  over codes, some `[[n, k]]` code fails with probability at most `p(Tᶜ) + |T| 2^k / 2^n`, and
  so does every maximum-likelihood decoder for it (`StabCode.exists_numLogical_eq_succProb_ge`).
* **The typical set.** For the product distribution, the strings of probability at least
  `e^{-n (H + δ)}` number at most `e^{n (H + δ)}` (`IIDProb.card_typicalSet_le`) and carry
  probability at least `1 - Var / (n δ²)`, by Chebyshev's inequality for the surprisal, a sum of
  independent identically distributed variables (`IIDProb.sum_typicalSet_ge`).

Choosing `δ` half the gap between `1 - H` and `R` (in natural units) makes both error terms
tend to zero, with explicit bounds and no measure theory.

All entropies are in natural units: the hypothesis `R log 2 + H(q) < log 2` is `R < 1 - H₂(q)`.

Sources: C. H. Bennett, D. P. DiVincenzo, J. A. Smolin, W. K. Wootters, *Mixed-state
entanglement and quantum error correction*, Phys. Rev. A 54 (1996) 3824, Sections 3.2.2 and 5;
D. P. DiVincenzo, P. W. Shor, J. A. Smolin, *Quantum-channel capacity of very noisy channels*,
Phys. Rev. A 57 (1998) 830, for random stabilizer codes; M. M. Wilde, *Quantum Information
Theory*, the chapter on quantum communication (the hashing bound for Pauli channels);
D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (2026 draft), Section 7.1 (eq. (7.3)), Proposition 3.13
(decoding probabilities) and Chapter 19.

## Main definitions

* `IIDProb.surprisalVar q`, `IIDProb.typicalSet q δ`.
* `CosetDecoding.typicalDecoder σ T`, `CosetDecoding.confusableCount S N T e`.
* `StabCode.iidPauli q`: the independent Pauli channel on `n` qubits, as a distribution on
  Pauli classes; `StabCode.depolarizingDist p`.
* `StabCode.IsAchievableRate q R`, `StabCode.stabilizerCapacity q`: achievable rates with
  stabilizer codes and maximum-likelihood decoding, and their supremum.

## Main statements

* `IIDProb.sum_prod_mul_sum_sq`, `IIDProb.sum_filter_le_abs_sum_le`: the variance of a sum of
  independent variables and Chebyshev's inequality on a finite product space.
* `IIDProb.card_typicalSet_le`, `IIDProb.sum_typicalSet_ge`: the typical set is small and
  likely.
* `StabCode.card_logical_mul_le`: a nonzero error is a logical operator for at most the fraction
  `2^{-(n-k)}` of the `[[n, k]]` codes.
* `StabCode.exists_numLogical_eq_sum_confusable_le`,
  `StabCode.exists_numLogical_eq_succProb_ge`: random stabilizer codes against a typical set.
* `StabCode.exists_numLogical_eq_succProb_iidPauli`: the finite-length estimate
  `P_fail ≤ Var / (n δ²) + e^{n (H + δ)} 2^k / 2^n`.
* `StabCode.hashing_bound`: **the hashing bound**, every rate `R < 1 - H(q)` is achievable.
* `StabCode.hashing_bound_depolarizing`: the rate `1 - h(p) - p log₂ 3` for the depolarizing
  channel.
* `StabCode.one_sub_entropy_div_le_stabilizerCapacity`,
  `StabCode.hashing_le_stabilizerCapacity_depolarizing`: the capacity is at least the hashing
  bound.
-/
open Finset

/-! ### Independent identically distributed product distributions -/

namespace IIDProb

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- The total mass of the product distribution `x ↦ ∏ i, q (x i)` is `(∑ a, q a) ^ n`. -/
theorem sum_prod (q : α → ℝ) : ∑ x : ι → α, ∏ i, q (x i) = (∑ a, q a) ^ Fintype.card ι := by
  rw [← Fintype.prod_sum (fun (_ : ι) a => q a), Finset.prod_const, Finset.card_univ]

/-- The expectation of a product of functions of distinct coordinates factorizes. -/
theorem sum_prod_mul_mul (q g : α → ℝ) (i j : ι) :
    ∑ x : ι → α, (∏ l, q (x l)) * (g (x i) * g (x j)) =
      ∏ l, ∑ a, q a * ((if l = i then g a else 1) * (if l = j then g a else 1)) := by
  rw [Fintype.prod_sum]
  refine Fintype.sum_congr _ _ fun x => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
  simp

/-- **The variance of a sum of independent identically distributed variables.** If `q` is a
probability distribution and `g` has mean zero under `q`, then under the product distribution
the second moment of `∑ i, g (x i)` is `n` times the second moment of `g`. -/
theorem sum_prod_mul_sum_sq (q g : α → ℝ) (hq1 : ∑ a, q a = 1) (hg : ∑ a, q a * g a = 0) :
    ∑ x : ι → α, (∏ i, q (x i)) * (∑ i, g (x i)) ^ 2 =
      Fintype.card ι * ∑ a, q a * g a ^ 2 := by
  have hexp : ∀ x : ι → α, (∏ i, q (x i)) * (∑ i, g (x i)) ^ 2 =
      ∑ i, ∑ j, (∏ l, q (x l)) * (g (x i) * g (x j)) := fun x => by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (univ : Finset (ι → α))) (t := (univ : Finset ι))]
  simp_rw [sum_prod_mul_mul]
  have hij : ∀ i j : ι, (∏ l, ∑ a, q a * ((if l = i then g a else 1) *
      (if l = j then g a else 1))) = if i = j then ∑ a, q a * g a ^ 2 else 0 := by
    intro i j
    by_cases h : i = j
    · subst h
      rw [Finset.prod_eq_single i]
      · simp [sq]
      · intro l _ hl
        simp [hl, hq1]
      · simp
    · simp only [h, ↓reduceIte]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [h, hg]
  simp_rw [hij]
  simp

/-- **Chebyshev's inequality** for a sum of independent identically distributed variables of
mean zero: the probability that `|∑ i, g (x i)| ≥ t` is at most `n E[g²] / t²`. -/
theorem sum_filter_le_abs_sum_le (q g : α → ℝ) (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1)
    (hg : ∑ a, q a * g a = 0) {t : ℝ} (ht : 0 < t) :
    ∑ x ∈ univ.filter (fun x : ι → α => t ≤ |∑ i, g (x i)|), ∏ i, q (x i) ≤
      Fintype.card ι * (∑ a, q a * g a ^ 2) / t ^ 2 := by
  rw [le_div_iff₀ (by positivity), ← sum_prod_mul_sum_sq q g hq1 hg, Finset.sum_mul]
  calc ∑ x ∈ univ.filter (fun x : ι → α => t ≤ |∑ i, g (x i)|), (∏ i, q (x i)) * t ^ 2
      ≤ ∑ x ∈ univ.filter (fun x : ι → α => t ≤ |∑ i, g (x i)|),
          (∏ i, q (x i)) * (∑ i, g (x i)) ^ 2 := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hx' := (Finset.mem_filter.1 hx).2
        have hP : 0 ≤ ∏ i, q (x i) := Finset.prod_nonneg fun i _ => hq _
        have : t ^ 2 ≤ (∑ i, g (x i)) ^ 2 := by
          rw [← sq_abs (∑ i, g (x i))]
          exact pow_le_pow_left₀ ht.le hx' 2
        exact mul_le_mul_of_nonneg_left this hP
    _ ≤ ∑ x : ι → α, (∏ i, q (x i)) * (∑ i, g (x i)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
          mul_nonneg (Finset.prod_nonneg fun i _ => hq _) (sq_nonneg _)

/-! ### Entropy and the typical set -/

/-- The centered surprisal `-log q a - H(q)`, a random variable of mean zero. -/
noncomputable def surprisal (q : α → ℝ) (a : α) : ℝ :=
  -Real.log (q a) - DiscreteEntropy.H q

/-- The variance `∑ a, q a (-log q a - H(q))²` of the surprisal. -/
noncomputable def surprisalVar (q : α → ℝ) : ℝ :=
  ∑ a, q a * surprisal q a ^ 2

theorem entropy_nonneg {q : α → ℝ} (hq : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1) :
    0 ≤ DiscreteEntropy.H q :=
  Finset.sum_nonneg fun a _ => Real.negMulLog_nonneg (hq a) (hq1 a)

theorem surprisalVar_nonneg {q : α → ℝ} (hq : ∀ a, 0 ≤ q a) : 0 ≤ surprisalVar q :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hq a) (sq_nonneg _)

/-- The surprisal has mean zero. -/
theorem sum_mul_surprisal {q : α → ℝ} (hq1 : ∑ a, q a = 1) : ∑ a, q a * surprisal q a = 0 := by
  simp only [surprisal, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq1, one_mul,
    DiscreteEntropy.H,
    Real.negMulLog]
  simp

/-- The typical set: the strings whose probability under the product distribution is at least
`e^{-n (H(q) + δ)}`. -/
noncomputable def typicalSet (q : α → ℝ) (δ : ℝ) : Finset (ι → α) :=
  univ.filter fun x => Real.exp (-(Fintype.card ι * (DiscreteEntropy.H q + δ))) ≤ ∏ i, q (x i)

/-- The typical set has at most `e^{n (H(q) + δ)}` elements: each carries probability at least
`e^{-n (H(q) + δ)}`. -/
theorem card_typicalSet_le {q : α → ℝ} (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) (δ : ℝ) :
    (#(typicalSet (ι := ι) q δ) : ℝ) ≤ Real.exp (Fintype.card ι * (DiscreteEntropy.H q + δ)) := by
  set c := Fintype.card ι * (DiscreteEntropy.H q + δ)
  have h1 : (#(typicalSet (ι := ι) q δ) : ℝ) * Real.exp (-c) ≤ 1 := by
    calc (#(typicalSet (ι := ι) q δ) : ℝ) * Real.exp (-c)
        = ∑ _x ∈ typicalSet (ι := ι) q δ, Real.exp (-c) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ typicalSet (ι := ι) q δ, ∏ i, q (x i) :=
          Finset.sum_le_sum fun x hx => (Finset.mem_filter.1 hx).2
      _ ≤ ∑ x : ι → α, ∏ i, q (x i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
            Finset.prod_nonneg fun i _ => hq _
      _ = 1 := by rw [sum_prod, hq1, one_pow]
  have h2 : Real.exp (-c) * Real.exp c = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 : 0 < Real.exp c := Real.exp_pos c
  nlinarith [Real.exp_pos (-c)]

/-- An atypical string of positive probability has a large total surprisal. -/
theorem le_sum_surprisal_of_notMem_typicalSet {q : α → ℝ} (hq : ∀ a, 0 ≤ q a) {δ : ℝ}
    {x : ι → α} (hx : x ∉ typicalSet q δ) (hx0 : ∏ i, q (x i) ≠ 0) :
    Fintype.card ι * δ ≤ ∑ i, surprisal q (x i) := by
  simp only [typicalSet, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
  have hpos : 0 < ∏ i, q (x i) :=
    lt_of_le_of_ne (Finset.prod_nonneg fun i _ => hq _) (Ne.symm hx0)
  have hlog : Real.log (∏ i, q (x i)) < -(Fintype.card ι * (DiscreteEntropy.H q + δ)) := by
    rw [← Real.log_exp (-(Fintype.card ι * (DiscreteEntropy.H q + δ)))]
    exact Real.log_lt_log hpos hx
  rw [Real.log_prod (fun i _ => Finset.prod_ne_zero_iff.1 hx0 i (Finset.mem_univ i))] at hlog
  simp only [surprisal, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  linarith

/-- **The typical set carries almost all the probability** (the weak law of large numbers, via
Chebyshev's inequality): the typical set has probability at least `1 - Var / (n δ²)`. -/
theorem sum_typicalSet_ge {q : α → ℝ} (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) {δ : ℝ}
    (hδ : 0 < δ) (hn : 0 < Fintype.card ι) :
    1 - surprisalVar q / (Fintype.card ι * δ ^ 2) ≤
      ∑ x ∈ typicalSet (ι := ι) q δ, ∏ i, q (x i) := by
  classical
  have hn' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hn
  have ht : 0 < (Fintype.card ι : ℝ) * δ := mul_pos hn' hδ
  have hsplit := Finset.sum_filter_add_sum_filter_not univ (· ∈ typicalSet (ι := ι) q δ)
    (fun x : ι → α => ∏ i, q (x i))
  rw [sum_prod, hq1, one_pow, Finset.filter_mem_eq_inter, Finset.univ_inter] at hsplit
  have hcomp : ∑ x ∈ univ.filter (fun x => x ∉ typicalSet (ι := ι) q δ), ∏ i, q (x i) ≤
      surprisalVar q / (Fintype.card ι * δ ^ 2) :=
    calc ∑ x ∈ univ.filter (fun x => x ∉ typicalSet (ι := ι) q δ), ∏ i, q (x i)
        = ∑ x ∈ (univ.filter (fun x => x ∉ typicalSet (ι := ι) q δ)).filter
            (fun x => ∏ i, q (x i) ≠ 0), ∏ i, q (x i) := (Finset.sum_filter_ne_zero _).symm
      _ ≤ ∑ x ∈ univ.filter (fun x : ι → α =>
            Fintype.card ι * δ ≤ |∑ i, surprisal q (x i)|), ∏ i, q (x i) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ =>
            Finset.prod_nonneg fun i _ => hq _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact (le_sum_surprisal_of_notMem_typicalSet hq hx.1 hx.2).trans (le_abs_self _)
      _ ≤ Fintype.card ι * surprisalVar q / (Fintype.card ι * δ) ^ 2 :=
          sum_filter_le_abs_sum_le q _ hq hq1 (sum_mul_surprisal hq1) ht
      _ = surprisalVar q / (Fintype.card ι * δ ^ 2) := by
          field_simp
  linarith

end IIDProb

/-! ### Decoding by a typical set -/

namespace CosetDecoding

variable {V Syn : Type*} [AddCommGroup V] [Fintype V]

open Classical in
/-- The typical-set decoder: for the syndrome `s` it returns some element of `T` of syndrome `s`,
if there is one (and `0` otherwise). -/
noncomputable def typicalDecoder (σ : V → Syn) (T : Finset V) (s : Syn) : V :=
  if h : ∃ f ∈ T, σ f = s then h.choose else 0

omit [Fintype V] in
/-- The typical-set decoder succeeds on an element `e ∈ T` no other element of which differs from
`e` by an element of `N \ S` (a nontrivial logical operator). -/
theorem sub_typicalDecoder_mem {S N : AddSubgroup V} {σ : V → Syn}
    (hσ : ∀ u v, σ u = σ v ↔ u - v ∈ N) {T : Finset V} {e : V} (he : e ∈ T)
    (hgood : ∀ f ∈ T, f - e ∈ N → f - e ∈ S) : e - typicalDecoder σ T (σ e) ∈ S := by
  unfold typicalDecoder
  split_ifs with h
  · obtain ⟨hfT, hfσ⟩ := h.choose_spec
    rw [← neg_sub]
    exact S.neg_mem (hgood _ hfT ((hσ _ _).1 hfσ))
  · exact absurd ⟨e, he, rfl⟩ h

open Classical in
/-- The number of elements `f ∈ T` that are confusable with `e`: `f - e ∈ N \ S`, so that `f`
and `e` have the same syndrome but act differently on the code. -/
noncomputable def confusableCount (S N : AddSubgroup V) (T : Finset V) (e : V) : ℕ :=
  #(T.filter fun f => f - e ∈ N ∧ f - e ∉ S)

/-- **Typical-set decoding.** The typical-set decoder fails only on the errors outside `T` and on
the errors in `T` confusable with another element of `T`: its probability of success is at
least `p(T) - ∑_{e ∈ T} p e · #{f ∈ T confusable with e}`. -/
theorem sum_sub_le_succProb_typicalDecoder {S N : AddSubgroup V} {σ : V → Syn}
    (hσ : ∀ u v, σ u = σ v ↔ u - v ∈ N) {p : V → ℝ} (hp : ∀ e, 0 ≤ p e) (T : Finset V) :
    ∑ e ∈ T, p e - ∑ e ∈ T, p e * confusableCount S N T e ≤
      succProb S σ p (typicalDecoder σ T) := by
  classical
  have hsub : ∑ e ∈ T, (if e - typicalDecoder σ T (σ e) ∈ S then p e else 0) ≤
      succProb S σ p (typicalDecoder σ T) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => by
      split_ifs
      exacts [hp e, le_rfl]
  refine le_trans ?_ hsub
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  rcases Nat.eq_zero_or_pos (confusableCount S N T e) with h0 | h0
  · have hgood : ∀ f ∈ T, f - e ∈ N → f - e ∈ S := by
      intro f hf hfN
      by_contra hfS
      have : f ∈ T.filter fun f => f - e ∈ N ∧ f - e ∉ S :=
        Finset.mem_filter.2 ⟨hf, hfN, hfS⟩
      rw [confusableCount, Finset.card_eq_zero] at h0
      convert Finset.notMem_empty f
      simp_all
    rw [ite_eq_left (sub_typicalDecoder_mem hσ he hgood), h0]
    simp
  · have h1 : (1 : ℝ) ≤ confusableCount S N T e := by exact_mod_cast h0
    have : 0 ≤ if e - typicalDecoder σ T (σ e) ∈ S then p e else 0 := by
      split_ifs
      exacts [hp e, le_rfl]
    nlinarith [hp e]

end CosetDecoding

/-! ### Random stabilizer codes -/

namespace StabCode

open CosetDecoding Module

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- On no qubits the only Pauli class is `0`. -/
theorem eq_zero_of_isEmpty [IsEmpty ι] (v : Symp ι F2) : v = 0 := by
  funext j
  cases j with
  | inl i => exact isEmptyElim i
  | inr i => exact isEmptyElim i

/-- Gottesman (7.3), the exact fraction of binary stabilizer codes with a
given nonzero logical Pauli. The value is also set to zero for length zero. -/
noncomputable def logicalFraction (n k : ℕ) : ℝ :=
  2 ^ (n - k) * (4 ^ k - 1) / (4 ^ n - 1)

theorem logicalFraction_nonneg (n k : ℕ) : 0 ≤ logicalFraction n k :=
  div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 (one_le_pow₀ (by norm_num))))
    (sub_nonneg.2 (one_le_pow₀ (by norm_num)))

theorem logicalFraction_le {n k : ℕ} (hk : k ≤ n) :
    logicalFraction n k ≤ 2 ^ k / 2 ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [show k = 0 by omega, logicalFraction]
  have hn' : 0 < (4 : ℝ) ^ n - 1 := sub_pos.2 (one_lt_pow₀ (by norm_num) hn.ne')
  have ha : (2 : ℝ) ^ n = 2 ^ (n - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
  have heq (m : ℕ) : (4 : ℝ) ^ m = (2 ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [logicalFraction, div_le_div_iff₀ hn' (by positivity), heq n, heq k, ha]
  have h : (1 : ℝ) ≤ (2 ^ (n - k)) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ k)]

/-- The exact count of Gottesman (7.3) in probability form. -/
theorem card_logical_eq {k : ℕ} (hk : k ≤ Fintype.card ι) {v : Symp ι F2} (hv : v ≠ 0) :
    (Nat.card {S : StabCode ι // S.numLogical = k ∧ v ∈ Symp.dual S.hat ∧ v ∉ S.hat} : ℝ) =
      Nat.card {S : StabCode ι // S.numLogical = k} * logicalFraction (Fintype.card ι) k := by
  have hn : Fintype.card ι ≠ 0 := fun h => by
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h
    exact hv (eq_zero_of_isEmpty v)
  have hn' : 0 < (4 : ℝ) ^ Fintype.card ι - 1 := sub_pos.2 (one_lt_pow₀ (by norm_num) hn)
  have h := card_sub_one_mul_card_logical hk hv
  rw [two_pow_add_sub_two_pow_sub hk] at h
  have h4n : 1 ≤ 4 ^ Fintype.card ι := Nat.one_le_pow _ _ (by norm_num)
  have h4k : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have := congrArg (fun m : ℕ => (m : ℝ)) h
  push_cast [Nat.cast_sub h4n, Nat.cast_sub h4k] at this
  rw [logicalFraction, mul_div_assoc', eq_div_iff hn'.ne', mul_comm]
  exact this

/-- **The fraction of codes for which a fixed error is a nontrivial logical operator.** For a
nonzero class `v` and `k ≤ n`, at most the fraction `2^k / 2^n = 2^{-(n-k)}` of the `[[n, k]]`
stabilizer codes have `v ∈ N̂(S) \ Ŝ` (from Gottesman, eq. (7.3): the exact fraction is
`2^{n-k} (4^k - 1) / (4^n - 1)`). -/
theorem card_logical_mul_le {k : ℕ} (hk : k ≤ Fintype.card ι) {v : Symp ι F2} (hv : v ≠ 0) :
    (Nat.card {S : StabCode ι // S.numLogical = k ∧ v ∈ Symp.dual S.hat ∧ v ∉ S.hat} : ℝ) *
        2 ^ Fintype.card ι ≤
      Nat.card {S : StabCode ι // S.numLogical = k} * 2 ^ k := by
  rw [card_logical_eq hk hv, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).1
    (logicalFraction_le hk)) (by positivity)

/-- There are `[[n, k]]` stabilizer codes for every `k ≤ n`. -/
theorem card_numLogical_ne_zero {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Nat.card {S : StabCode ι // S.numLogical = k} ≠ 0 := by
  intro h0
  have h := card_numLogical_eq_mul_prod (ι := ι) hk
  rw [h0, zero_mul] at h
  refine (Nat.mul_pos (Nat.two_pow_pos _) (Finset.prod_pos fun i hi => ?_)).ne' h.symm
  rw [Finset.mem_range] at hi
  exact Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by norm_num))

/-- **Random stabilizer codes against a typical set** (Bennett-DiVincenzo-Smolin-Wootters 1996,
Section 3; Gottesman, Section 7.1). For every probability distribution `p` of Pauli errors,
every set `T` of errors and every `k ≤ n`, some `[[n, k]]` stabilizer code has
`∑_{e ∈ T} p e · #{f ∈ T : f - e ∈ N̂(S) \ Ŝ} ≤ |T| 2^k / 2^n`.

The proof averages over all `[[n, k]]` codes: each nonzero `f - e` is a nontrivial logical
operator for at most the fraction `2^{-(n-k)}` of them (`StabCode.card_logical_mul_le`). -/
theorem exists_numLogical_eq_sum_confusable_le [DecidableEq ι] {k : ℕ} (hk : k ≤ Fintype.card ι)
    {p : Symp ι F2 → ℝ} (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) (T : Finset (Symp ι F2)) :
    ∃ S : StabCode ι, S.numLogical = k ∧
      ∑ e ∈ T, p e * (confusableCount S.hat.toAddSubgroup (Symp.dual S.hat).toAddSubgroup T e : ℝ)
        ≤ #T * 2 ^ k / 2 ^ Fintype.card ι := by
  classical
  let : Fintype (StabCode ι) := Fintype.ofFinite _
  set n := Fintype.card ι
  set 𝒞 : Finset (StabCode ι) := univ.filter fun S => S.numLogical = k with h𝒞def
  have h𝒞 : #𝒞 = Nat.card {S : StabCode ι // S.numLogical = k} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set P : Symp ι F2 → Symp ι F2 → StabCode ι → Prop := fun e f S =>
    f - e ∈ (Symp.dual S.hat).toAddSubgroup ∧ f - e ∉ S.hat.toAddSubgroup with hPdef
  -- the codes for which a fixed pair is confusable
  have hpair : ∀ e f : Symp ι F2, #(𝒞.filter (P e f)) * 2 ^ n ≤ #𝒞 * 2 ^ k := by
    intro e f
    by_cases hfe : f - e = 0
    · have : 𝒞.filter (P e f) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun S _ h => h.2 ?_
        rw [hfe]
        exact zero_mem _
      rw [this, card_empty, zero_mul]
      exact Nat.zero_le _
    · have h := card_logical_mul_le hk hfe
      have hc : #(𝒞.filter (P e f)) = Nat.card {S : StabCode ι //
          S.numLogical = k ∧ f - e ∈ Symp.dual S.hat ∧ f - e ∉ S.hat} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, h𝒞def, Finset.filter_filter]
        rfl
      rw [hc, h𝒞]
      exact_mod_cast h
  -- the average number of confusable partners
  have hsum : ∀ e, (∑ S ∈ 𝒞, confusableCount S.hat.toAddSubgroup
      (Symp.dual S.hat).toAddSubgroup T e) * 2 ^ n ≤ #T * (#𝒞 * 2 ^ k) := by
    intro e
    have : ∑ S ∈ 𝒞, confusableCount S.hat.toAddSubgroup (Symp.dual S.hat).toAddSubgroup T e =
        ∑ f ∈ T, #(𝒞.filter (P e f)) := by
      simp only [confusableCount, Finset.card_filter]
      exact Finset.sum_comm
    rw [this, Finset.sum_mul]
    calc ∑ f ∈ T, #(𝒞.filter (P e f)) * 2 ^ n ≤ ∑ _f ∈ T, #𝒞 * 2 ^ k :=
          Finset.sum_le_sum fun f _ => hpair e f
      _ = #T * (#𝒞 * 2 ^ k) := by rw [Finset.sum_const, smul_eq_mul]
  have hsumR : ∀ e, (∑ S ∈ 𝒞, (confusableCount S.hat.toAddSubgroup
      (Symp.dual S.hat).toAddSubgroup T e : ℝ)) ≤ #T * (#𝒞 * 2 ^ k) / 2 ^ n := by
    intro e
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hsum e
  have hpT : ∑ e ∈ T, p e ≤ 1 :=
    hp1 ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hp v
  have hne : 𝒞.Nonempty := by
    rw [← Finset.card_pos, h𝒞]
    exact Nat.pos_of_ne_zero (card_numLogical_ne_zero hk)
  have htot : ∑ S ∈ 𝒞, ∑ e ∈ T, p e * (confusableCount S.hat.toAddSubgroup
      (Symp.dual S.hat).toAddSubgroup T e : ℝ) ≤ ∑ _S ∈ 𝒞, (#T * 2 ^ k / 2 ^ n : ℝ) := by
    rw [Finset.sum_comm, Finset.sum_const, nsmul_eq_mul]
    calc ∑ e ∈ T, ∑ S ∈ 𝒞, p e * (confusableCount S.hat.toAddSubgroup
          (Symp.dual S.hat).toAddSubgroup T e : ℝ)
        = ∑ e ∈ T, p e * ∑ S ∈ 𝒞, (confusableCount S.hat.toAddSubgroup
          (Symp.dual S.hat).toAddSubgroup T e : ℝ) := by simp_rw [Finset.mul_sum]
      _ ≤ ∑ e ∈ T, p e * (#T * (#𝒞 * 2 ^ k) / 2 ^ n) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hsumR e) (hp e)
      _ = (∑ e ∈ T, p e) * (#T * (#𝒞 * 2 ^ k) / 2 ^ n) := by rw [Finset.sum_mul]
      _ ≤ 1 * (#T * (#𝒞 * 2 ^ k) / 2 ^ n) :=
          mul_le_mul_of_nonneg_right hpT (by positivity)
      _ = #𝒞 * (#T * 2 ^ k / 2 ^ n) := by ring
  obtain ⟨S, hS𝒞, hS⟩ := Finset.exists_le_of_sum_le hne htot
  exact ⟨S, (Finset.mem_filter.1 hS𝒞).2, hS⟩

/-- **Random stabilizer codes with maximum-likelihood decoding.** For every probability
distribution `p` of Pauli errors, every set `T` and every `k ≤ n` there is an `[[n, k]]`
stabilizer code for which every maximum-likelihood decoder, for any syndrome map whose fibres
are the cosets of `N̂(S)` (for instance the syndrome of a generating set,
`StabCode.IsGeneratedBy.sympSyndrome_eq_iff`), succeeds with probability at least
`p(T) - |T| 2^k / 2^n`. -/
theorem exists_numLogical_eq_succProb_ge [DecidableEq ι] {k : ℕ} (hk : k ≤ Fintype.card ι)
    {p : Symp ι F2 → ℝ} (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) (T : Finset (Symp ι F2)) :
    ∃ S : StabCode ι, S.numLogical = k ∧
      ∀ {Syn : Type} [Finite Syn] (σ : Symp ι F2 → Syn),
        (∀ u v, σ u = σ v ↔ u - v ∈ (Symp.dual S.hat).toAddSubgroup) →
        ∀ Q : Syn → Symp ι F2, IsMaxLikelihood S.hat.toAddSubgroup σ p Q →
          ∑ e ∈ T, p e - #T * 2 ^ k / 2 ^ Fintype.card ι ≤
            succProb S.hat.toAddSubgroup σ p Q := by
  obtain ⟨S, hSk, hS⟩ := exists_numLogical_eq_sum_confusable_le hk hp hp1 T
  refine ⟨S, hSk, fun σ hσ Q hQ => ?_⟩
  have h1 := sum_sub_le_succProb_typicalDecoder (S := S.hat.toAddSubgroup) hσ hp T
  have h2 := succProb_le_of_isMaxLikelihood hσ S.hat_toAddSubgroup_le hp hQ (typicalDecoder σ T)
  linarith

end StabCode

/-! ### The independent Pauli channel and the hashing bound -/

namespace StabCode

open CosetDecoding IIDProb

variable {ι : Type*} [Fintype ι]

/-- A Pauli class of `n` qubits is a string of `n` single-qubit classes `(x_i, z_i)`:
`I = (0, 0)`, `X = (1, 0)`, `Z = (0, 1)`, `Y = (1, 1)`. -/
def sympEquivPi : Symp ι F2 ≃ (ι → F2 × F2) where
  toFun v i := (v (Sum.inl i), v (Sum.inr i))
  invFun f := Symp.mk (fun i => (f i).1) (fun i => (f i).2)
  left_inv v := by
    funext j
    cases j <;> rfl
  right_inv f := rfl

omit [Fintype ι] in
@[simp] theorem sympEquivPi_apply (v : Symp ι F2) (i : ι) :
    sympEquivPi v i = (v (Sum.inl i), v (Sum.inr i)) :=
  rfl

/-- The independent identically distributed Pauli channel: each qubit undergoes the error
`(x, z)` with probability `q (x, z)`, independently (Gottesman, Definition 1.7; a "Pauli channel"
in the sense of Bennett-DiVincenzo-Smolin-Wootters 1996). -/
noncomputable def iidPauli (q : F2 × F2 → ℝ) (v : Symp ι F2) : ℝ :=
  ∏ i, q (v (Sum.inl i), v (Sum.inr i))

theorem iidPauli_eq (q : F2 × F2 → ℝ) (v : Symp ι F2) :
    iidPauli q v = ∏ i, q (sympEquivPi v i) :=
  rfl

theorem iidPauli_nonneg {q : F2 × F2 → ℝ} (hq : ∀ a, 0 ≤ q a) (v : Symp ι F2) :
    0 ≤ iidPauli q v :=
  Finset.prod_nonneg fun _ _ => hq _

theorem sum_iidPauli [DecidableEq ι] {q : F2 × F2 → ℝ} (hq1 : ∑ a, q a = 1) :
    ∑ v : Symp ι F2, iidPauli q v = 1 := by
  rw [← Equiv.sum_comp sympEquivPi.symm]
  simp only [iidPauli_eq, Equiv.apply_symm_apply]
  rw [sum_prod, hq1, one_pow]

/-- **Finite-length hashing estimate.** For the independent Pauli channel `q` on `n ≥ 1` qubits,
every `k ≤ n` and every `δ > 0`, some `[[n, k]]` stabilizer code fails under
maximum-likelihood decoding with probability at most `Var / (n δ²) + e^{n (H(q) + δ)} 2^k / 2^n`,
where `H(q)` is the entropy of `q` and `Var` the variance of its surprisal. -/
theorem exists_numLogical_eq_succProb_iidPauli [DecidableEq ι] {k : ℕ} (hk : k ≤ Fintype.card ι)
    (hn : 0 < Fintype.card ι) {q : F2 × F2 → ℝ} (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : StabCode ι, S.numLogical = k ∧
      ∀ {Syn : Type} [Finite Syn] (σ : Symp ι F2 → Syn),
        (∀ u v, σ u = σ v ↔ u - v ∈ (Symp.dual S.hat).toAddSubgroup) →
        ∀ Q : Syn → Symp ι F2, IsMaxLikelihood S.hat.toAddSubgroup σ (iidPauli q) Q →
          1 - surprisalVar q / (Fintype.card ι * δ ^ 2) -
              Real.exp (Fintype.card ι * (DiscreteEntropy.H q + δ)) * 2 ^ k / 2 ^ Fintype.card ι ≤
            succProb S.hat.toAddSubgroup σ (iidPauli q) Q := by
  set T : Finset (Symp ι F2) := (typicalSet (ι := ι) q δ).map sympEquivPi.symm.toEmbedding
  have hmem : ∀ v, v ∈ T ↔ sympEquivPi v ∈ typicalSet (ι := ι) q δ := fun v => by
    simp [T, Finset.mem_map_equiv]
  obtain ⟨S, hSk, hS⟩ := exists_numLogical_eq_succProb_ge hk (iidPauli_nonneg hq)
    (sum_iidPauli hq1) T
  refine ⟨S, hSk, fun σ hσ Q hQ => le_trans ?_ (hS σ hσ Q hQ)⟩
  have hcomp : 1 - surprisalVar q / (Fintype.card ι * δ ^ 2) ≤ ∑ e ∈ T, iidPauli q e := by
    refine le_trans (sum_typicalSet_ge hq hq1 hδ hn) (le_of_eq ?_)
    rw [Finset.sum_map]
    simp only [Equiv.coe_toEmbedding, iidPauli_eq, Equiv.apply_symm_apply]
  have hcard : (#T : ℝ) ≤ Real.exp (Fintype.card ι * (DiscreteEntropy.H q + δ)) := by
    rw [Finset.card_map]
    exact card_typicalSet_le hq hq1 δ
  have h2 : (0 : ℝ) ≤ 2 ^ k / 2 ^ Fintype.card ι := by positivity
  have h3 : (#T : ℝ) * 2 ^ k / 2 ^ Fintype.card ι ≤
      Real.exp (Fintype.card ι * (DiscreteEntropy.H q + δ)) * 2 ^ k / 2 ^ Fintype.card ι := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hcard h2
  linarith

/-- `2 ^ k = e^{k log 2}`. -/
theorem two_pow_eq_exp (k : ℕ) : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
  rw [Real.exp_natCast_mul, Real.exp_log two_pos]

/-- The two error terms of a finite-length hashing estimate, `V / (n δ²)` from the atypical errors
and `C e^{-n g}` from the confusable ones, are below any `ε > 0` for large `n`. -/
theorem eventually_div_add_mul_exp_le (V C : ℝ) {δ g ε : ℝ} (hδ : 0 < δ) (hg : 0 < g)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, V / (n * δ ^ 2) + C * Real.exp (-(n * g)) ≤ ε := by
  have hn : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have h1 := (hn.atTop_mul_const (by positivity : 0 < δ ^ 2)).const_div_atTop V
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hn.atTop_mul_const hg)).const_mul C
  have h := h1.add h2
  rw [mul_zero, add_zero] at h
  exact h.eventually (ge_mem_nhds hε)

/-- **The asymptotics of the hashing bound.** If `0 ≤ R` and `R log 2 + H < log 2`, then for some
`δ > 0` and all large `n`, `k = ⌈R n⌉` is at most `n` and the finite-length estimate
`V / (n δ²) + e^{n (H + δ)} 2^k / 2^n` is at most `ε`. -/
theorem exists_hashing_params {R H : ℝ} (V : ℝ) (hR0 : 0 ≤ R) (hH : 0 ≤ H)
    (hR : R * Real.log 2 + H < Real.log 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧ ⌈R * n⌉₊ ≤ n ∧
      1 - ε ≤ 1 - V / (n * δ ^ 2) - Real.exp (n * (H + δ)) * 2 ^ ⌈R * n⌉₊ / 2 ^ n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hR1 : R ≤ 1 := by
    by_contra! h
    nlinarith
  set δ := (Real.log 2 - H - R * Real.log 2) / 2 with hδdef
  have hδ : 0 < δ := by linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (eventually_div_add_mul_exp_le V 2 hδ hδ hε)
  refine ⟨δ, hδ, N + 1, fun n hn => ⟨by omega, Nat.ceil_le.2 ?_, ?_⟩⟩
  · exact mul_le_of_le_one_left (Nat.cast_nonneg n) hR1
  have hk : (⌈R * n⌉₊ : ℝ) ≤ R * n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h : Real.exp (n * (H + δ)) * 2 ^ ⌈R * n⌉₊ / 2 ^ n ≤ 2 * Real.exp (-(n * δ)) := by
    rw [two_pow_eq_exp, two_pow_eq_exp, mul_div_assoc, ← Real.exp_sub, ← Real.exp_add]
    calc Real.exp (n * (H + δ) + (⌈R * n⌉₊ * Real.log 2 - n * Real.log 2))
        ≤ Real.exp (n * (H + δ) + ((R * n + 1) * Real.log 2 - n * Real.log 2)) := by
          gcongr
      _ = 2 * Real.exp (-(n * δ)) := by
          rw [show n * (H + δ) + ((R * n + 1) * Real.log 2 - n * Real.log 2) =
            Real.log 2 + -(n * δ) by rw [hδdef]; ring, Real.exp_add, Real.exp_log two_pos]
  linarith [hN n (by omega)]

/-- **The hashing bound** (Bennett-DiVincenzo-Smolin-Wootters 1996; DiVincenzo-Shor-Smolin 1998;
Wilde, *Quantum Information Theory*, chapter on quantum communication): on the
independent Pauli channel `q`, stabilizer codes achieve every rate `R < 1 - H(q)` (entropy in
bits). Precisely, if `0 ≤ R` and `R log 2 + H(q) < log 2` (entropy in natural units), then for
every `ε > 0` and all sufficiently large `n` there is an `[[n, k]]` stabilizer code with
`k ≥ R n` on which every maximum-likelihood decoder succeeds with probability at least `1 - ε`.

So the quantum capacity of a Pauli channel is at least `1 - H(q)`, the *hashing bound*; for the
depolarizing channel see `StabCode.hashing_bound_depolarizing`. -/
theorem hashing_bound {q : F2 × F2 → ℝ} (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) {R : ℝ}
    (hR0 : 0 ≤ R) (hR : R * Real.log 2 + DiscreteEntropy.H q < Real.log 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ S : StabCode (Fin n), R * n ≤ S.numLogical ∧
      ∀ {Syn : Type} [Finite Syn] (σ : Symp (Fin n) F2 → Syn),
        (∀ u v, σ u = σ v ↔ u - v ∈ (Symp.dual S.hat).toAddSubgroup) →
        ∀ Q : Syn → Symp (Fin n) F2, IsMaxLikelihood S.hat.toAddSubgroup σ (iidPauli q) Q →
          1 - ε ≤ succProb S.hat.toAddSubgroup σ (iidPauli q) Q := by
  have hH : 0 ≤ DiscreteEntropy.H q := entropy_nonneg hq fun a =>
    hq1 ▸ Finset.single_le_sum (fun b _ => hq b) (Finset.mem_univ a)
  obtain ⟨δ, hδ, N, hN⟩ := exists_hashing_params (surprisalVar q) hR0 hH hR hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn0, hkn, hb⟩ := hN n hn
  obtain ⟨S, hSk, hS⟩ := exists_numLogical_eq_succProb_iidPauli (ι := Fin n) (k := ⌈R * n⌉₊)
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) hq hq1 hδ
  simp only [Fintype.card_fin] at hS
  exact ⟨S, by rw [hSk]; exact Nat.le_ceil _, fun σ hσ Q hQ => hb.trans (hS σ hσ Q hQ)⟩

/-- The single-qubit depolarizing distribution: no error with probability `1 - p`, and each of
`X`, `Y`, `Z` with probability `p / 3` (Gottesman, Section 1.2.3). -/
noncomputable def depolarizingDist (p : ℝ) (a : F2 × F2) : ℝ :=
  if a = 0 then 1 - p else p / 3

theorem sum_depolarizingDist (p : ℝ) : ∑ a, depolarizingDist p a = 1 := by
  simp only [depolarizingDist, Fintype.sum_prod_type, F2.sum_eq, Prod.mk_eq_zero,
    show (1 : F2) ≠ 0 from by decide, and_true, and_false, ↓reduceIte]
  ring

theorem depolarizingDist_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : F2 × F2) :
    0 ≤ depolarizingDist p a := by
  unfold depolarizingDist
  split_ifs <;> linarith

/-- The entropy of the depolarizing distribution is `h(p) + p log 3`. -/
theorem entropy_depolarizingDist (p : ℝ) :
    DiscreteEntropy.H (depolarizingDist p) = Real.binEntropy p + p * Real.log 3 := by
  simp only [DiscreteEntropy.H, depolarizingDist, Fintype.sum_prod_type, F2.sum_eq, Prod.mk_eq_zero,
    show (1 : F2) ≠ 0 from by decide, and_true, and_false, ↓reduceIte]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · simp only [Real.negMulLog, Real.log_div hp (by norm_num : (3 : ℝ) ≠ 0)]
    ring

/-- **The hashing bound for the depolarizing channel** (Bennett-DiVincenzo-Smolin-Wootters
1996; Wilde, *Quantum Information Theory*): stabilizer codes achieve every rate
`R < 1 - h(p) - p log₂ 3` on the depolarizing channel with error probability `p`. -/
theorem hashing_bound_depolarizing {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R * Real.log 2 + Real.binEntropy p + p * Real.log 3 < Real.log 2) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ S : StabCode (Fin n), R * n ≤ S.numLogical ∧
      ∀ {Syn : Type} [Finite Syn] (σ : Symp (Fin n) F2 → Syn),
        (∀ u v, σ u = σ v ↔ u - v ∈ (Symp.dual S.hat).toAddSubgroup) →
        ∀ Q : Syn → Symp (Fin n) F2,
          IsMaxLikelihood S.hat.toAddSubgroup σ (iidPauli (depolarizingDist p)) Q →
          1 - ε ≤ succProb S.hat.toAddSubgroup σ (iidPauli (depolarizingDist p)) Q :=
  hashing_bound (depolarizingDist_nonneg hp0 hp1) (sum_depolarizingDist p) hR0
    (by rw [entropy_depolarizingDist]; linarith) hε

/-! ### Achievable rates and the stabilizer capacity -/

/-- A rate `R` is achievable with stabilizer codes on the independent Pauli channel `q`: for every
`ε > 0` and all sufficiently large `n` there is an `[[n, k]]` stabilizer code with `k ≥ R n` on
which every maximum-likelihood decoder succeeds with probability at least `1 - ε`. -/
def IsAchievableRate (q : F2 × F2 → ℝ) (R : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ S : StabCode (Fin n), R * n ≤ S.numLogical ∧
    ∀ {Syn : Type} [Finite Syn] (σ : Symp (Fin n) F2 → Syn),
      (∀ u v, σ u = σ v ↔ u - v ∈ (Symp.dual S.hat).toAddSubgroup) →
      ∀ Q : Syn → Symp (Fin n) F2, IsMaxLikelihood S.hat.toAddSubgroup σ (iidPauli q) Q →
        1 - ε ≤ succProb S.hat.toAddSubgroup σ (iidPauli q) Q

/-- The stabilizer-code quantum capacity of the independent Pauli channel `q` (in qubits per
channel use): the supremum of the nonnegative achievable rates. -/
noncomputable def stabilizerCapacity (q : F2 × F2 → ℝ) : ℝ :=
  sSup {R | 0 ≤ R ∧ IsAchievableRate q R}

/-- An achievable rate is at most one: a code cannot encode more qubits than it has. -/
theorem IsAchievableRate.le_one {q : F2 × F2 → ℝ} {R : ℝ} (h : IsAchievableRate q R) : R ≤ 1 := by
  obtain ⟨N, hN⟩ := h 1 one_pos
  obtain ⟨S, hS, -⟩ := hN (N + 1) (by omega)
  have hk : (S.numLogical : ℝ) ≤ (N + 1 : ℕ) := by
    have : S.numLogical ≤ N + 1 := by
      unfold numLogical
      rw [Fintype.card_fin]
      exact Nat.sub_le _ _
    exact_mod_cast this
  have hpos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  by_contra h1
  push Not at h1
  have : ((N + 1 : ℕ) : ℝ) < R * (N + 1 : ℕ) := by nlinarith
  linarith

/-- **The hashing bound on the capacity**: the stabilizer-code quantum capacity of the
independent Pauli channel `q` is at least `1 - H(q) / log 2 = 1 - H₂(q)`, whenever this is
positive (Bennett-DiVincenzo-Smolin-Wootters 1996; DiVincenzo-Shor-Smolin 1998). -/
theorem one_sub_entropy_div_le_stabilizerCapacity {q : F2 × F2 → ℝ} (hq : ∀ a, 0 ≤ q a)
    (hq1 : ∑ a, q a = 1) (hH : DiscreteEntropy.H q < Real.log 2) :
    1 - DiscreteEntropy.H q / Real.log 2 ≤ stabilizerCapacity q := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hach : ∀ R, 0 ≤ R → R < 1 - DiscreteEntropy.H q / Real.log 2 → IsAchievableRate q R := by
    intro R hR0 hR ε hε
    refine hashing_bound hq hq1 hR0 ?_ hε
    have h1 : R + DiscreteEntropy.H q / Real.log 2 < 1 := by linarith
    have h2 : (R + DiscreteEntropy.H q / Real.log 2) * Real.log 2 = R * Real.log 2
        + DiscreteEntropy.H q := by
      field_simp
    nlinarith
  have hbdd : BddAbove {R | 0 ≤ R ∧ IsAchievableRate q R} :=
    ⟨1, fun R hR => hR.2.le_one⟩
  have h0 : (0 : ℝ) < 1 - DiscreteEntropy.H q / Real.log 2 := by
    rw [sub_pos, div_lt_one hlog2]
    exact hH
  refine le_of_forall_lt_imp_le_of_dense fun R hR => ?_
  rcases le_or_gt 0 R with hR0 | hR0
  · exact le_csSup hbdd ⟨hR0, hach R hR0 hR⟩
  · exact hR0.le.trans (le_csSup hbdd ⟨le_rfl, hach 0 le_rfl h0⟩)

/-- The hashing bound on the capacity of the depolarizing channel:
`Q ≥ 1 - h₂(p) - p log₂ 3`. -/
theorem hashing_le_stabilizerCapacity_depolarizing {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hH : Real.binEntropy p + p * Real.log 3 < Real.log 2) :
    1 - (Real.binEntropy p + p * Real.log 3) / Real.log 2 ≤
      stabilizerCapacity (depolarizingDist p) := by
  have := one_sub_entropy_div_le_stabilizerCapacity (depolarizingDist_nonneg hp0 hp1)
    (sum_depolarizingDist p) (by rwa [entropy_depolarizingDist])
  rwa [entropy_depolarizingDist] at this

end StabCode
