/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Rains.General

/-!
# Transporting a shadow certificate to shorter lengths, for every length

`QCode.not_distGE_of_lift` transports a certificate of the shadow linear program from length `N`
to the lengths `N − 5, …, N`, and checks the transported certificates by `decide`. Here the
transport is proved once for every `m`:

* `QCode.RainsGeneral.shadowLPWeight_lift`: the weights of the transported certificate at length
  `n` are `∑_k C(m, k)` times the weights of the original one at length `n + m`, at `l + k`.
* `QCode.not_distGE_of_lift_le`: a certificate at length `N` excludes every code of length
  `1 ≤ n ≤ N`.

The proof is the identity of generating functions behind the transport: adding `m` qubits in
`|0⟩` multiplies the Krawtchouk generating function by `(2 + 2X)^m` for the bound part and by
`(4X)^m` for the shadow part.
-/

open Finset Polynomial Module

namespace QCode

namespace RainsGeneral

/-- The generating polynomial of the Krawtchouk polynomials `K_j(z)`, `j ≤ n`. -/
noncomputable def kgen (n z : ℕ) : ℤ[X] := (1 + C (3 : ℤ) * X) ^ (n - z) * (1 - X) ^ z

theorem krawtchouk_eq_kgen (n j z : ℕ) : krawtchouk 3 n j z = (kgen n z).coeff j := by
  rw [krawtchouk_eq_coeff, kgen]; norm_num

theorem coeff_kgen_eq_zero {n z j : ℕ} (hz : z ≤ n) (hj : n < j) : (kgen n z).coeff j = 0 := by
  refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hj)
  refine (natDegree_mul_le).trans ?_
  have h1 : ((1 + C (3 : ℤ) * X) ^ (n - z)).natDegree ≤ (n - z) * 1 :=
    natDegree_pow_le_of_le _ (by compute_degree!)
  have h2 : ((1 - X : ℤ[X]) ^ z).natDegree ≤ z * 1 := natDegree_pow_le_of_le _ (by compute_degree!)
  omega

/-- The bound part: `∑_k C(m,k) kgen (n+m) (l+k) = kgen n l · (2 + 2X)^m`. -/
theorem sum_choose_kgen (n m l : ℕ) (hl : l ≤ n) :
    ∑ k ∈ range (m + 1), (m.choose k : ℤ[X]) * kgen (n + m) (l + k) =
      kgen n l * (2 + C (2 : ℤ) * X) ^ m := by
  have h : (2 + C (2 : ℤ) * X) = (1 - X) + (1 + C (3 : ℤ) * X) := by
    rw [show (2 : ℤ[X]) = C 2 from rfl, show (C 2 : ℤ[X]) = C 3 - 1 + 0 + 0 by
      rw [← C_1, ← C_sub]; norm_num]
    simp only [map_ofNat]; ring
  rw [h, add_pow, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [kgen, kgen, show n + m - (l + k) = (n - l) + (m - k) by omega, pow_add, pow_add]
  ring

/-- The shadow part: `∑_k C(m,k) (-1)^k kgen (n+m) (l+k) = kgen n l · (4X)^m`. -/
theorem sum_choose_neg_kgen (n m l : ℕ) (hl : l ≤ n) :
    ∑ k ∈ range (m + 1), ((m.choose k : ℤ[X]) * (-1) ^ k) * kgen (n + m) (l + k) =
      kgen n l * (C (4 : ℤ) * X) ^ m := by
  have h : (C (4 : ℤ) * X) = (-1) * (1 - X) + (1 + C (3 : ℤ) * X) := by
    rw [show (C 4 : ℤ[X]) = C 3 + 1 by rw [← C_1, ← C_add]; norm_num]; ring
  rw [h, add_pow, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [kgen, kgen, show n + m - (l + k) = (n - l) + (m - k) by omega, pow_add, pow_add, mul_pow]
  ring

/-- Pairing a weight with the coefficients of `P · X^k`. -/
theorem sum_coeff_mul_X_pow (w : ℕ → ℤ) {P : ℤ[X]} {n m k : ℕ} (hk : k ≤ m)
    (hP : ∀ j, n < j → P.coeff j = 0) :
    ∑ j ∈ range (n + m + 1), w j * (P * X ^ k).coeff j =
      ∑ j ∈ range (n + 1), w (j + k) * P.coeff j := by
  have h1 : ∀ j, (P * X ^ k).coeff j = if k ≤ j then P.coeff (j - k) else 0 := fun j =>
    coeff_mul_X_pow' P k j
  simp only [h1, mul_ite, mul_zero]
  rw [← sum_filter, show (range (n + m + 1)).filter (k ≤ ·) = Ico k (n + m + 1) by
    ext j; simp [mem_Ico, and_comm], sum_Ico_eq_sum_range]
  refine (sum_subset (fun j hj => mem_range.2 (by have := mem_range.1 hj; omega))
    fun j hj hj' => ?_).symm.trans (sum_congr rfl fun j _ => ?_)
  · rw [show k + j - k = j by omega, hP j (by simpa using hj'), mul_zero]
  · rw [show k + j - k = j by omega, add_comm k j]

/-- Pairing a weight with the first `N + 1` coefficients of a polynomial. -/
def pair (N : ℕ) (w : ℕ → ℤ) (P : ℤ[X]) : ℤ := ∑ j ∈ range (N + 1), w j * P.coeff j

theorem pair_sum {ι : Type*} (N : ℕ) (w : ℕ → ℤ) (s : Finset ι) (P : ι → ℤ[X]) :
    pair N w (∑ i ∈ s, P i) = ∑ i ∈ s, pair N w (P i) := by
  simp only [pair, finsetSum_coeff, mul_sum]; exact sum_comm

theorem pair_C_mul (N : ℕ) (w : ℕ → ℤ) (c : ℤ) (P : ℤ[X]) :
    pair N w (C c * P) = c * pair N w P := by
  simp only [pair, coeff_C_mul, mul_sum]; exact sum_congr rfl fun _ _ => by ring

/-- The weight of the shadow program through the generating polynomials. -/
theorem shadowLPWeight_eq_pair (n r : ℕ) (wB wS : ℕ → ℤ) {i : ℕ} (hi : i ≤ n) :
    StabCode.shadowLPWeight n r wB wS i =
      pair n wB (kgen n i) - 2 ^ r * wB i - (-1) ^ i * pair n wS (kgen n i) := by
  have hd : ∑ x ∈ range (n + 1), wB x * (if i = x then (2 : ℤ) ^ r else 0) = 2 ^ r * wB i := by
    rw [sum_congr rfl fun x _ => by rw [mul_ite, mul_zero], sum_ite_eq,
      ite_eq_left (mem_range.2 (Nat.lt_succ_of_le hi))]
    ring
  simp only [StabCode.shadowLPWeight, pair, krawtchouk_eq_kgen, mul_sub, sum_sub_distrib]
  rw [hd, mul_sum]
  congr 1
  exact sum_congr rfl fun x _ => by ring

theorem expand_two_add (m : ℕ) : (2 + C (2 : ℤ) * X) ^ m =
    ∑ k ∈ range (m + 1), C (2 ^ m * (m.choose k : ℤ)) * X ^ k := by
  rw [show (2 + C (2 : ℤ) * X) = C 2 * (X + 1) by rw [show (2 : ℤ[X]) = C 2 from rfl]; ring,
    mul_pow, add_pow, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, ← C_pow, C_mul, ← Polynomial.C_eq_natCast]; ring

/-- **The transported certificate.** At length `n` (with `l ≤ n`), the weights of the
transported certificate are `∑_k C(m, k)` times those of the original one at length `n + m`. -/
theorem shadowLPWeight_lift (n m r : ℕ) (wB wS : ℕ → ℤ) {l : ℕ} (hl : l ≤ n) :
    StabCode.shadowLPWeight n r (liftB m wB) (liftS m wS) l =
      ∑ k ∈ range (m + 1), (m.choose k : ℤ) *
        StabCode.shadowLPWeight (n + m) (r + m) wB wS (l + k) := by
  have hz : ∀ j, n < j → (kgen n l).coeff j = 0 := fun j hj => coeff_kgen_eq_zero hl hj
  -- the bound part
  have hB : ∑ k ∈ range (m + 1), (m.choose k : ℤ) * pair (n + m) wB (kgen (n + m) (l + k)) =
      pair n (liftB m wB) (kgen n l) := by
    have e := congrArg (pair (n + m) wB) (sum_choose_kgen n m l hl)
    rw [pair_sum] at e
    simp only [← C_eq_natCast, pair_C_mul] at e
    rw [e, expand_two_add, mul_sum, pair_sum]
    have h1 : ∀ k ∈ range (m + 1), pair (n + m) wB (kgen n l * (C (2 ^ m * (m.choose k : ℤ)) *
        X ^ k)) = 2 ^ m * (m.choose k : ℤ) * ∑ j ∈ range (n + 1), wB (j + k) * (kgen n l).coeff j :=
      fun k hk => by
        rw [mul_left_comm, pair_C_mul, pair,
          sum_coeff_mul_X_pow wB (Nat.lt_succ_iff.1 (mem_range.1 hk)) hz]
    rw [sum_congr rfl h1]
    simp only [pair, liftB, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  -- the shadow part
  have hS : ∑ k ∈ range (m + 1), (m.choose k : ℤ) * ((-1) ^ (l + k) *
      pair (n + m) wS (kgen (n + m) (l + k))) = (-1) ^ l * pair n (liftS m wS) (kgen n l) := by
    have e := congrArg (pair (n + m) wS) (sum_choose_neg_kgen n m l hl)
    rw [pair_sum] at e
    simp only [← C_eq_natCast, ← C_neg, ← C_1, ← C_pow, ← C_mul, pair_C_mul] at e
    rw [mul_pow, ← C_pow, mul_left_comm, pair_C_mul, pair,
      sum_coeff_mul_X_pow wS le_rfl hz] at e
    have e' : (-1) ^ l * pair n (liftS m wS) (kgen n l) = (-1) ^ l * (4 ^ m *
        ∑ j ∈ range (n + 1), wS (j + m) * (kgen n l).coeff j) := by
      simp only [pair, liftS, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [e', ← e, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [pow_add]; ring
  -- the diagonal part
  have hD : ∑ k ∈ range (m + 1), (m.choose k : ℤ) * (2 ^ (r + m) * wB (l + k)) =
      2 ^ r * liftB m wB l := by
    simp only [liftB]
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [shadowLPWeight_eq_pair n r _ _ hl,
    sum_congr rfl fun k hk => by
      rw [shadowLPWeight_eq_pair (n + m) (r + m) wB wS
        (by have := Nat.lt_succ_iff.1 (mem_range.1 hk); omega)]]
  simp only [mul_sub, sum_sub_distrib]
  rw [hB, hD, hS]

end RainsGeneral

open RainsGeneral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

/-- **A certificate of the shadow linear program at length `N` excludes every code of length
`1 ≤ n ≤ N`.** The certificate is transported to length `n` (`liftB`, `liftS`), and its
conditions are proved for every `n` by `shadowLPWeight_lift`. -/
theorem not_distGE_of_lift_le {N d : ℕ} (wB wS : ℕ → ℤ)
    (hB : ∀ j ∈ range (N + 1), d ≤ j → wB j ≤ 0) (hS : ∀ j ∈ range (N + 1), 0 ≤ wS j)
    (h0 : 0 < StabCode.shadowLPWeight N (N - 1) wB wS 0)
    (hpos : ∀ i ∈ range (N + 1), 0 < i → 0 ≤ StabCode.shadowLPWeight N (N - 1) wB wS i)
    (hn : Fintype.card ι ≤ N) (hn1 : 0 < Fintype.card ι) (hK : 2 ≤ finrank ℂ Q) :
    ¬ DistGE (X := fun _ : ι => F2) Q d := by
  set n := Fintype.card ι
  set m := N - n
  have hN : n + m = N := by omega
  have hr : n - 1 + m = N - 1 := by omega
  have hw : ∀ l, l ≤ n → StabCode.shadowLPWeight n (n - 1) (liftB m wB) (liftS m wS) l =
      ∑ k ∈ range (m + 1), (m.choose k : ℤ) * StabCode.shadowLPWeight N (N - 1) wB wS (l + k) :=
    fun l hl => by rw [shadowLPWeight_lift n m (n - 1) wB wS hl, hN, hr]
  have hterm : ∀ l k, l ≤ n → k ∈ range (m + 1) → 0 < l + k →
      0 ≤ (m.choose k : ℤ) * StabCode.shadowLPWeight N (N - 1) wB wS (l + k) := fun l k hl hk h =>
    mul_nonneg (by positivity) (hpos _ (mem_range.2 (by have := mem_range.1 hk; omega)) h)
  refine Q.not_distGE_of_shadowLP_le (r := n - 1) (by omega)
    (by rw [show n - (n - 1) = 1 by omega]; simpa using hK) (liftB m wB) (liftS m wS)
    (fun j hj hjd => ?_)
    (fun j hj => ?_) ?_ (fun i hi hi0 => ?_)
  · simp only [liftB]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (sum_nonpos fun k hk => ?_)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (hB _ (mem_range.2 (by have := mem_range.1 hk; have := mem_range.1 hj; omega)) (by omega))
  · simp only [liftS]
    exact mul_nonneg (by positivity) (hS _ (mem_range.2 (by have := mem_range.1 hj; omega)))
  · rw [hw 0 (Nat.zero_le _), sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul,
      zero_add]
    exact add_pos_of_nonneg_of_pos (sum_nonneg fun k hk =>
      hterm 0 (k + 1) (Nat.zero_le _) (mem_range.2 (by have := mem_range.1 hk; omega))
        (by omega)) h0
  · rw [hw i (Nat.lt_succ_iff.1 (mem_range.1 hi))]
    exact sum_nonneg fun k hk => hterm i k (Nat.lt_succ_iff.1 (mem_range.1 hi)) hk (by omega)

end QCode
