/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Enumerators.Singleton
import FTQCLean.Quantum.Code.Enumerators.WeightEnumerator
import FTQCLean.Stabilizer.Bounds.QuantumMDSPure

/-!
# Qubit codes that saturate the quantum Singleton bound

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
L5612–5619 (Section 7.2), states after the quantum Singleton bound `n - k ≥ 2(d - 1)` that the
five-qubit code and the `[[n, n - 2, 2]]` codes (`n` even) saturate it, and that qubit codes with
more encoded qubits or larger distance cannot. The book gives no proof. We prove it, for every
qubit code of dimension at least two, stabilizer or not, from the quantum MacWilliams identity
(Theorem 7.8) and the shadow inequalities (Theorem 7.9 (a)), following E. M. Rains,
*Nonbinary quantum codes*, IEEE Trans. Inf. Theory 45 (1999) 1827, arXiv:quant-ph/9703048,
Theorem 2 and the remark after it, and the shadow inequalities of Rains, *Quantum shadow
enumerators*, IEEE Trans. Inf. Theory 45 (1999) 2361, arXiv:quant-ph/9611001.

Write `K = 2^k` for the dimension of the code, `δ = d - 1` and `A_j`, `B_j` for the
Shor–Laflamme enumerators. Saturation is `K 4^δ = 2^n`.

1. The binomial moments of the MacWilliams identity
   (`QCode.weightCoeff_binomialMoment`):
   `2^n K ∑_j A_j C(n - j, s) = 4^{n-s} ∑_{j ≤ s} B_j C(n - j, s - j)`.
2. At `s = δ`, with `A_j = B_j` for `j ≤ δ` and `2δ < n` (which holds for `K ≥ 2`), saturation
   leaves `∑_j A_j (C(n - j, δ) - [j ≤ δ] C(n - j, δ - j)) = 0`, a sum of nonnegative terms that
   are positive for `1 ≤ j ≤ n - δ`: the code is pure up to weight `n - δ`
   (`QCode.weightCoeff_eq_zero_of_mds`).
3. At `s = δ - 1` and `s = δ - 2` the moments determine `A_{n-δ+1} = 3 C(n, δ - 1)` and
   `A_{n-δ+2} = 3 (3 - (n - δ)) C(n, δ - 2)`, so `n - δ ≤ 3`; with `n ≥ 2δ + 1` this leaves
   `δ = 2`, `n = 5`, `K = 2`, the parameters of the five-qubit code
   (`QCode.eq_five_of_mds`).
4. For `δ = 1` the enumerator is `1 + 3 y^n`, and the shadow coefficient
   `Sh_0 = K 2^{-n} (1 + 3 (-1)^n)` is negative for odd `n` (`QCode.even_card_of_mds_two`).

**Book erratum:** the claim fails for `k = 0`, witnessed by the `[[6, 0, 4]]` hexacode state
(`HexacodeState.saturates`); see `QCode.mds_classification` and
`QCode.mds_classification_finrank_one`.

## Main statements

* `QCode.mds_classification`: a qubit code of dimension at least `2` and distance at least
  `δ + 1` with `K 4^δ = 2^n` has `δ = 0`, or `δ = 1` and `n` even, or `δ = 2`, `n = 5` and
  `K = 2`.
* `QCode.mds_classification_finrank_one`: a state (`K = 1`) of pure distance `δ + 1` on
  `n = 2δ` qubits has `δ ∈ {0, 1, 3}`.
-/

open Finset Module Polynomial

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

/-- **The binomial moments of the quantum MacWilliams identity** (the coefficient of `u^s` in
Gottesman's Theorem 7.8 at `x = u + 1`, `y = 1`):
`2^n K ∑_j A_j C(n - j, s) = 4^{n-s} ∑_{j ≤ s} B_j C(n - j, s - j)`. -/
theorem weightCoeff_binomialMoment (s : ℕ) (hs : s ≤ Fintype.card ι) :
    (2 : ℝ) ^ Fintype.card ι * (finrank ℂ Q : ℝ) *
        ∑ j ∈ range (Fintype.card ι + 1),
          Q.weightCoeff j * ((Fintype.card ι - j).choose s : ℝ) =
      4 ^ (Fintype.card ι - s) *
        ∑ j ∈ range (s + 1),
          Q.dualWeightCoeff j * ((Fintype.card ι - j).choose (s - j) : ℝ) := by
  set n := Fintype.card ι with hn
  set c : ℝ := (2 : ℝ) ^ n * (finrank ℂ Q : ℝ)
  let P : ℝ[X] := ∑ j ∈ range (n + 1), C (c * Q.weightCoeff j) * (X + C 1) ^ (n - j)
  let R : ℝ[X] := ∑ j ∈ range (n + 1),
    C (Q.dualWeightCoeff j) * ((X + C 4) ^ (n - j) * X ^ j)
  have hPR : P = R := by
    refine Polynomial.funext fun u => ?_
    have h := Q.macWilliams_dual_enumerator (u + 1) 1
    rw [weightEnumerator, dualWeightEnumerator, mul_sum] at h
    simp only [P, R, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_X]
    rw [← hn] at h
    refine ((sum_congr rfl fun j _ => ?_).trans h).trans (sum_congr rfl fun j _ => ?_)
    · simp only [c, one_pow, mul_one]; ring
    · ring_nf
  have hc := congrArg (fun p => p.coeff s) hPR
  simp only [P, R, finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow, one_pow, one_mul,
    ← mul_assoc, coeff_mul_X_pow'] at hc
  rw [mul_sum]
  refine (sum_congr rfl fun j _ => by ring).trans (hc.trans ?_)
  rw [mul_sum, ← sum_range_add_sum_Ico _ (show s + 1 ≤ n + 1 by omega)]
  rw [sum_eq_zero (s := Ico (s + 1) (n + 1)), add_zero]
  · refine sum_congr rfl fun j hj => ?_
    have hj : j ≤ s := Nat.lt_succ_iff.1 (mem_range.1 hj)
    simp only [hj, ↓reduceIte, show n - j - (s - j) = n - s by omega]
    ring
  · intro j hj
    have : ¬ j ≤ s := by have := (mem_Ico.1 hj).1; omega
    simp [this]

omit [DecidableEq ι] in
/-- Saturation `K 4^δ = 2^n` of the quantum Singleton bound gives `2^n K = 4^{n-δ}`. -/
theorem two_pow_mul_finrank_of_mds {δ : ℕ} (hδ : δ ≤ Fintype.card ι)
    (hmds : finrank ℂ Q * 2 ^ (2 * δ) = 2 ^ Fintype.card ι) :
    (2 : ℝ) ^ Fintype.card ι * (finrank ℂ Q : ℝ) = 4 ^ (Fintype.card ι - δ) := by
  have h : ((finrank ℂ Q : ℕ) : ℝ) * 2 ^ (2 * δ) = 2 ^ Fintype.card ι := by exact_mod_cast hmds
  refine mul_right_cancel₀ (pow_ne_zero δ (four_ne_zero : (4 : ℝ) ≠ 0)) ?_
  calc (2 : ℝ) ^ Fintype.card ι * (finrank ℂ Q : ℝ) * 4 ^ δ
      = 2 ^ Fintype.card ι * ((finrank ℂ Q : ℝ) * 2 ^ (2 * δ)) := by
        rw [pow_mul]; norm_num; ring
    _ = 4 ^ (Fintype.card ι - δ) * 4 ^ δ := by
        rw [h, ← pow_add (4 : ℝ), Nat.sub_add_cancel hδ, show (4 : ℝ) = 2 ^ 2 by norm_num,
          ← pow_mul, ← pow_add]
        ring

/-- **The moments below the distance of a saturating code**: if `K 4^δ = 2^n` and `B_j = 0` for
`0 < j ≤ s ≤ δ`, then `∑_j A_j C(n - j, s) = 4^{δ-s} C(n, s)`. -/
theorem sum_weightCoeff_mul_choose_of_mds {δ s : ℕ} (hQ : Q ≠ ⊥) (hsδ : s ≤ δ)
    (hδ : δ ≤ Fintype.card ι) (hmds : finrank ℂ Q * 2 ^ (2 * δ) = 2 ^ Fintype.card ι)
    (hB : ∀ j, 0 < j → j ≤ s → Q.dualWeightCoeff j = 0) :
    ∑ j ∈ range (Fintype.card ι + 1), Q.weightCoeff j * ((Fintype.card ι - j).choose s : ℝ) =
      4 ^ (δ - s) * ((Fintype.card ι).choose s : ℝ) := by
  have h := Q.weightCoeff_binomialMoment s (hsδ.trans hδ)
  rw [sum_eq_single 0 (fun j hj hj0 => by
      rw [hB j (Nat.pos_of_ne_zero hj0) (Nat.lt_succ_iff.1 (mem_range.1 hj)), zero_mul])
      (fun h0 => absurd (mem_range.2 (Nat.succ_pos s)) h0),
    Q.dualWeightCoeff_zero hQ, one_mul, Nat.sub_zero, Nat.sub_zero,
    two_pow_mul_finrank_of_mds Q hδ hmds,
    show Fintype.card ι - s = (Fintype.card ι - δ) + (δ - s) by omega, pow_add, mul_assoc] at h
  exact mul_left_cancel₀ (by positivity) h

/-- **A saturating code of dimension at least two is pure up to weight `n - δ`** (Rains,
arXiv:quant-ph/9703048, Theorem 2, for qubits; Gottesman L5612–5619): if `K ≥ 2`, the
distance is at least `δ + 1` and `K 4^δ = 2^n`, then `A_j = 0` for `0 < j ≤ n - δ`. -/
theorem weightCoeff_eq_zero_of_mds {δ : ℕ} (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => F2) Q (δ + 1))
    (hmds : finrank ℂ Q * 2 ^ (2 * δ) = 2 ^ Fintype.card ι) {j : ℕ} (hj0 : 0 < j)
    (hj : j + δ ≤ Fintype.card ι) : Q.weightCoeff j = 0 := by
  have hn2 : 2 * δ + 1 ≤ Fintype.card ι := two_mul_add_one_le_card_of_distGE hK hd
  set n := Fintype.card ι with hn
  have h := Q.weightCoeff_binomialMoment δ (by omega)
  rw [two_pow_mul_finrank_of_mds Q (by omega) hmds] at h
  have h' := mul_left_cancel₀ (by positivity) h
  have hBA : ∑ i ∈ range (δ + 1), Q.dualWeightCoeff i * ((n - i).choose (δ - i) : ℝ) =
      ∑ i ∈ range (n + 1),
        Q.weightCoeff i * (if i ≤ δ then ((n - i).choose (δ - i) : ℝ) else 0) := by
    simp only [mul_ite, mul_zero]
    rw [← sum_filter, show {i ∈ range (n + 1) | i ≤ δ} = range (δ + 1) by
      ext i; simp only [mem_filter, mem_range]; omega]
    exact sum_congr rfl fun i hi => by rw [hd.weightCoeff_eq (mem_range.1 hi)]
  set c : ℕ → ℝ := fun i =>
    ((n - i).choose δ : ℝ) - if i ≤ δ then ((n - i).choose (δ - i) : ℝ) else 0 with hc
  have hc0 : ∀ i, 0 ≤ c i := by
    intro i
    simp only [hc]
    split_ifs with hi
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp
      · exact sub_nonneg.2 (by exact_mod_cast
          (QuantumMDSPure.choose_lt_choose (m := n - i) (by omega) (by omega)).le)
    · simp
  have hcpos : 0 < c j := by
    simp only [hc]
    split_ifs with hjδ
    · exact sub_pos.2 (by exact_mod_cast
        QuantumMDSPure.choose_lt_choose (m := n - j) (by omega) (by omega))
    · rw [sub_zero]
      exact_mod_cast Nat.choose_pos (by omega)
  have hsum : ∑ i ∈ range (n + 1), Q.weightCoeff i * c i = 0 := by
    simp only [hc, mul_sub, sum_sub_distrib]
    rw [h', hBA, sub_self]
  have := (sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (Q.weightCoeff_nonneg i) (hc0 i)).1 hsum j (mem_range.2 (by omega))
  exact (mul_eq_zero.1 this).resolve_right hcpos.ne'

/-- **A saturating code of dimension at least two is pure** (Rains, arXiv:quant-ph/9703048,
Theorem 2, for qubits; Gottesman L5612–5619). -/
theorem isPure_of_mds {δ : ℕ} (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => F2) Q (δ + 1))
    (hmds : finrank ℂ Q * 2 ^ (2 * δ) = 2 ^ Fintype.card ι) : Q.IsPure (δ + 1) := by
  have hn2 : 2 * δ + 1 ≤ Fintype.card ι := two_mul_add_one_le_card_of_distGE hK hd
  intro j hj0 hj
  have hA := Q.weightCoeff_eq_zero_of_mds hK hd hmds hj0 (by omega)
  exact ⟨hA, (hd.weightCoeff_eq hj).symm.trans hA⟩

/-- The moment sums of a code that is pure up to weight `m`, on `m + e + 2` qubits, at
`s ≥ e`: only `A_0`, `A_{m+1}` and `A_{m+2}` contribute. -/
theorem sum_eq_three_terms {m e s : ℕ} {a : ℕ → ℝ}
    (hz : ∀ j, 0 < j → j ≤ m → a j = 0) (hs : e ≤ s) :
    ∑ j ∈ range (m + e + 2 + 1), a j * ((m + e + 2 - j).choose s : ℝ) =
      a 0 * ((m + e + 2).choose s : ℝ) + a (m + 1) * ((e + 1).choose s : ℝ) +
        a (m + 2) * (e.choose s : ℝ) := by
  rw [← sum_subset (s₁ := {0, m + 1, m + 2})]
  · rw [sum_insert (by simp), sum_pair (by omega), Nat.sub_zero,
      show m + e + 2 - (m + 1) = e + 1 by omega, show m + e + 2 - (m + 2) = e by omega]
    ring
  · intro j hj
    simp only [mem_insert, mem_singleton] at hj
    simp only [mem_range]
    omega
  · intro j hjr hj
    simp only [mem_insert, mem_singleton, not_or] at hj
    simp only [mem_range] at hjr
    rcases Nat.lt_or_ge m j with h | h
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    · rw [hz j (by omega) h, zero_mul]

/-- **The two moments below the distance bound the length**: if `A_0 = 1`, `A_j ≥ 0`,
`A_j = 0` for `0 < j ≤ m`, and the moments at `s = δ - 1` and `s = δ - 2` (`δ = e + 2`) of a
length `n = m + δ` are those of a saturating code, then `A_{m+1} = 3 C(n, δ - 1)`,
`A_{m+2} = (9 - 3m) C(n, δ - 2)`, and `m ≤ 3`. -/
private theorem le_three_of_moments {m e : ℕ} {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (h0 : a 0 = 1)
    (hz : ∀ j, 0 < j → j ≤ m → a j = 0)
    (h1 : ∑ j ∈ range (m + e + 2 + 1), a j * ((m + e + 2 - j).choose (e + 1) : ℝ) =
      4 * ((m + e + 2).choose (e + 1) : ℝ))
    (h2 : ∑ j ∈ range (m + e + 2 + 1), a j * ((m + e + 2 - j).choose e : ℝ) =
      16 * ((m + e + 2).choose e : ℝ)) :
    a (m + 1) = 3 * ((m + e + 2).choose (e + 1) : ℝ) ∧
      a (m + 2) = (9 - 3 * m) * ((m + e + 2).choose e : ℝ) ∧ m ≤ 3 := by
  rw [sum_eq_three_terms hz (Nat.le_succ e)] at h1
  rw [sum_eq_three_terms hz le_rfl] at h2
  simp only [Nat.choose_self, Nat.choose_succ_self, Nat.choose_succ_self_right, h0,
    Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, one_mul, mul_one] at h1 h2
  have hrel : ((m + e + 2).choose (e + 1) : ℝ) * (e + 1) = (m + e + 2).choose e * (m + 2) := by
    have := Nat.choose_succ_right_eq (m + e + 2) e
    rw [show m + e + 2 - e = m + 2 by omega] at this
    exact_mod_cast this
  have hpos : (0 : ℝ) < (m + e + 2).choose e := by exact_mod_cast Nat.choose_pos (by omega)
  have hA1 : a (m + 1) = 3 * ((m + e + 2).choose (e + 1) : ℝ) := by linarith
  have hA2 : a (m + 2) = (9 - 3 * m) * ((m + e + 2).choose e : ℝ) := by
    push_cast at h2
    linear_combination h2 - (e + 1 : ℝ) * hA1 - 3 * hrel
  refine ⟨hA1, hA2, ?_⟩
  have h := ha (m + 2)
  rw [hA2] at h
  have : (m : ℝ) ≤ 3 := by nlinarith
  exact_mod_cast this

/-- **No saturating qubit code of distance at least three other than the five-qubit code**
(Gottesman L5616–5617; Rains, arXiv:quant-ph/9703048, remark after Theorem 2): a qubit code of
dimension `K ≥ 2` and distance at least `δ + 1 ≥ 3` with `K 4^δ = 2^n` has `δ = 2`, `n = 5`,
`K = 2`. -/
theorem eq_five_of_mds {δ : ℕ} (hK : 2 ≤ finrank ℂ Q) (hδ : 2 ≤ δ)
    (hd : DistGE (X := fun _ : ι => F2) Q (δ + 1))
    (hmds : finrank ℂ Q * 2 ^ (2 * δ) = 2 ^ Fintype.card ι) :
    δ = 2 ∧ Fintype.card ι = 5 ∧ finrank ℂ Q = 2 := by
  have hQ : Q ≠ ⊥ := (finrank_pos_iff Q).1 (by omega)
  have hn2 : 2 * δ + 1 ≤ Fintype.card ι := two_mul_add_one_le_card_of_distGE hK hd
  have hp := Q.isPure_of_mds hK hd hmds
  obtain ⟨e, rfl⟩ : ∃ e, δ = e + 2 := ⟨δ - 2, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + e + 2 := ⟨Fintype.card ι - (e + 2), by omega⟩
  have hB : ∀ s, s ≤ e + 2 → ∀ j, 0 < j → j ≤ s → Q.dualWeightCoeff j = 0 :=
    fun s hs j hj0 hj => (hp j hj0 (by omega)).2
  have h1 := Q.sum_weightCoeff_mul_choose_of_mds hQ (s := e + 1) (by omega) (by omega) hmds
    (hB _ (by omega))
  have h2 := Q.sum_weightCoeff_mul_choose_of_mds hQ (s := e) (by omega) (by omega) hmds
    (hB _ (by omega))
  rw [hm, show e + 2 - (e + 1) = 1 by omega, pow_one] at h1
  rw [hm, show e + 2 - e = 2 by omega] at h2
  norm_num at h2
  obtain ⟨-, -, hm3⟩ := le_three_of_moments Q.weightCoeff_nonneg (Q.weightCoeff_zero hQ)
    (fun j hj0 hj => Q.weightCoeff_eq_zero_of_mds hK hd hmds hj0 (by omega)) h1 h2
  have he : e = 0 := by omega
  subst he
  have hm' : m = 3 := by omega
  subst hm'
  rw [hm] at hmds
  norm_num at hmds
  omega

/-- **A saturating qubit code of distance at least two has even length** (Gottesman L5615,
there for stabilizer codes; Rains, arXiv:quant-ph/9703048, remark after
Theorem 2, "over a binary alphabet, `n` must be even"): a qubit code of dimension `K ≥ 2` and
distance at least `2` with `4K = 2^n` has `A(x, y) = x^n + 3 y^n`, and its shadow coefficient
`Sh_0 = K 2^{-n} (1 + 3 (-1)^n)` is nonnegative (Theorem 7.9 (a)) only for even `n`. -/
theorem even_card_of_mds_two (hK : 2 ≤ finrank ℂ Q) (hd : DistGE (X := fun _ : ι => F2) Q 2)
    (hmds : finrank ℂ Q * 4 = 2 ^ Fintype.card ι) : Even (Fintype.card ι) := by
  have hQ : Q ≠ ⊥ := (finrank_pos_iff Q).1 (by omega)
  have hmds' : finrank ℂ Q * 2 ^ (2 * 1) = 2 ^ Fintype.card ι := by simpa using hmds
  have hn2 : 2 * 1 + 1 ≤ Fintype.card ι := two_mul_add_one_le_card_of_distGE hK hd
  have hz : ∀ j, 0 < j → j < Fintype.card ι → Q.weightCoeff j = 0 :=
    fun j hj0 hj => Q.weightCoeff_eq_zero_of_mds hK hd hmds' hj0 (by omega)
  have hsplit : ∀ f : ℕ → ℝ, (∀ j, 0 < j → j < Fintype.card ι → f j = 0) →
      ∑ j ∈ range (Fintype.card ι + 1), f j = f 0 + f (Fintype.card ι) := by
    intro f hf
    rw [sum_range_succ, sum_eq_single 0 (fun j hj hj0 =>
      hf j (Nat.pos_of_ne_zero hj0) (mem_range.1 hj)) (fun h => absurd (mem_range.2 (by omega)) h)]
  have hK' : (0 : ℝ) < finrank ℂ Q := by exact_mod_cast (finrank_pos_iff Q).2 hQ
  have hsum := Q.sum_weightCoeff hQ
  rw [hsplit _ hz, Q.weightCoeff_zero hQ] at hsum
  have h4 : (2 : ℝ) ^ Fintype.card ι / (finrank ℂ Q : ℝ) = 4 := by
    rw [div_eq_iff hK'.ne']
    exact_mod_cast hmds.symm.trans (mul_comm _ _)
  rw [h4] at hsum
  have hsh := Q.shadowCoeff_nonneg 0
  rw [shadowCoeff_eq, hsplit _ (fun j hj0 hj => by rw [hz j hj0 hj, mul_zero, zero_mul]),
    Q.weightCoeff_zero hQ] at hsh
  simp only [krawtchouk_zero_left, Int.cast_one, mul_one, pow_zero] at hsh
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow, show Q.weightCoeff (Fintype.card ι) = 3 by linarith] at hsh
  have : (0 : ℝ) < (finrank ℂ Q : ℝ) / 2 ^ Fintype.card ι := by positivity
  nlinarith

/-- **The qubit codes that saturate the quantum Singleton bound** (Gottesman L5612–5619; Rains,
arXiv:quant-ph/9703048, remark after Theorem 2): a qubit code of dimension `K ≥ 2` (`k ≥ 1`)
and distance at least `δ + 1` with `K 4^δ = 2^n` (`n - k = 2(d - 1)`) is the whole space
(`δ = 0`), or has `δ = 1` and even `n` (the parameters `[[n, n - 2, 2]]`), or has the
parameters `[[5, 1, 3]]` of the five-qubit code.

**Book erratum:** Gottesman, L5616–5617, states that apart from the `[[n, n - 2, 2]]` codes and
the five-qubit code no qubit code saturates `n - k ≥ 2(d - 1)`, with no condition on `k`. For
`k = 0` the claim fails: the `[[6, 0, 4]]` stabilizer state of the hexacode (Calderbank, Rains,
Shor, Sloane, arXiv:quant-ph/9608006; a `((6, 1, 4))` code in Rains, arXiv:quant-ph/9703048,
remark after Theorem 2) has every nonidentity stabilizer of weight at least `4`, so
`n - k = 6 = 2(4 - 1)`, and its distance `4` exceeds that of the five-qubit code; the formal
witness is `HexacodeState.saturates` in `FTQCLean/Stabilizer/CodeFamilies/HexacodeState.lean`. (With
the book's definition of distance a code of dimension `1` detects every error,
`QCode.distance_eq_top_of_finrank_le_one`, so every state of an even number `n` of qubits would
"saturate" with `d = n/2 + 1`.) The claim holds for `k ≥ 1`, which is
the statement proved here; for `k = 0` with the pure distance, the saturating lengths are
`n ∈ {0, 2, 6}` (`QCode.mds_classification_finrank_one`). The trivial code `δ = 0`
(`[[n, n, 1]]`) is the degenerate case the book leaves implicit. -/
theorem mds_classification {δ : ℕ} (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => F2) Q (δ + 1))
    (hmds : finrank ℂ Q * 2 ^ (2 * δ) = 2 ^ Fintype.card ι) :
    δ = 0 ∨ (δ = 1 ∧ Even (Fintype.card ι)) ∨
      (δ = 2 ∧ Fintype.card ι = 5 ∧ finrank ℂ Q = 2) := by
  rcases Nat.lt_or_ge δ 2 with hδ | hδ
  · rcases Nat.lt_or_ge δ 1 with hδ1 | hδ1
    · exact Or.inl (by omega)
    · obtain rfl : δ = 1 := by omega
      exact Or.inr (Or.inl ⟨rfl, Q.even_card_of_mds_two hK hd (by simpa using hmds)⟩)
  · exact Or.inr (Or.inr (Q.eq_five_of_mds hK hδ hd hmds))

/-- **Saturating states** (the `k = 0` case of Gottesman L5612–5619; Rains,
arXiv:quant-ph/9703048, Theorem 2 and the remark after it): a one-dimensional qubit code of
pure distance `δ + 1` (`A_j = B_j = 0` for `0 < j ≤ δ`) on `n = 2δ` qubits has
`δ ∈ {0, 1, 3}`. The lengths `2` and `6` occur (the Bell state, and the hexacode state of
`HexacodeState.saturates`); the length `4` is excluded by the shadow coefficient
`Sh_0 = (1 - 12 + 3)/16 < 0` of the enumerator `1 + 12 y^3 + 3 y^4`. -/
theorem mds_classification_finrank_one {δ : ℕ} (hK : finrank ℂ Q = 1) (hp : Q.IsPure (δ + 1))
    (hn : Fintype.card ι = 2 * δ) : δ = 0 ∨ δ = 1 ∨ δ = 3 := by
  have hQ : Q ≠ ⊥ := (finrank_pos_iff Q).1 (by omega)
  have hmds : finrank ℂ Q * 2 ^ (2 * δ) = 2 ^ Fintype.card ι := by rw [hK, hn, one_mul]
  rcases Nat.lt_or_ge δ 2 with hδ | hδ
  · omega
  obtain ⟨e, rfl⟩ : ∃ e, δ = e + 2 := ⟨δ - 2, by omega⟩
  have hm : Fintype.card ι = (e + 2) + e + 2 := by omega
  have hB : ∀ s, s ≤ e + 2 → ∀ j, 0 < j → j ≤ s → Q.dualWeightCoeff j = 0 :=
    fun s hs j hj0 hj => (hp j hj0 (by omega)).2
  have h1 := Q.sum_weightCoeff_mul_choose_of_mds hQ (s := e + 1) (by omega) (by omega) hmds
    (hB _ (by omega))
  have h2 := Q.sum_weightCoeff_mul_choose_of_mds hQ (s := e) (by omega) (by omega) hmds
    (hB _ (by omega))
  rw [hm, show e + 2 - (e + 1) = 1 by omega, pow_one] at h1
  rw [hm, show e + 2 - e = 2 by omega] at h2
  norm_num at h2
  have hz : ∀ j, 0 < j → j ≤ e + 2 → Q.weightCoeff j = 0 :=
    fun j hj0 hj => (hp j hj0 (by omega)).1
  obtain ⟨hA1, hA2, hm3⟩ := le_three_of_moments Q.weightCoeff_nonneg (Q.weightCoeff_zero hQ)
    hz h1 h2
  rcases Nat.lt_or_ge e 1 with he | he
  · obtain rfl : e = 0 := by omega
    exfalso
    have hsh := Q.shadowCoeff_nonneg 0
    rw [shadowCoeff_eq, hn] at hsh
    norm_num [sum_range_succ, hz 1 (by omega) (by omega), hz 2 (by omega) (by omega),
      Q.weightCoeff_zero hQ, hK] at hsh hA1 hA2
    rw [hA1, hA2] at hsh
    norm_num at hsh
  · omega

end QCode
