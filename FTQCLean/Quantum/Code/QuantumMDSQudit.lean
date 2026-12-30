/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Singleton
import FTQCLean.Quantum.Code.QuditEnumerator
import FTQCLean.Quantum.Code.ImpureCodeQuditShadow
import FTQCLean.Stabilizer.QuantumMDSPure

/-!
# Nonbinary (qudit) quantum MDS codes and absolutely maximally entangled states

This file generalizes `FTQCLean.Quantum.Code.QuantumMDSQubit` from qubits (`d = 2`) to arbitrary
qudit local dimension `d ≥ 2` (prime or composite) and arbitrary quantum codes `Q` (stabilizer or
nonadditive), establishing the structure, exact closed-form weight enumerators, length/distance
bounds, and shadow bounds for quantum MDS codes and absolutely maximally entangled (AME) states.

## Sources

* E. M. Rains, *Nonbinary quantum codes*, IEEE Trans. Inform. Theory 45 (1999) 1827–1832,
  arXiv:quant-ph/9703048, Theorem 2 and Remark.
* A. J. Scott, *Multipartite entanglement, quantum-error-correcting codes, and entangling power
  of quantum evolutions*, Phys. Rev. A 69 (2004) 052330, arXiv:quant-ph/0310137, eqs. (35)–(36)
  and Section V.
* F. Huber, C. Eltschka, J. Siewert, O. Gühne, *Bounds on absolutely maximally entangled states
  from shadow inequalities, and the quantum MacWilliams identity*, J. Phys. A 51 (2018) 175301,
  arXiv:1708.06298, Theorem 10 and Section 4.
* F. Huber and M. Grassl, *Quantum codes of maximal distance and highly entangled subspaces*,
  Quantum 4 (2020) 284, arXiv:1907.07733, Theorem 10 and Corollaries 11–12.

## Main statements

* `QCode.quditWeightCoeff_binomialMoment`, `QCode.quditDualWeightCoeff_binomialMoment`: binomial
  moments of the qudit quantum MacWilliams identity (both directions).
* `QCode.quditWeightCoeff_eq_quditDualWeightCoeff_of_finrank_one`: every pure state (`K = 1`)
  satisfies `A_j = B_j` for every `j`.
* `QCode.quditWeightCoeff_eq_zero_of_mds`, `QCode.isQuditPure_of_mds`: every qudit quantum MDS
  code (`K * d^(2δ) = d^n`, `K ≥ 2`, `d ≥ 2`) has `A_j = 0` for `0 < j ≤ n - δ` and is pure
  (Rains, Theorem 2).
* `QCode.quditWeightCoeff_of_mds`, `QCode.quditDualWeightCoeff_of_mds`: exact closed-form
  weight enumerators `A_j` and `B_j` for every qudit quantum MDS code (Rains, Theorem 2;
  Huber–Grassl, Theorem 10).
* `QCode.card_sub_le_sq_sub_one_of_mds`, `QCode.mds_bounds_of_two_le`: universal quantum MDS
  bounds `n ≤ d² + δ - 1` (`n ≤ d² + d_min - 2`), `δ ≤ d² - 2` (`d_min ≤ d² - 1`), and
  `n ≤ 2 d² - 3` for every `d ≥ 2`, `K ≥ 2`, and `δ ≥ 2` (Huber–Grassl, Corollary 11).
* `QCode.card_le_two_mul_sq_sub_one_of_ame_even`: even-party `AME(2δ, d)` bound `2δ ≤ 2(d² - 1)`
  for `δ ≥ 2` (Scott, eq. (35); Huber–Grassl, Corollary 12).
* `QCode.quditWeightCoeff_of_ame_odd`, `QCode.card_le_of_ame_odd`: exact closed-form enumerator
  and odd-party `AME(2δ + 1, d)` bound `2δ + 1 ≤ 2(d² + d) - 1` for `δ ≥ 1` (Scott, eq. (36)).
* `QCode.quditShadowCoeff_zero_of_mds`, `QCode.quditShadowCoeff_zero_of_ame_even`: exact
  closed-form zero-th shadow coefficient `Sh_0` for every qudit quantum MDS code and every even
  `AME(2δ, d)` state (Huber–Eltschka–Siewert–Gühne, Theorem 10), together with
  `QCode.quditShadowCoeff_zero_of_odd_finrank_one` (`Sh_0 = 0` for every odd-party pure state).
* `QCode.three_le_dim_of_ame_four`, `QCode.four_le_dim_of_ame_eight`,
  `QCode.five_le_dim_of_ame_twelve`: universal local-dimension lower bounds `d ≥ 3`, `d ≥ 4`,
  `d ≥ 5` for `AME(4, d)`, `AME(8, d)`, `AME(12, d)`.
* `QCode.qubit_ame_card_bounds`: every qubit `AME(n, 2)` state satisfies `n ≤ 7` and `n ≠ 4`
  (Rains; Scott, Section V; ruling out `n = 4` via `Sh_0`, `n = 9` via `Sh_1`, `n = 11` via
  `Sh_3`, and all `n ≥ 8` even / `n ≥ 13` odd via `A_{m+2} < 0`).
* `QCode.qutrit_ame_even_card_bounds`: every even qutrit `AME(2δ, 3)` state satisfies
  `2δ ∈ {0, 2, 4, 6, 10, 14}` (ruling out `n = 8, 12, 16` via `Sh_0 < 0` and `n ≥ 18` via
  `A_{δ+2} < 0`).

## Scope

* All results hold for arbitrary qudit local dimension `d ≥ 2` (prime or composite) and arbitrary
  quantum codes (stabilizer or nonadditive).
* Not proved: non-existence of `AME(7, 2)` (which is known to be feasible for the Shor–Laflamme
  and shadow inequalities and requires nonlinear multipartite invariants; Huber–Gühne–Siewert,
  PRL 118 (2017) 200502), nor constructions of quantum MDS codes / AME states saturating the
  upper bounds.
-/

open Finset Module Polynomial

namespace QCode

/-! ### Combinatorial helpers: alternating binomial sum and binomial inversion -/

private theorem alternating_choose_sum (k : ℕ) :
    ∑ i ∈ range (k + 1), (-1 : ℝ) ^ i * (k.choose i : ℝ) = if k = 0 then 1 else 0 := by
  have h := add_pow (-1 : ℝ) 1 k
  simp only [one_pow, mul_one, neg_add_cancel] at h
  rw [← h]
  cases k <;> simp

private theorem binomial_inversion {M : ℕ} {f g : ℕ → ℝ}
    (h : ∀ s < M, ∑ r ∈ Ico s M, f r * (r.choose s : ℝ) = g s)
    {t : ℕ} (ht : t < M) :
    f t = ∑ s ∈ Ico t M, (-1 : ℝ) ^ (s - t) * (s.choose t : ℝ) * g s := by
  have hrew : ∑ s ∈ Ico t M, (-1 : ℝ) ^ (s - t) * (s.choose t : ℝ) * g s =
      ∑ s ∈ Ico t M, ∑ r ∈ Ico t M,
        if s ≤ r then (-1 : ℝ) ^ (s - t) * (s.choose t : ℝ) * (f r * (r.choose s : ℝ)) else 0 := by
    refine sum_congr rfl fun s hs => ?_
    have hsM : s < M := (mem_Ico.1 hs).2
    have hts : t ≤ s := (mem_Ico.1 hs).1
    rw [← h s hsM, mul_sum, ← sum_filter]
    refine sum_congr ?_ fun r _ => rfl
    ext r
    simp only [mem_filter, mem_Ico]
    omega
  rw [hrew, sum_comm]
  have hinner : ∀ r ∈ Ico t M,
      (∑ s ∈ Ico t M,
        if s ≤ r then (-1 : ℝ) ^ (s - t) * (s.choose t : ℝ) * (f r * (r.choose s : ℝ)) else 0) =
      if r = t then f t else 0 := by
    intro r hr
    have htr : t ≤ r := (mem_Ico.1 hr).1
    have hrM : r < M := (mem_Ico.1 hr).2
    rw [← sum_filter]
    have hfilt : {s ∈ Ico t M | s ≤ r} = Icc t r := by
      ext s; simp only [mem_filter, mem_Ico, mem_Icc]; omega
    rw [hfilt]
    have hbij : ∑ s ∈ Icc t r,
        (-1 : ℝ) ^ (s - t) * (s.choose t : ℝ) * (f r * (r.choose s : ℝ)) =
        f r * (r.choose t : ℝ) *
          ∑ k ∈ range (r - t + 1), (-1 : ℝ) ^ k * ((r - t).choose k : ℝ) := by
      rw [mul_sum]
      refine sum_bij (fun s _ => s - t) (fun s hs => ?_) (fun s₁ hs₁ s₂ hs₂ h => ?_)
        (fun k hk => ⟨t + k, ?_, by omega⟩) (fun s hs => ?_)
      · simp only [mem_Icc] at hs; simp only [mem_range]; omega
      · simp only [mem_Icc] at hs₁ hs₂; omega
      · simp only [mem_range] at hk; simp only [mem_Icc]; omega
      · simp only [mem_Icc] at hs
        have hcm : (r.choose s : ℝ) * (s.choose t : ℝ) =
            (r.choose t : ℝ) * ((r - t).choose (s - t) : ℝ) := by
          exact_mod_cast Nat.choose_mul (n := r) hs.1
        linear_combination f r * (-1 : ℝ) ^ (s - t) * hcm
    rw [hbij, alternating_choose_sum]
    by_cases hrt : r = t
    · subst hrt; simp
    · have hne : r - t ≠ 0 := by omega
      simp [hrt, hne]
  rw [sum_congr rfl hinner, sum_ite_eq' (Ico t M) t (fun _ => f t),
    ite_eq_left (mem_Ico.2 ⟨le_rfl, ht⟩)]

private theorem sum_eq_three_terms_gen {m e s : ℕ} {a : ℕ → ℝ}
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

/-! ### Qudit binomial moments and pure-state self-duality -/

section Moments

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → ZMod d))

/-- **The binomial moments of the qudit quantum MacWilliams identity**: for every qudit code `Q`
of local dimension `d ≥ 1` on `n` qudits and every `s ≤ n`,
`d^n K ∑_j A_j C(n - j, s) = d^{2(n - s)} ∑_{j ≤ s} B_j C(n - j, s - j)`. -/
theorem quditWeightCoeff_binomialMoment (s : ℕ) (hs : s ≤ Fintype.card ι) :
    (d : ℝ) ^ Fintype.card ι * (finrank ℂ Q : ℝ) *
        ∑ j ∈ range (Fintype.card ι + 1),
          Q.quditWeightCoeff j * ((Fintype.card ι - j).choose s : ℝ) =
      ((d : ℝ) ^ 2) ^ (Fintype.card ι - s) *
        ∑ j ∈ range (s + 1),
          Q.quditDualWeightCoeff j * ((Fintype.card ι - j).choose (s - j) : ℝ) := by
  set n := Fintype.card ι with hn
  set c : ℝ := (d : ℝ) ^ n * (finrank ℂ Q : ℝ)
  let P : ℝ[X] := ∑ j ∈ range (n + 1), C (c * Q.quditWeightCoeff j) * (X + C 1) ^ (n - j)
  let R : ℝ[X] := ∑ j ∈ range (n + 1),
    C (Q.quditDualWeightCoeff j) * ((X + C ((d : ℝ) ^ 2)) ^ (n - j) * X ^ j)
  have hPR : P = R := by
    refine Polynomial.funext fun u => ?_
    have h := Q.quditMacWilliams_dual_enumerator (u + 1) 1
    rw [quditWeightEnumerator, quditDualWeightEnumerator, mul_sum] at h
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

/-- **The dual binomial moments of the qudit quantum MacWilliams identity**: for every qudit code
`Q` of local dimension `d ≥ 1` on `n` qudits and every `s ≤ n`,
`d^n ∑_j B_j C(n - j, s) = K d^{2(n - s)} ∑_{j ≤ s} A_j C(n - j, s - j)`. -/
theorem quditDualWeightCoeff_binomialMoment (s : ℕ) (hs : s ≤ Fintype.card ι) :
    (d : ℝ) ^ Fintype.card ι *
        ∑ j ∈ range (Fintype.card ι + 1),
          Q.quditDualWeightCoeff j * ((Fintype.card ι - j).choose s : ℝ) =
      (finrank ℂ Q : ℝ) * ((d : ℝ) ^ 2) ^ (Fintype.card ι - s) *
        ∑ j ∈ range (s + 1),
          Q.quditWeightCoeff j * ((Fintype.card ι - j).choose (s - j) : ℝ) := by
  set n := Fintype.card ι with hn
  let P : ℝ[X] := ∑ j ∈ range (n + 1),
    C ((d : ℝ) ^ n * Q.quditDualWeightCoeff j) * (X + C 1) ^ (n - j)
  let R : ℝ[X] := ∑ j ∈ range (n + 1),
    C ((finrank ℂ Q : ℝ) * Q.quditWeightCoeff j) * ((X + C ((d : ℝ) ^ 2)) ^ (n - j) * X ^ j)
  have hPR : P = R := by
    refine Polynomial.funext fun u => ?_
    have h := Q.quditMacWilliams_enumerator (u + 1) 1
    rw [quditWeightEnumerator, quditDualWeightEnumerator, mul_sum, mul_sum] at h
    simp only [P, R, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_X]
    rw [← hn] at h
    refine ((sum_congr rfl fun j _ => ?_).trans h).trans (sum_congr rfl fun j _ => ?_)
    · simp only [one_pow, mul_one]; ring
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

/-- Every one-dimensional qudit code (pure state) has `A_j = B_j` for all `j`. -/
theorem quditWeightCoeff_eq_quditDualWeightCoeff_of_finrank_one
    (hK : finrank ℂ Q = 1) (j : ℕ) :
    Q.quditWeightCoeff j = Q.quditDualWeightCoeff j := by
  have hQ : Q ≠ ⊥ := fun h => by rw [h, finrank_bot] at hK; omega
  exact (Q.quditWeightCoeff_eq_quditDualWeightCoeff_iff hQ j).2 fun v _ =>
    mem_detectable_of_finrank_le_one (by omega) _

omit [DecidableEq ι] in
/-- Saturation `K d^{2δ} = d^n` of the qudit quantum Singleton bound gives
`d^n K = (d^2)^{n - δ}`. -/
theorem dim_pow_mul_finrank_of_mds {δ : ℕ} (hδ : δ ≤ Fintype.card ι)
    (hmds : finrank ℂ Q * d ^ (2 * δ) = d ^ Fintype.card ι) :
    (d : ℝ) ^ Fintype.card ι * (finrank ℂ Q : ℝ) = ((d : ℝ) ^ 2) ^ (Fintype.card ι - δ) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have h : (finrank ℂ Q : ℝ) * (d : ℝ) ^ (2 * δ) = (d : ℝ) ^ Fintype.card ι := by
    exact_mod_cast hmds
  refine mul_right_cancel₀ (pow_ne_zero δ (pow_ne_zero 2 hd)) ?_
  calc (d : ℝ) ^ Fintype.card ι * (finrank ℂ Q : ℝ) * ((d : ℝ) ^ 2) ^ δ
      = (d : ℝ) ^ Fintype.card ι * ((finrank ℂ Q : ℝ) * (d : ℝ) ^ (2 * δ)) := by
        rw [← pow_mul]; ring
    _ = ((d : ℝ) ^ 2) ^ (Fintype.card ι - δ) * ((d : ℝ) ^ 2) ^ δ := by
        rw [h, ← pow_add ((d : ℝ) ^ 2), Nat.sub_add_cancel hδ, ← pow_mul, mul_comm 2, pow_mul,
          sq]

/-- The `A`-moments below the distance of a saturating qudit code: if `K d^{2δ} = d^n` and
`B_j = 0` for `0 < j ≤ s ≤ δ`, then `∑_j A_j C(n - j, s) = d^{2(δ - s)} C(n, s)`. -/
theorem sum_quditWeightCoeff_mul_choose_of_mds {δ s : ℕ} (hQ : Q ≠ ⊥) (hsδ : s ≤ δ)
    (hδ : δ ≤ Fintype.card ι) (hmds : finrank ℂ Q * d ^ (2 * δ) = d ^ Fintype.card ι)
    (hB : ∀ j, 0 < j → j ≤ s → Q.quditDualWeightCoeff j = 0) :
    ∑ j ∈ range (Fintype.card ι + 1),
        Q.quditWeightCoeff j * ((Fintype.card ι - j).choose s : ℝ) =
      ((d : ℝ) ^ 2) ^ (δ - s) * ((Fintype.card ι).choose s : ℝ) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have h := Q.quditWeightCoeff_binomialMoment s (hsδ.trans hδ)
  rw [sum_eq_single 0 (fun j hj hj0 => by
      rw [hB j (Nat.pos_of_ne_zero hj0) (Nat.lt_succ_iff.1 (mem_range.1 hj)), zero_mul])
      (fun h0 => absurd (mem_range.2 (Nat.succ_pos s)) h0),
    Q.quditDualWeightCoeff_zero hQ, one_mul, Nat.sub_zero, Nat.sub_zero,
    dim_pow_mul_finrank_of_mds Q hδ hmds,
    show Fintype.card ι - s = (Fintype.card ι - δ) + (δ - s) by omega, pow_add, mul_assoc] at h
  exact mul_left_cancel₀ (by positivity) h

/-- The `B`-moments below `n - δ` of a saturating qudit code: if `K d^{2δ} = d^n` and
`A_j = 0` for `0 < j ≤ s ≤ n - δ`, then `∑_j B_j C(n - j, s) = d^{2(n - δ - s)} C(n, s)`. -/
theorem sum_quditDualWeightCoeff_mul_choose_of_mds {δ s : ℕ} (hQ : Q ≠ ⊥)
    (hδ : δ ≤ Fintype.card ι) (hs : s ≤ Fintype.card ι - δ)
    (hmds : finrank ℂ Q * d ^ (2 * δ) = d ^ Fintype.card ι)
    (hA : ∀ j, 0 < j → j ≤ s → Q.quditWeightCoeff j = 0) :
    ∑ j ∈ range (Fintype.card ι + 1),
        Q.quditDualWeightCoeff j * ((Fintype.card ι - j).choose s : ℝ) =
      ((d : ℝ) ^ 2) ^ (Fintype.card ι - δ - s) * ((Fintype.card ι).choose s : ℝ) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have h := Q.quditDualWeightCoeff_binomialMoment s (by omega)
  rw [sum_eq_single 0 (fun j hj hj0 => by
      rw [hA j (Nat.pos_of_ne_zero hj0) (Nat.lt_succ_iff.1 (mem_range.1 hj)), zero_mul])
      (fun h0 => absurd (mem_range.2 (Nat.succ_pos s)) h0),
    Q.quditWeightCoeff_zero hQ, one_mul, Nat.sub_zero, Nat.sub_zero] at h
  have hK : (finrank ℂ Q : ℝ) * (d : ℝ) ^ (2 * δ) = (d : ℝ) ^ Fintype.card ι := by
    exact_mod_cast hmds
  have hcoef : (finrank ℂ Q : ℝ) * ((d : ℝ) ^ 2) ^ (Fintype.card ι - s) =
      (d : ℝ) ^ Fintype.card ι * ((d : ℝ) ^ 2) ^ (Fintype.card ι - δ - s) := by
    have hpow : ((d : ℝ) ^ 2) ^ (Fintype.card ι - s) =
        (d : ℝ) ^ (2 * δ) * ((d : ℝ) ^ 2) ^ (Fintype.card ι - δ - s) := by
      rw [show Fintype.card ι - s = δ + (Fintype.card ι - δ - s) by omega, pow_add, ← pow_mul]
    rw [hpow, ← mul_assoc, hK]
  rw [hcoef, mul_assoc] at h
  exact mul_left_cancel₀ (by positivity) h

/-! ### Purity of nonbinary quantum MDS codes (Rains, Theorem 2) -/

/-- **Every nonbinary quantum MDS code of dimension at least two is pure up to weight `n - δ`**
(Rains, arXiv:quant-ph/9703048, Theorem 2): for every qudit dimension `d ≥ 2`, every quantum code
`Q` of dimension `K ≥ 2` and distance at least `δ + 1` saturating `K * d^(2δ) = d^n` has
`A_j = 0` for all `0 < j ≤ n - δ`. -/
theorem quditWeightCoeff_eq_zero_of_mds {δ : ℕ} (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => ZMod d) Q (δ + 1))
    (hmds : finrank ℂ Q * d ^ (2 * δ) = d ^ Fintype.card ι) {j : ℕ} (hj0 : 0 < j)
    (hj : j + δ ≤ Fintype.card ι) : Q.quditWeightCoeff j = 0 := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hn2 : 2 * δ + 1 ≤ Fintype.card ι := two_mul_add_one_le_card_of_distGE hK hd
  set n := Fintype.card ι with hn
  have h := Q.quditWeightCoeff_binomialMoment δ (by omega)
  rw [dim_pow_mul_finrank_of_mds Q (by omega) hmds] at h
  have h' := mul_left_cancel₀ (by positivity) h
  have hBA : ∑ i ∈ range (δ + 1), Q.quditDualWeightCoeff i * ((n - i).choose (δ - i) : ℝ) =
      ∑ i ∈ range (n + 1),
        Q.quditWeightCoeff i * (if i ≤ δ then ((n - i).choose (δ - i) : ℝ) else 0) := by
    simp only [mul_ite, mul_zero]
    rw [← sum_filter, show {i ∈ range (n + 1) | i ≤ δ} = range (δ + 1) by
      ext i; simp only [mem_filter, mem_range]; omega]
    exact sum_congr rfl fun i hi => by rw [hd.quditWeightCoeff_eq (mem_range.1 hi)]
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
  have hsum : ∑ i ∈ range (n + 1), Q.quditWeightCoeff i * c i = 0 := by
    simp only [hc, mul_sub, sum_sub_distrib]
    rw [h', hBA, sub_self]
  have := (sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (Q.quditWeightCoeff_nonneg i) (hc0 i)).1 hsum j (mem_range.2 (by omega))
  exact (mul_eq_zero.1 this).resolve_right hcpos.ne'

/-- **Every nonbinary quantum MDS code of dimension at least two is pure** (Rains,
arXiv:quant-ph/9703048, Theorem 2). -/
theorem isQuditPure_of_mds {δ : ℕ} (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => ZMod d) Q (δ + 1))
    (hmds : finrank ℂ Q * d ^ (2 * δ) = d ^ Fintype.card ι) : Q.IsQuditPure (δ + 1) := by
  have hn2 : 2 * δ + 1 ≤ Fintype.card ι := two_mul_add_one_le_card_of_distGE hK hd
  intro j hj0 hj
  have hA := Q.quditWeightCoeff_eq_zero_of_mds hK hd hmds hj0 (by omega)
  exact ⟨hA, (hd.quditWeightCoeff_eq hj).symm.trans hA⟩

/-! ### Exact closed-form weight enumerators of qudit quantum MDS codes -/

/-- Generic closed-form inversion for a weight distribution `a` with `a 0 = 1`, `a j = 0` for
`0 < j ≤ n - M`, and known binomial moments `∑_{j ≤ n} a j C(n - j, s) = rhs s` for `s < M`. -/
private theorem coeff_eq_of_pure_moments {n M : ℕ} (hMn : M ≤ n) {a rhs : ℕ → ℝ}
    (ha0 : a 0 = 1) (haz : ∀ j, 0 < j → j + M ≤ n → a j = 0)
    (hmom : ∀ s < M, ∑ j ∈ range (n + 1), a j * ((n - j).choose s : ℝ) = rhs s)
    {t : ℕ} (ht : t < M) :
    a (n - t) = ∑ s ∈ Ico t M, (-1 : ℝ) ^ (s - t) * (s.choose t : ℝ) *
      (rhs s - (n.choose s : ℝ)) := by
  refine binomial_inversion (M := M) (f := fun r => a (n - r))
    (g := fun s => rhs s - (n.choose s : ℝ)) (fun s hs => ?_) ht
  have hsplit := hmom s hs
  have hzero : ∀ j ∈ range (n + 1), j ≠ 0 → j ≤ n - M → a j * ((n - j).choose s : ℝ) = 0 := by
    intro j _ hj0 hjle
    rw [haz j (Nat.pos_of_ne_zero hj0) (by omega), zero_mul]
  have hsum : ∑ j ∈ range (n + 1), a j * ((n - j).choose s : ℝ) =
      (n.choose s : ℝ) + ∑ r ∈ Ico s M, a (n - r) * (r.choose s : ℝ) := by
    rw [sum_range_eq_add_Ico _ (Nat.succ_pos n)]
    have h0 : a 0 * ((n - 0).choose s : ℝ) = (n.choose s : ℝ) := by rw [ha0, Nat.sub_zero, one_mul]
    rw [h0]
    congr 1
    rw [← sum_subset (s₁ := Ico (n - M + 1) (n + 1))]
    · have hbij : ∑ j ∈ Ico (n - M + 1) (n + 1), a j * ((n - j).choose s : ℝ) =
          ∑ r ∈ range M, a (n - r) * (r.choose s : ℝ) :=
        sum_bij (fun j _ => n - j)
          (fun j hj => by simp only [mem_Ico] at hj; simp only [mem_range]; omega)
          (fun j₁ hj₁ j₂ hj₂ h => by simp only [mem_Ico] at hj₁ hj₂; omega)
          (fun r hr => ⟨n - r, by simp only [mem_range] at hr; simp only [mem_Ico]; omega,
            by simp only [mem_range] at hr; omega⟩)
          (fun j hj => by simp only [mem_Ico] at hj; rw [show n - (n - j) = j by omega])
      rw [hbij, ← sum_subset (s₁ := Ico s M)]
      · intro r hr; simp only [mem_Ico] at hr; simp only [mem_range]; omega
      · intro r hr hnot
        simp only [mem_range] at hr; simp only [mem_Ico, not_and, not_lt] at hnot
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    · intro j hj; simp only [mem_Ico] at hj ⊢; omega
    · intro j hj hnot
      simp only [mem_Ico] at hj; simp only [mem_Ico, not_and, not_lt] at hnot
      exact hzero j (mem_range.2 hj.2) (by omega) (by omega)
  linarith

/-- **Exact closed-form weight enumerator `A_{n - t}` of any saturating pure qudit code**
(Rains, arXiv:quant-ph/9703048, Theorem 2; Huber–Grassl, arXiv:1907.07733, Theorem 10):
if `Q ≠ ⊥`, `K d^{2δ} = d^n`, `A_j = 0` for `0 < j ≤ n - δ`, and `B_j = 0` for `0 < j < δ`,
then for every `t < δ`,
`A_{n - t} = ∑_{s = t}^{δ - 1} (-1)^{s - t} C(s, t) (d^{2(δ - s)} - 1) C(n, s)`. -/
theorem quditWeightCoeff_of_mds_pure {δ : ℕ} (hQ : Q ≠ ⊥) (hδ : δ ≤ Fintype.card ι)
    (hmds : finrank ℂ Q * d ^ (2 * δ) = d ^ Fintype.card ι)
    (hAz : ∀ j, 0 < j → j + δ ≤ Fintype.card ι → Q.quditWeightCoeff j = 0)
    (hBz : ∀ j, 0 < j → j < δ → Q.quditDualWeightCoeff j = 0) {t : ℕ} (ht : t < δ) :
    Q.quditWeightCoeff (Fintype.card ι - t) =
      ∑ s ∈ Ico t δ, (-1 : ℝ) ^ (s - t) * (s.choose t : ℝ) *
        ((((d : ℝ) ^ 2) ^ (δ - s) - 1) * ((Fintype.card ι).choose s : ℝ)) := by
  have h := coeff_eq_of_pure_moments (n := Fintype.card ι) (M := δ) hδ
    (Q.quditWeightCoeff_zero hQ) hAz
    (fun s hs => Q.sum_quditWeightCoeff_mul_choose_of_mds hQ hs.le hδ hmds
      (fun j hj0 hjs => hBz j hj0 (lt_of_le_of_lt hjs hs))) ht
  refine h.trans (sum_congr rfl fun s _ => by ring)

/-- **Exact closed-form weight enumerator `A_{n - t}` of every qudit quantum MDS code with `K ≥ 2`**
(Rains, arXiv:quant-ph/9703048, Theorem 2; Huber–Grassl, arXiv:1907.07733, Theorem 10). -/
theorem quditWeightCoeff_of_mds {δ : ℕ} (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => ZMod d) Q (δ + 1))
    (hmds : finrank ℂ Q * d ^ (2 * δ) = d ^ Fintype.card ι) {t : ℕ} (ht : t < δ) :
    Q.quditWeightCoeff (Fintype.card ι - t) =
      ∑ s ∈ Ico t δ, (-1 : ℝ) ^ (s - t) * (s.choose t : ℝ) *
        ((((d : ℝ) ^ 2) ^ (δ - s) - 1) * ((Fintype.card ι).choose s : ℝ)) := by
  have hQ : Q ≠ ⊥ := fun h => by rw [h, finrank_bot] at hK; omega
  have hn2 : 2 * δ + 1 ≤ Fintype.card ι := two_mul_add_one_le_card_of_distGE hK hd
  have hp := Q.isQuditPure_of_mds hK hd hmds
  exact Q.quditWeightCoeff_of_mds_pure hQ (by omega) hmds
    (fun j hj0 hj => Q.quditWeightCoeff_eq_zero_of_mds hK hd hmds hj0 hj)
    (fun j hj0 hj => (hp j hj0 (by omega)).2) ht

/-- **Exact closed-form dual weight enumerator `B_{n - t}` of every qudit quantum MDS code with
`K ≥ 2`** (Rains, arXiv:quant-ph/9703048, Theorem 2; Huber–Grassl, arXiv:1907.07733, Theorem 10):
for every `t < n - δ`,
`B_{n - t} = ∑_{s = t}^{n - δ - 1} (-1)^{s - t} C(s, t) (d^{2(n - δ - s)} - 1) C(n, s)`. -/
theorem quditDualWeightCoeff_of_mds {δ : ℕ} (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => ZMod d) Q (δ + 1))
    (hmds : finrank ℂ Q * d ^ (2 * δ) = d ^ Fintype.card ι) {t : ℕ}
    (ht : t < Fintype.card ι - δ) :
    Q.quditDualWeightCoeff (Fintype.card ι - t) =
      ∑ s ∈ Ico t (Fintype.card ι - δ), (-1 : ℝ) ^ (s - t) * (s.choose t : ℝ) *
        ((((d : ℝ) ^ 2) ^ (Fintype.card ι - δ - s) - 1) * ((Fintype.card ι).choose s : ℝ)) := by
  have hQ : Q ≠ ⊥ := fun h => by rw [h, finrank_bot] at hK; omega
  have hn2 : 2 * δ + 1 ≤ Fintype.card ι := two_mul_add_one_le_card_of_distGE hK hd
  have hp := Q.isQuditPure_of_mds hK hd hmds
  have h := coeff_eq_of_pure_moments (n := Fintype.card ι) (M := Fintype.card ι - δ) (by omega)
    (Q.quditDualWeightCoeff_zero hQ)
    (fun j hj0 hj => (hp j hj0 (by omega)).2)
    (fun s hs => Q.sum_quditDualWeightCoeff_mul_choose_of_mds hQ (by omega) hs.le hmds
      (fun j hj0 hjs => Q.quditWeightCoeff_eq_zero_of_mds hK hd hmds hj0 (by omega))) ht
  refine h.trans (sum_congr rfl fun s _ => by ring)

/-! ### Universal quantum MDS length & distance bounds (Rains / Huber–Grassl) -/

omit [NeZero d] in
/-- The two moments below the distance determine the leading coefficients `A_{m+1}` and `A_{m+2}`
and yield `m ≤ d² - 1` for every qudit local dimension `d ≥ 2`. -/
private theorem le_sq_sub_one_of_moments {m e : ℕ} {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (h0 : a 0 = 1)
    (hz : ∀ j, 0 < j → j ≤ m → a j = 0)
    (h1 : ∑ j ∈ range (m + e + 2 + 1), a j * ((m + e + 2 - j).choose (e + 1) : ℝ) =
      (d : ℝ) ^ 2 * ((m + e + 2).choose (e + 1) : ℝ))
    (h2 : ∑ j ∈ range (m + e + 2 + 1), a j * ((m + e + 2 - j).choose e : ℝ) =
      ((d : ℝ) ^ 2) ^ 2 * ((m + e + 2).choose e : ℝ))
    (hd2 : 2 ≤ d) :
    a (m + 1) = ((d : ℝ) ^ 2 - 1) * ((m + e + 2).choose (e + 1) : ℝ) ∧
      a (m + 2) = ((d : ℝ) ^ 2 - 1) * ((d : ℝ) ^ 2 - 1 - m) * ((m + e + 2).choose e : ℝ) ∧
      m ≤ d ^ 2 - 1 := by
  rw [sum_eq_three_terms_gen hz (Nat.le_succ e)] at h1
  rw [sum_eq_three_terms_gen hz le_rfl] at h2
  simp only [Nat.choose_self, Nat.choose_succ_self, Nat.choose_succ_self_right, h0,
    Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, one_mul, mul_one] at h1 h2
  have hrel : ((m + e + 2).choose (e + 1) : ℝ) * (e + 1) = (m + e + 2).choose e * (m + 2) := by
    have := Nat.choose_succ_right_eq (m + e + 2) e
    rw [show m + e + 2 - e = m + 2 by omega] at this
    exact_mod_cast this
  have hpos : (0 : ℝ) < (m + e + 2).choose e := by exact_mod_cast Nat.choose_pos (by omega)
  have hA1 : a (m + 1) = ((d : ℝ) ^ 2 - 1) * ((m + e + 2).choose (e + 1) : ℝ) := by linarith
  have hA2 : a (m + 2) = ((d : ℝ) ^ 2 - 1) * ((d : ℝ) ^ 2 - 1 - m) *
      ((m + e + 2).choose e : ℝ) := by
    push_cast at h2
    linear_combination h2 - (e + 1 : ℝ) * hA1 - ((d : ℝ) ^ 2 - 1) * hrel
  refine ⟨hA1, hA2, ?_⟩
  have h := ha (m + 2)
  rw [hA2] at h
  have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hd_sq : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hprod : (0 : ℝ) < ((d : ℝ) ^ 2 - 1) * ((m + e + 2).choose e : ℝ) := mul_pos hd_sq hpos
  have hm_real : (m : ℝ) ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
  have hm_nat : (m : ℝ) ≤ ((d ^ 2 - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by nlinarith : 1 ≤ d ^ 2), Nat.cast_pow, Nat.cast_one]
    exact hm_real
  exact_mod_cast hm_nat

/-- **Leading weight enumerators and Rains / Huber–Grassl length bound for qudit quantum MDS
codes** (Rains, arXiv:quant-ph/9703048, Theorem 2; Huber–Grassl, arXiv:1907.07733, Theorem 10
and Corollary 11): for every qudit local dimension `d ≥ 2`, every quantum code `Q` of dimension
`K ≥ 2` and distance at least `δ + 1 ≥ 3` saturating `K * d^(2δ) = d^n`:
* `A_{n - δ + 1} = (d² - 1) C(n, δ - 1)`,
* `A_{n - δ + 2} = (d² - 1)(d² - 1 - (n - δ)) C(n, δ - 2)`,
* `n - δ ≤ d² - 1` (equivalently `n ≤ d² + d_min - 2`),
* `δ ≤ d² - 2` (equivalently `d_min ≤ d² - 1`), and
* `n ≤ 2 d² - 3`. -/
theorem mds_bounds_of_two_le {δ : ℕ} (hd2 : 2 ≤ d) (hK : 2 ≤ finrank ℂ Q) (hδ : 2 ≤ δ)
    (hd : DistGE (X := fun _ : ι => ZMod d) Q (δ + 1))
    (hmds : finrank ℂ Q * d ^ (2 * δ) = d ^ Fintype.card ι) :
    Q.quditWeightCoeff (Fintype.card ι - δ + 1) =
        ((d : ℝ) ^ 2 - 1) * ((Fintype.card ι).choose (δ - 1) : ℝ) ∧
      Q.quditWeightCoeff (Fintype.card ι - δ + 2) =
        ((d : ℝ) ^ 2 - 1) * ((d : ℝ) ^ 2 - 1 - ((Fintype.card ι - δ : ℕ) : ℝ)) *
          ((Fintype.card ι).choose (δ - 2) : ℝ) ∧
      Fintype.card ι - δ ≤ d ^ 2 - 1 ∧
      δ ≤ d ^ 2 - 2 ∧
      Fintype.card ι ≤ 2 * d ^ 2 - 3 := by
  have hQ : Q ≠ ⊥ := fun h => by rw [h, finrank_bot] at hK; omega
  have hn2 : 2 * δ + 1 ≤ Fintype.card ι := two_mul_add_one_le_card_of_distGE hK hd
  have hp := Q.isQuditPure_of_mds hK hd hmds
  obtain ⟨e, rfl⟩ : ∃ e, δ = e + 2 := ⟨δ - 2, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + e + 2 := ⟨Fintype.card ι - (e + 2), by omega⟩
  have hB : ∀ s, s ≤ e + 2 → ∀ j, 0 < j → j ≤ s → Q.quditDualWeightCoeff j = 0 :=
    fun s hs j hj0 hj => (hp j hj0 (by omega)).2
  have h1 := Q.sum_quditWeightCoeff_mul_choose_of_mds hQ (s := e + 1) (by omega) (by omega) hmds
    (hB _ (by omega))
  have h2 := Q.sum_quditWeightCoeff_mul_choose_of_mds hQ (s := e) (by omega) (by omega) hmds
    (hB _ (by omega))
  rw [hm, show e + 2 - (e + 1) = 1 by omega, pow_one] at h1
  rw [hm, show e + 2 - e = 2 by omega] at h2
  obtain ⟨hA1, hA2, hmle⟩ := le_sq_sub_one_of_moments (d := d) Q.quditWeightCoeff_nonneg
    (Q.quditWeightCoeff_zero hQ)
    (fun j hj0 hj => Q.quditWeightCoeff_eq_zero_of_mds hK hd hmds hj0 (by omega)) h1 h2 hd2
  have hsub : Fintype.card ι - (e + 2) = m := by omega
  have he1 : e + 2 - 1 = e + 1 := by omega
  have he2 : e + 2 - 2 = e := by omega
  rw [hsub, he1, he2, hm]
  have hd_sq : 4 ≤ d ^ 2 := by nlinarith
  refine ⟨hA1, hA2, hmle, by omega, by omega⟩

/-- **Huber–Grassl Corollary 11**: every qudit quantum MDS code of dimension `K ≥ 2` and distance
`d_min = δ + 1 ≥ 3` satisfies `n ≤ d² + δ - 1` (`n ≤ d² + d_min - 2`). -/
theorem card_le_sq_add_sub_one_of_mds {δ : ℕ} (hd2 : 2 ≤ d) (hK : 2 ≤ finrank ℂ Q) (hδ : 2 ≤ δ)
    (hd : DistGE (X := fun _ : ι => ZMod d) Q (δ + 1))
    (hmds : finrank ℂ Q * d ^ (2 * δ) = d ^ Fintype.card ι) :
    Fintype.card ι ≤ d ^ 2 + δ - 1 := by
  have h := (Q.mds_bounds_of_two_le hd2 hK hδ hd hmds).2.2.1
  have hn2 : 2 * δ + 1 ≤ Fintype.card ι := two_mul_add_one_le_card_of_distGE hK hd
  have hd_sq : 4 ≤ d ^ 2 := by nlinarith
  omega

/-! ### Absolutely maximally entangled (AME) states: even and odd party bounds -/

/-- **Even-party `AME(2δ, d)` enumerators and Scott / Huber–Grassl bound** (Scott,
arXiv:quant-ph/0310137, eq. (35); Huber–Grassl, arXiv:1907.07733, Corollary 12): every pure state
(`K = 1`) on `n = 2δ` qudits of local dimension `d ≥ 2` that is pure to distance `δ + 1` with
`δ ≥ 2` satisfies:
* `A_{δ + 1} = (d² - 1) C(2δ, δ - 1)`,
* `A_{δ + 2} = (d² - 1)(d² - 1 - δ) C(2δ, δ - 2)`,
* `δ ≤ d² - 1`, and
* `n = 2δ ≤ 2(d² - 1)`. -/
theorem ame_even_bounds {δ : ℕ} (hd2 : 2 ≤ d) (hK : finrank ℂ Q = 1) (hδ : 2 ≤ δ)
    (hp : Q.IsQuditPure (δ + 1)) (hn : Fintype.card ι = 2 * δ) :
    Q.quditWeightCoeff (δ + 1) = ((d : ℝ) ^ 2 - 1) * ((2 * δ).choose (δ - 1) : ℝ) ∧
      Q.quditWeightCoeff (δ + 2) =
        ((d : ℝ) ^ 2 - 1) * ((d : ℝ) ^ 2 - 1 - (δ : ℝ)) * ((2 * δ).choose (δ - 2) : ℝ) ∧
      δ ≤ d ^ 2 - 1 ∧
      Fintype.card ι ≤ 2 * (d ^ 2 - 1) := by
  have hQ : Q ≠ ⊥ := fun h => by rw [h, finrank_bot] at hK; omega
  have hmds : finrank ℂ Q * d ^ (2 * δ) = d ^ Fintype.card ι := by rw [hK, hn, one_mul]
  obtain ⟨e, rfl⟩ : ∃ e, δ = e + 2 := ⟨δ - 2, by omega⟩
  have hm : Fintype.card ι = (e + 2) + e + 2 := by omega
  have hB : ∀ s, s ≤ e + 2 → ∀ j, 0 < j → j ≤ s → Q.quditDualWeightCoeff j = 0 :=
    fun s hs j hj0 hj => (hp j hj0 (by omega)).2
  have h1 := Q.sum_quditWeightCoeff_mul_choose_of_mds hQ (s := e + 1) (by omega) (by omega) hmds
    (hB _ (by omega))
  have h2 := Q.sum_quditWeightCoeff_mul_choose_of_mds hQ (s := e) (by omega) (by omega) hmds
    (hB _ (by omega))
  rw [hm, show e + 2 - (e + 1) = 1 by omega, pow_one] at h1
  rw [hm, show e + 2 - e = 2 by omega] at h2
  obtain ⟨hA1, hA2, hδle⟩ := le_sq_sub_one_of_moments (d := d) Q.quditWeightCoeff_nonneg
    (Q.quditWeightCoeff_zero hQ) (fun j hj0 hj => (hp j hj0 (by omega)).1) h1 h2 hd2
  have h2e : 2 * (e + 2) = e + 2 + e + 2 := by omega
  have he1 : e + 2 - 1 = e + 1 := by omega
  have he2 : e + 2 - 2 = e := by omega
  rw [he1, he2, h2e, hn, h2e]
  exact ⟨hA1, hA2, hδle, by omega⟩

/-- The `A`-moments of an odd-party `AME(2δ + 1, d)` state (`K = 1`, `IsQuditPure Q (δ + 1)`,
`n = 2δ + 1`): for every `s ≤ δ`, `∑_j A_j C(2δ + 1 - j, s) = d^{2(δ - s) + 1} C(2δ + 1, s)`. -/
theorem sum_quditWeightCoeff_mul_choose_of_ame_odd {δ s : ℕ} (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure (δ + 1)) (hn : Fintype.card ι = 2 * δ + 1) (hs : s ≤ δ) :
    ∑ j ∈ range (Fintype.card ι + 1),
        Q.quditWeightCoeff j * ((Fintype.card ι - j).choose s : ℝ) =
      (d : ℝ) ^ (2 * (δ - s) + 1) * ((Fintype.card ι).choose s : ℝ) := by
  have hQ : Q ≠ ⊥ := fun h => by rw [h, finrank_bot] at hK; omega
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have h := Q.quditWeightCoeff_binomialMoment s (by omega)
  rw [hK, Nat.cast_one, mul_one, sum_eq_single 0 (fun j hj hj0 => by
      rw [(hp j (Nat.pos_of_ne_zero hj0) (by have := mem_range.1 hj; omega)).2, zero_mul])
      (fun h0 => absurd (mem_range.2 (Nat.succ_pos s)) h0),
    Q.quditDualWeightCoeff_zero hQ, one_mul, Nat.sub_zero, Nat.sub_zero, ← pow_mul] at h
  have hpow : (d : ℝ) ^ (2 * (Fintype.card ι - s)) =
      (d : ℝ) ^ Fintype.card ι * (d : ℝ) ^ (2 * (δ - s) + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow, mul_assoc] at h
  exact mul_left_cancel₀ (by positivity) h

/-- **Exact closed-form weight enumerator of every odd-party `AME(2δ + 1, d)` state**:
for every `t ≤ δ`,
`A_{2δ + 1 - t} = ∑_{s = t}^{δ} (-1)^{s - t} C(s, t) (d^{2(δ - s) + 1} - 1) C(2δ + 1, s)`. -/
theorem quditWeightCoeff_of_ame_odd {δ : ℕ} (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure (δ + 1)) (hn : Fintype.card ι = 2 * δ + 1) {t : ℕ} (ht : t ≤ δ) :
    Q.quditWeightCoeff (Fintype.card ι - t) =
      ∑ s ∈ Ico t (δ + 1), (-1 : ℝ) ^ (s - t) * (s.choose t : ℝ) *
        (((d : ℝ) ^ (2 * (δ - s) + 1) - 1) * ((Fintype.card ι).choose s : ℝ)) := by
  have hQ : Q ≠ ⊥ := fun h => by rw [h, finrank_bot] at hK; omega
  have h := coeff_eq_of_pure_moments (n := Fintype.card ι) (M := δ + 1) (by omega)
    (Q.quditWeightCoeff_zero hQ) (fun j hj0 hj => (hp j hj0 (by omega)).1)
    (fun s hs => Q.sum_quditWeightCoeff_mul_choose_of_ame_odd hK hp hn (Nat.lt_succ_iff.1 hs))
    (Nat.lt_succ_of_le ht)
  refine h.trans (sum_congr rfl fun s _ => by ring)

/-- **Odd-party `AME(2δ + 1, d)` enumerators and Scott's bound** (Scott, arXiv:quant-ph/0310137,
eq. (36)): every pure state (`K = 1`) on `n = 2δ + 1` qudits of local dimension `d ≥ 2` that is
pure to distance `δ + 1` with `δ ≥ 1` satisfies:
* `A_{δ + 1} = (d - 1) C(2δ + 1, δ)`,
* `A_{δ + 2} = (d - 1)(d² + d - 1 - δ) C(2δ + 1, δ - 1)`,
* `δ ≤ d² + d - 1`, and
* `n = 2δ + 1 ≤ 2(d² + d) - 1`. -/
theorem ame_odd_bounds {δ : ℕ} (hd2 : 2 ≤ d) (hK : finrank ℂ Q = 1) (hδ : 1 ≤ δ)
    (hp : Q.IsQuditPure (δ + 1)) (hn : Fintype.card ι = 2 * δ + 1) :
    Q.quditWeightCoeff (δ + 1) = ((d : ℝ) - 1) * ((2 * δ + 1).choose δ : ℝ) ∧
      Q.quditWeightCoeff (δ + 2) =
        ((d : ℝ) - 1) * ((d : ℝ) ^ 2 + (d : ℝ) - 1 - (δ : ℝ)) *
          ((2 * δ + 1).choose (δ - 1) : ℝ) ∧
      δ ≤ d ^ 2 + d - 1 ∧
      Fintype.card ι ≤ 2 * (d ^ 2 + d) - 1 := by
  have hQ : Q ≠ ⊥ := fun h => by rw [h, finrank_bot] at hK; omega
  have hA1 : Q.quditWeightCoeff (δ + 1) = ((d : ℝ) - 1) * ((2 * δ + 1).choose δ : ℝ) := by
    have h := Q.quditWeightCoeff_of_ame_odd hK hp hn (t := δ) le_rfl
    rw [show Fintype.card ι - δ = δ + 1 by omega, show Ico δ (δ + 1) = {δ} by
      ext x; simp only [mem_Ico, mem_singleton]; omega, sum_singleton, Nat.sub_self, pow_zero,
      one_mul, Nat.choose_self, Nat.cast_one, one_mul, mul_zero, zero_add, pow_one, hn] at h
    exact h
  have hA2 : Q.quditWeightCoeff (δ + 2) =
      ((d : ℝ) - 1) * ((d : ℝ) ^ 2 + (d : ℝ) - 1 - (δ : ℝ)) *
        ((2 * δ + 1).choose (δ - 1) : ℝ) := by
    have h := Q.quditWeightCoeff_of_ame_odd hK hp hn (t := δ - 1) (by omega)
    rw [show Fintype.card ι - (δ - 1) = δ + 2 by omega,
      show Ico (δ - 1) (δ + 1) = {δ - 1, δ} by
        ext x; simp only [mem_Ico, mem_insert, mem_singleton]; omega,
      sum_pair (by omega : δ - 1 ≠ δ), Nat.sub_self, pow_zero, one_mul, Nat.choose_self,
      Nat.cast_one, one_mul, show δ - (δ - 1) = 1 by omega, pow_one, Nat.sub_self,
      show 2 * 1 + 1 = 3 by rfl, mul_zero, zero_add, pow_one, hn] at h
    have hch1 : (δ.choose (δ - 1) : ℝ) = (δ : ℝ) := by
      have : δ.choose (δ - 1) = δ := by
        rw [← Nat.choose_symm (by omega : δ - 1 ≤ δ), show δ - (δ - 1) = 1 by omega,
          Nat.choose_one_right]
      exact_mod_cast this
    have hrel : ((2 * δ + 1).choose δ : ℝ) * (δ : ℝ) =
        ((2 * δ + 1).choose (δ - 1) : ℝ) * ((δ : ℝ) + 2) := by
      have := Nat.choose_succ_right_eq (2 * δ + 1) (δ - 1)
      rw [show δ - 1 + 1 = δ by omega, show 2 * δ + 1 - (δ - 1) = δ + 2 by omega] at this
      exact_mod_cast this
    rw [hch1] at h
    linear_combination h - ((d : ℝ) - 1) * hrel
  have hnn := Q.quditWeightCoeff_nonneg (δ + 2)
  rw [hA2] at hnn
  have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hpos : (0 : ℝ) < ((2 * δ + 1).choose (δ - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hprod : (0 : ℝ) < ((d : ℝ) - 1) * ((2 * δ + 1).choose (δ - 1) : ℝ) :=
    mul_pos (by linarith) hpos
  have hδ_real : (δ : ℝ) ≤ (d : ℝ) ^ 2 + (d : ℝ) - 1 := by nlinarith
  have hδ_nat : δ ≤ d ^ 2 + d - 1 := by
    have hle : (δ : ℝ) ≤ ((d ^ 2 + d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by nlinarith : 1 ≤ d ^ 2 + d), Nat.cast_add, Nat.cast_pow, Nat.cast_one]
      exact hδ_real
    exact_mod_cast hle
  refine ⟨hA1, hA2, hδ_nat, by omega⟩

/-! ### Qudit shadow identities and bounds for quantum MDS codes and AME states -/

/-- Every pure state (`K = 1`) on an odd number `n` of qudits of any dimension `d ≥ 1` has
vanishing zero-th shadow coefficient `Sh_0 = 0`. -/
theorem quditShadowCoeff_zero_of_odd_finrank_one (hK : finrank ℂ Q = 1)
    (hodd : Odd (Fintype.card ι)) : Q.quditShadowCoeff 0 = 0 := by
  have hd : (d : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne d))
  have hsh := Q.quditShadow_macWilliams 0
  simp only [krawtchouk_zero_left, Int.cast_one, mul_one, hK, Nat.cast_one, one_mul] at hsh
  have hAeval : Q.quditWeightEnumerator ((d : ℝ) - 1) (-1) =
      ∑ i ∈ range (Fintype.card ι + 1),
        (-1 : ℝ) ^ i * ((d : ℝ) - 1) ^ (Fintype.card ι - i) * Q.quditWeightCoeff i := by
    rw [quditWeightEnumerator]
    refine sum_congr rfl fun i _ => by ring
  have hmw := Q.quditMacWilliams_enumerator ((d : ℝ) - 1) (-1)
  have hAB : Q.quditDualWeightEnumerator ((d : ℝ) - 1) (-1) =
      Q.quditWeightEnumerator ((d : ℝ) - 1) (-1) := by
    rw [quditDualWeightEnumerator, quditWeightEnumerator]
    exact sum_congr rfl fun j _ => by
      rw [Q.quditWeightCoeff_eq_quditDualWeightCoeff_of_finrank_one hK j]
  rw [hAB, hK, Nat.cast_one, one_mul] at hmw
  have hsc := Q.quditWeightEnumerator_smul (-(d : ℝ)) ((d : ℝ) - 1) (-1)
  have heq1 : (d : ℝ) - 1 + ((d : ℝ) ^ 2 - 1) * (-1) = -(d : ℝ) * ((d : ℝ) - 1) := by ring
  have heq2 : (d : ℝ) - 1 - (-1) = -(d : ℝ) * (-1) := by ring
  rw [heq1, heq2, hsc, hodd.neg_pow] at hmw
  have h0 : Q.quditWeightEnumerator ((d : ℝ) - 1) (-1) = 0 := by
    have hmul : 2 * (d : ℝ) ^ Fintype.card ι * Q.quditWeightEnumerator ((d : ℝ) - 1) (-1) = 0 := by
      linarith
    exact (mul_eq_zero.1 hmul).resolve_left (mul_ne_zero two_ne_zero hd)
  rw [← hAeval, h0] at hsh
  exact (mul_eq_zero.1 hsh).resolve_left hd

/-- **Exact closed-form zero-th shadow coefficient of any saturating pure qudit code**
(Huber–Eltschka–Siewert–Gühne, arXiv:1708.06298): if `Q ≠ ⊥`, `K d^{2δ} = d^n`, `A_j = 0` for
`0 < j ≤ n - δ`, and `B_j = 0` for `0 < j < δ`, then
`d^n Sh_0 = K ((d - 1)^n + (-1)^n ∑_{s < δ} (-1)^s C(n, s) d^s (d^{2(δ - s)} - 1))`. -/
theorem quditShadowCoeff_zero_of_mds_pure {δ : ℕ} (hQ : Q ≠ ⊥) (hδ : δ ≤ Fintype.card ι)
    (hmds : finrank ℂ Q * d ^ (2 * δ) = d ^ Fintype.card ι)
    (hAz : ∀ j, 0 < j → j + δ ≤ Fintype.card ι → Q.quditWeightCoeff j = 0)
    (hBz : ∀ j, 0 < j → j < δ → Q.quditDualWeightCoeff j = 0) :
    (d : ℝ) ^ Fintype.card ι * Q.quditShadowCoeff 0 =
      (finrank ℂ Q : ℝ) *
        (((d : ℝ) - 1) ^ Fintype.card ι +
          (-1 : ℝ) ^ Fintype.card ι *
            ∑ s ∈ range δ, (-1 : ℝ) ^ s * ((Fintype.card ι).choose s : ℝ) *
              (d : ℝ) ^ s * (((d : ℝ) ^ 2) ^ (δ - s) - 1)) := by
  set n := Fintype.card ι with hn
  rw [Q.quditShadow_macWilliams 0]
  congr 1
  simp only [krawtchouk_zero_left, Int.cast_one, mul_one]
  rw [sum_range_eq_add_Ico _ (Nat.succ_pos n)]
  have h0 : (-1 : ℝ) ^ 0 * ((d : ℝ) - 1) ^ (n - 0) * Q.quditWeightCoeff 0 = ((d : ℝ) - 1) ^ n := by
    rw [Q.quditWeightCoeff_zero hQ, pow_zero, one_mul, Nat.sub_zero, mul_one]
  rw [h0]
  congr 1
  have htail : ∑ i ∈ Ico 1 (n + 1), (-1 : ℝ) ^ i * ((d : ℝ) - 1) ^ (n - i) * Q.quditWeightCoeff i =
      ∑ t ∈ range δ, (-1 : ℝ) ^ (n - t) * ((d : ℝ) - 1) ^ t * Q.quditWeightCoeff (n - t) := by
    rw [← sum_subset (s₁ := Ico (n - δ + 1) (n + 1))]
    · refine sum_bij (fun i _ => n - i) (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ h => ?_)
        (fun t ht => ⟨n - t, ?_, by simp only [mem_range] at ht; omega⟩) (fun i hi => ?_)
      · simp only [mem_Ico] at hi; simp only [mem_range]; omega
      · simp only [mem_Ico] at hi₁ hi₂; omega
      · simp only [mem_range] at ht; simp only [mem_Ico]; omega
      · simp only [mem_Ico] at hi
        rw [show n - (n - i) = i by omega]
    · intro i hi; simp only [mem_Ico] at hi ⊢; omega
    · intro i hi hnot
      simp only [mem_Ico] at hi; simp only [mem_Ico, not_and, not_lt] at hnot
      rw [hAz i (by omega) (by omega), mul_zero]
  rw [htail]
  have hsub : ∑ t ∈ range δ, (-1 : ℝ) ^ (n - t) * ((d : ℝ) - 1) ^ t * Q.quditWeightCoeff (n - t) =
      ∑ t ∈ range δ, ∑ s ∈ range δ,
        if t ≤ s then
          (-1 : ℝ) ^ (n - t) * ((d : ℝ) - 1) ^ t *
            ((-1 : ℝ) ^ (s - t) * (s.choose t : ℝ) *
              ((((d : ℝ) ^ 2) ^ (δ - s) - 1) * (n.choose s : ℝ)))
        else 0 := by
    refine sum_congr rfl fun t ht => ?_
    rw [Q.quditWeightCoeff_of_mds_pure hQ hδ hmds hAz hBz (mem_range.1 ht), mul_sum, ← sum_filter]
    refine sum_congr ?_ fun s _ => rfl
    ext s; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [hsub, sum_comm, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hsδ : s < δ := mem_range.1 hs
  rw [← sum_filter, show {t ∈ range δ | t ≤ s} = range (s + 1) by
    ext t; simp only [mem_filter, mem_range]; omega]
  have hterm : ∀ t ∈ range (s + 1),
      (-1 : ℝ) ^ (n - t) * ((d : ℝ) - 1) ^ t *
        ((-1 : ℝ) ^ (s - t) * (s.choose t : ℝ) *
          ((((d : ℝ) ^ 2) ^ (δ - s) - 1) * (n.choose s : ℝ))) =
      (-1 : ℝ) ^ n * (-1 : ℝ) ^ s * (n.choose s : ℝ) * (((d : ℝ) ^ 2) ^ (δ - s) - 1) *
        (((d : ℝ) - 1) ^ t * (s.choose t : ℝ)) := by
    intro t ht
    have hts : t ≤ s := Nat.lt_succ_iff.1 (mem_range.1 ht)
    have hsign : (-1 : ℝ) ^ (n - t) * (-1 : ℝ) ^ (s - t) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ s := by
      have h1 : (-1 : ℝ) ^ (n + s) = (-1 : ℝ) ^ ((n - t) + (s - t)) * ((-1 : ℝ) ^ 2) ^ t := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, mul_one, pow_add, pow_add] at h1
      exact h1.symm
    calc (-1 : ℝ) ^ (n - t) * ((d : ℝ) - 1) ^ t *
            ((-1 : ℝ) ^ (s - t) * (s.choose t : ℝ) *
              ((((d : ℝ) ^ 2) ^ (δ - s) - 1) * (n.choose s : ℝ)))
        = ((-1 : ℝ) ^ (n - t) * (-1 : ℝ) ^ (s - t)) * (n.choose s : ℝ) *
            (((d : ℝ) ^ 2) ^ (δ - s) - 1) * (((d : ℝ) - 1) ^ t * (s.choose t : ℝ)) := by ring
      _ = _ := by rw [hsign]
  rw [sum_congr rfl hterm, ← mul_sum]
  have hbin : ∑ t ∈ range (s + 1), ((d : ℝ) - 1) ^ t * (s.choose t : ℝ) = (d : ℝ) ^ s := by
    have h := add_pow ((d : ℝ) - 1) 1 s
    simp only [one_pow, mul_one, sub_add_cancel] at h
    exact h.symm
  rw [hbin]
  ring

/-- **Qudit shadow bound for distance-2 quantum MDS codes (`δ = 1`)**: every qudit code with
`K ≥ 2`, distance `≥ 2`, and `K d² = d^n` satisfies `(d - 1)^n + (-1)^n (d² - 1) ≥ 0`. For
qubits (`d = 2`) this forces `n` to be even. -/
theorem quditShadow_mds_two (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => ZMod d) Q 2)
    (hmds : finrank ℂ Q * d ^ 2 = d ^ Fintype.card ι) :
    0 ≤ ((d : ℝ) - 1) ^ Fintype.card ι + (-1 : ℝ) ^ Fintype.card ι * ((d : ℝ) ^ 2 - 1) := by
  have hQ : Q ≠ ⊥ := fun h => by rw [h, finrank_bot] at hK; omega
  have hn2 : 2 * 1 + 1 ≤ Fintype.card ι := two_mul_add_one_le_card_of_distGE hK hd
  have hmds' : finrank ℂ Q * d ^ (2 * 1) = d ^ Fintype.card ι := by simpa using hmds
  have hsh := Q.quditShadowCoeff_zero_of_mds_pure hQ (by omega) hmds'
    (fun j hj0 hj => Q.quditWeightCoeff_eq_zero_of_mds hK hd hmds' hj0 hj)
    (fun j hj0 hj => by omega)
  simp only [range_one, sum_singleton, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    one_mul, Nat.sub_zero, pow_one] at hsh
  have hnn : 0 ≤ (d : ℝ) ^ Fintype.card ι * Q.quditShadowCoeff 0 :=
    mul_nonneg (by positivity) (Q.quditShadowCoeff_nonneg 0)
  rw [hsh] at hnn
  have hKpos : (0 : ℝ) < finrank ℂ Q := by exact_mod_cast (by omega : 0 < finrank ℂ Q)
  exact (mul_nonneg_iff_of_pos_left hKpos).1 hnn

/-- **Exact closed-form zero-th shadow coefficient of every even `AME(2δ, d)` state**
(Huber–Eltschka–Siewert–Gühne, arXiv:1708.06298, Theorem 10):
`d^{2δ} Sh_0 = (-1)^δ C(2δ, δ) d^δ + 2 ∑_{s < δ} (-1)^s C(2δ, s) d^{2δ - s} ≥ 0`. -/
theorem quditShadowCoeff_zero_of_ame_even {δ : ℕ} (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure (δ + 1)) (hn : Fintype.card ι = 2 * δ) :
    (d : ℝ) ^ (2 * δ) * Q.quditShadowCoeff 0 =
      (-1 : ℝ) ^ δ * ((2 * δ).choose δ : ℝ) * (d : ℝ) ^ δ +
        2 * ∑ s ∈ range δ, (-1 : ℝ) ^ s * ((2 * δ).choose s : ℝ) * (d : ℝ) ^ (2 * δ - s) := by
  have hQ : Q ≠ ⊥ := fun h => by rw [h, finrank_bot] at hK; omega
  have hmds : finrank ℂ Q * d ^ (2 * δ) = d ^ Fintype.card ι := by rw [hK, hn, one_mul]
  have hsh := Q.quditShadowCoeff_zero_of_mds_pure hQ (by omega) hmds
    (fun j hj0 hj => (hp j hj0 (by omega)).1) (fun j hj0 hj => (hp j hj0 (by omega)).2)
  rw [hn, hK, Nat.cast_one, one_mul, Even.neg_one_pow (even_two_mul δ), one_mul] at hsh
  have hbin : ((d : ℝ) - 1) ^ (2 * δ) =
      ∑ s ∈ range δ, (-1 : ℝ) ^ s * ((2 * δ).choose s : ℝ) * (d : ℝ) ^ (2 * δ - s) +
        (-1 : ℝ) ^ δ * ((2 * δ).choose δ : ℝ) * (d : ℝ) ^ δ +
        ∑ s ∈ range δ, (-1 : ℝ) ^ s * ((2 * δ).choose s : ℝ) * (d : ℝ) ^ s := by
    have hpow := add_pow (-1 : ℝ) (d : ℝ) (2 * δ)
    rw [show (-1 : ℝ) + (d : ℝ) = (d : ℝ) - 1 by ring] at hpow
    rw [hpow, ← sum_range_add_sum_Ico _ (by omega : δ ≤ 2 * δ + 1),
      ← sum_Ico_consecutive _ (by omega : δ ≤ δ + 1) (by omega : δ + 1 ≤ 2 * δ + 1)]
    have hmid : ∑ k ∈ Ico δ (δ + 1), (-1 : ℝ) ^ k * (d : ℝ) ^ (2 * δ - k) * ((2 * δ).choose k : ℝ) =
        (-1 : ℝ) ^ δ * ((2 * δ).choose δ : ℝ) * (d : ℝ) ^ δ := by
      rw [show Ico δ (δ + 1) = {δ} by ext x; simp only [mem_Ico, mem_singleton]; omega,
        sum_singleton, show 2 * δ - δ = δ by omega]
      ring
    have hlo : ∑ k ∈ range δ, (-1 : ℝ) ^ k * (d : ℝ) ^ (2 * δ - k) * ((2 * δ).choose k : ℝ) =
        ∑ s ∈ range δ, (-1 : ℝ) ^ s * ((2 * δ).choose s : ℝ) * (d : ℝ) ^ (2 * δ - s) :=
      sum_congr rfl fun s _ => by ring
    have hhi : ∑ k ∈ Ico (δ + 1) (2 * δ + 1),
        (-1 : ℝ) ^ k * (d : ℝ) ^ (2 * δ - k) * ((2 * δ).choose k : ℝ) =
        ∑ s ∈ range δ, (-1 : ℝ) ^ s * ((2 * δ).choose s : ℝ) * (d : ℝ) ^ s := by
      refine sum_bij (fun k _ => 2 * δ - k) (fun k hk => ?_) (fun k₁ hk₁ k₂ hk₂ h => ?_)
        (fun s hs => ⟨2 * δ - s, ?_, by simp only [mem_range] at hs; omega⟩) (fun k hk => ?_)
      · simp only [mem_Ico] at hk; simp only [mem_range]; omega
      · simp only [mem_Ico] at hk₁ hk₂; omega
      · simp only [mem_range] at hs; simp only [mem_Ico]; omega
      · simp only [mem_Ico] at hk
        have hsym : ((2 * δ).choose k : ℝ) = ((2 * δ).choose (2 * δ - k) : ℝ) := by
          exact_mod_cast (Nat.choose_symm (by omega : k ≤ 2 * δ)).symm
        have hsign : (-1 : ℝ) ^ k = (-1 : ℝ) ^ (2 * δ - k) := by
          have h1 : (-1 : ℝ) ^ (2 * δ) = (-1 : ℝ) ^ k * (-1 : ℝ) ^ (2 * δ - k) := by
            rw [← pow_add, show k + (2 * δ - k) = 2 * δ by omega]
          rw [Even.neg_one_pow (even_two_mul δ)] at h1
          have hsq : (-1 : ℝ) ^ (2 * δ - k) * (-1 : ℝ) ^ (2 * δ - k) = 1 := by
            rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _)]
          linear_combination (-1 : ℝ) ^ (2 * δ - k) * h1.symm - (-1 : ℝ) ^ k * hsq
        rw [hsym, hsign]; ring
    rw [hlo, hmid, hhi]
    ring
  have hsum : ∑ s ∈ range δ, (-1 : ℝ) ^ s * ((2 * δ).choose s : ℝ) * (d : ℝ) ^ s *
        (((d : ℝ) ^ 2) ^ (δ - s) - 1) =
      ∑ s ∈ range δ, (-1 : ℝ) ^ s * ((2 * δ).choose s : ℝ) * (d : ℝ) ^ (2 * δ - s) -
        ∑ s ∈ range δ, (-1 : ℝ) ^ s * ((2 * δ).choose s : ℝ) * (d : ℝ) ^ s := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun s hs => ?_
    have hsδ : s < δ := mem_range.1 hs
    have hpow : (d : ℝ) ^ s * ((d : ℝ) ^ 2) ^ (δ - s) = (d : ℝ) ^ (2 * δ - s) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    linear_combination (-1 : ℝ) ^ s * ((2 * δ).choose s : ℝ) * hpow
  rw [hsh, hbin, hsum]
  ring

/-- **Shadow nonnegativity for even `AME(2δ, d)` states**:
`0 ≤ (-1)^δ C(2δ, δ) d^δ + 2 ∑_{s < δ} (-1)^s C(2δ, s) d^{2δ - s}`. -/
theorem ame_even_shadow_nonneg {δ : ℕ} (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure (δ + 1)) (hn : Fintype.card ι = 2 * δ) :
    0 ≤ (-1 : ℝ) ^ δ * ((2 * δ).choose δ : ℝ) * (d : ℝ) ^ δ +
      2 * ∑ s ∈ range δ, (-1 : ℝ) ^ s * ((2 * δ).choose s : ℝ) * (d : ℝ) ^ (2 * δ - s) := by
  rw [← Q.quditShadowCoeff_zero_of_ame_even hK hp hn]
  exact mul_nonneg (by positivity) (Q.quditShadowCoeff_nonneg 0)

/-! ### Universal local-dimension bounds for `AME(4, d)`, `AME(8, d)`, `AME(12, d)` -/

/-- **No 4-qubit AME state (`AME(4, d) ⇒ 3 ≤ d`)** (Higuchi–Sudbery 2000; Rains 1999):
`d^4 Sh_0 = 2 d² (d - 1)(d - 3) ≥ 0` forces `d ≥ 3` for every `d ≥ 2`. -/
theorem three_le_dim_of_ame_four (hd2 : 2 ≤ d) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure 3) (hn : Fintype.card ι = 4) : 3 ≤ d := by
  have h := Q.ame_even_shadow_nonneg (δ := 2) hK hp hn
  by_contra hlt
  have hd_eq : d = 2 := by omega
  subst hd_eq
  norm_num [sum_range_succ, Nat.choose] at h

/-- **No 8-qubit or 8-qutrit AME state (`AME(8, d) ⇒ 4 ≤ d`)** (Huber–Eltschka–Siewert–Gühne,
arXiv:1708.06298, Theorem 10): `Sh_0 < 0` at `d = 2, 3`, so every `AME(8, d)` state with `d ≥ 2`
requires `d ≥ 4`. -/
theorem four_le_dim_of_ame_eight (hd2 : 2 ≤ d) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure 5) (hn : Fintype.card ι = 8) : 4 ≤ d := by
  have h := Q.ame_even_shadow_nonneg (δ := 4) hK hp hn
  by_contra hlt
  interval_cases d <;> norm_num [sum_range_succ, Nat.choose] at h

/-- **No 12-party AME state in local dimension `d ≤ 4` (`AME(12, d) ⇒ 5 ≤ d`)**
(Huber–Eltschka–Siewert–Gühne, arXiv:1708.06298, Theorem 10): `Sh_0 < 0` at `d = 2, 3, 4`, so
every `AME(12, d)` state with `d ≥ 2` requires `d ≥ 5`. -/
theorem five_le_dim_of_ame_twelve (hd2 : 2 ≤ d) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure 7) (hn : Fintype.card ι = 12) : 5 ≤ d := by
  have h := Q.ame_even_shadow_nonneg (δ := 6) hK hp hn
  by_contra hlt
  interval_cases d <;> norm_num [sum_range_succ, Nat.choose] at h

end Moments

/-! ### Complete LP+shadow classifications for qubit `AME(n, 2)` and even qutrit `AME(2δ, 3)` -/

section ConcreteAME

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **No 9-qubit AME state (`AME(9, 2)`)**: the unique weight enumerator
`(1,0,0,0,0,126,84,108,171,22)` has `2^9 Sh_1 = -1152 < 0` (Rains 1999; Scott 2004, Section V). -/
theorem not_ame_nine_qubit (Q : QCode (ι → ZMod 2)) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure 5) (hn : Fintype.card ι = 9) : False := by
  have hQ : Q ≠ ⊥ := fun h => by rw [h, finrank_bot] at hK; omega
  have hlp := Q.quditShadow_lp hQ 1
  rw [hn] at hlp
  have h0 : Q.quditWeightCoeff 0 = 1 := Q.quditWeightCoeff_zero hQ
  have hz : ∀ j ∈ ({1, 2, 3, 4} : Finset ℕ), Q.quditWeightCoeff j = 0 := fun j hj => by
    simp only [mem_insert, mem_singleton] at hj
    exact (hp j (by omega) (by omega)).1
  have hval : ∀ t ≤ 4, Q.quditWeightCoeff (9 - t) =
      ∑ s ∈ Ico t 5, (-1 : ℝ) ^ (s - t) * (s.choose t : ℝ) *
        (((2 : ℝ) ^ (2 * (4 - s) + 1) - 1) * ((9 : ℕ).choose s : ℝ)) := fun t ht => by
    have := Q.quditWeightCoeff_of_ame_odd (δ := 4) hK hp hn ht
    rwa [hn] at this
  have h5 : Q.quditWeightCoeff 5 = 126 := by
    have := hval 4 (by omega); norm_num [Finset.sum_Ico_succ_top, Nat.choose] at this; exact this
  have h6 : Q.quditWeightCoeff 6 = 84 := by
    have := hval 3 (by omega); norm_num [Finset.sum_Ico_succ_top, Nat.choose] at this; exact this
  have h7 : Q.quditWeightCoeff 7 = 108 := by
    have := hval 2 (by omega); norm_num [Finset.sum_Ico_succ_top, Nat.choose] at this; exact this
  have h8 : Q.quditWeightCoeff 8 = 171 := by
    have := hval 1 (by omega); norm_num [Finset.sum_Ico_succ_top, Nat.choose] at this; exact this
  have h9 : Q.quditWeightCoeff 9 = 22 := by
    have := hval 0 (by omega)
    norm_num [Finset.sum_Ico_succ_top, sum_range_succ, Nat.choose] at this
    exact this
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, show 2 ^ 2 - 1 = 3 by rfl,
    h0, hz 1 (by simp), hz 2 (by simp), hz 3 (by simp), hz 4 (by simp), h5, h6, h7, h8, h9] at hlp
  norm_num [krawtchouk, sum_range_succ, Nat.choose] at hlp

/-- **No 11-qubit AME state (`AME(11, 2)`)**: the unique weight enumerator
`(1,0,0,0,0,0,462,0,495,880,66,144)` has `2^11 Sh_3 = -42240 < 0` (Rains 1999; Scott 2004). -/
theorem not_ame_eleven_qubit (Q : QCode (ι → ZMod 2)) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure 6) (hn : Fintype.card ι = 11) : False := by
  have hQ : Q ≠ ⊥ := fun h => by rw [h, finrank_bot] at hK; omega
  have hlp := Q.quditShadow_lp hQ 3
  rw [hn] at hlp
  have h0 : Q.quditWeightCoeff 0 = 1 := Q.quditWeightCoeff_zero hQ
  have hz : ∀ j ∈ ({1, 2, 3, 4, 5} : Finset ℕ), Q.quditWeightCoeff j = 0 := fun j hj => by
    simp only [mem_insert, mem_singleton] at hj
    exact (hp j (by omega) (by omega)).1
  have hval : ∀ t ≤ 5, Q.quditWeightCoeff (11 - t) =
      ∑ s ∈ Ico t 6, (-1 : ℝ) ^ (s - t) * (s.choose t : ℝ) *
        (((2 : ℝ) ^ (2 * (5 - s) + 1) - 1) * ((11 : ℕ).choose s : ℝ)) := fun t ht => by
    have := Q.quditWeightCoeff_of_ame_odd (δ := 5) hK hp hn ht
    rwa [hn] at this
  have h6 : Q.quditWeightCoeff 6 = 462 := by
    have := hval 5 (by omega); norm_num [Finset.sum_Ico_succ_top, Nat.choose] at this; exact this
  have h7 : Q.quditWeightCoeff 7 = 0 := by
    have := hval 4 (by omega); norm_num [Finset.sum_Ico_succ_top, Nat.choose] at this; exact this
  have h8 : Q.quditWeightCoeff 8 = 495 := by
    have := hval 3 (by omega); norm_num [Finset.sum_Ico_succ_top, Nat.choose] at this; exact this
  have h9 : Q.quditWeightCoeff 9 = 880 := by
    have := hval 2 (by omega); norm_num [Finset.sum_Ico_succ_top, Nat.choose] at this; exact this
  have h10 : Q.quditWeightCoeff 10 = 66 := by
    have := hval 1 (by omega); norm_num [Finset.sum_Ico_succ_top, Nat.choose] at this; exact this
  have h11 : Q.quditWeightCoeff 11 = 144 := by
    have := hval 0 (by omega)
    norm_num [Finset.sum_Ico_succ_top, sum_range_succ, Nat.choose] at this
    exact this
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, show 2 ^ 2 - 1 = 3 by rfl,
    h0, hz 1 (by simp), hz 2 (by simp), hz 3 (by simp), hz 4 (by simp), hz 5 (by simp),
    h6, h7, h8, h9, h10, h11] at hlp
  norm_num [krawtchouk, sum_range_succ, Nat.choose] at hlp

/-- **Complete LP+shadow classification of qubit `AME(n, 2)` states** (Rains 1999; Scott 2004,
Section V): every pure state on `n` qubits that is pure to distance `⌊n / 2⌋ + 1` satisfies
`n ≤ 7` and `n ≠ 4` (leaving only `n ∈ {0, 1, 2, 3, 5, 6, 7}`). -/
theorem qubit_ame_card_bounds (Q : QCode (ι → ZMod 2)) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure (Fintype.card ι / 2 + 1)) :
    Fintype.card ι ≤ 7 ∧ Fintype.card ι ≠ 4 := by
  rcases Nat.even_or_odd' (Fintype.card ι) with ⟨δ, heven | hodd⟩
  · have hdiv : Fintype.card ι / 2 = δ := by omega
    rw [hdiv] at hp
    rcases Nat.lt_or_ge δ 2 with hδ | hδ
    · omega
    · have hle := (Q.ame_even_bounds le_rfl hK hδ hp heven).2.2.1
      have hne4 : Fintype.card ι ≠ 4 := fun h4 => by
        have := Q.three_le_dim_of_ame_four le_rfl hK (by rwa [show δ = 2 by omega] at hp) h4
        omega
      exact ⟨by omega, hne4⟩
  · have hdiv : Fintype.card ι / 2 = δ := by omega
    rw [hdiv] at hp
    rcases Nat.lt_or_ge δ 1 with hδ | hδ
    · omega
    · have hle := (Q.ame_odd_bounds le_rfl hK hδ hp hodd).2.2.1
      have hne4 : Fintype.card ι ≠ 4 := by omega
      rcases Nat.lt_or_ge δ 4 with hlt4 | hge4
      · exact ⟨by omega, hne4⟩
      · have hcases : δ = 4 ∨ δ = 5 := by omega
        rcases hcases with rfl | rfl
        · exact (not_ame_nine_qubit Q hK hp hodd).elim
        · exact (not_ame_eleven_qubit Q hK hp hodd).elim

/-- **Complete LP+shadow classification of even qutrit `AME(2δ, 3)` states**
(Huber–Eltschka–Siewert–Gühne, arXiv:1708.06298, Theorem 10 & Table 2): every pure state on
`n = 2δ` qutrits that is pure to distance `δ + 1` satisfies `n ∈ {0, 2, 4, 6, 10, 14}`
(ruling out `n = 8, 12, 16` via `Sh_0 < 0` and all `n ≥ 18` via `A_{δ + 2} < 0`). -/
theorem qutrit_ame_even_card_bounds (Q : QCode (ι → ZMod 3)) {δ : ℕ} (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure (δ + 1)) (hn : Fintype.card ι = 2 * δ) :
    Fintype.card ι = 0 ∨ Fintype.card ι = 2 ∨ Fintype.card ι = 4 ∨
      Fintype.card ι = 6 ∨ Fintype.card ι = 10 ∨ Fintype.card ι = 14 := by
  rcases Nat.lt_or_ge δ 2 with hδ | hδ
  · omega
  · have hle := (Q.ame_even_bounds (by decide) hK hδ hp hn).2.2.1
    have hne8 : δ ≠ 4 := fun h4 => by
      subst h4
      have := Q.four_le_dim_of_ame_eight (by decide) hK hp hn
      omega
    have hne12 : δ ≠ 6 := fun h6 => by
      subst h6
      have := Q.five_le_dim_of_ame_twelve (by decide) hK hp hn
      omega
    have hne16 : δ ≠ 8 := fun h8 => by
      subst h8
      have hsh := Q.ame_even_shadow_nonneg (δ := 8) hK hp hn
      norm_num [sum_range_succ, Nat.choose] at hsh
    omega

end ConcreteAME

end QCode
