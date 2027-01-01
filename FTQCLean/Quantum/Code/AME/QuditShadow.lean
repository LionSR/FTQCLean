/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.AME.QuantumMDSQudit

/-!
# Higher-Weight Qudit Shadow Bounds (`Sh_1`) for Odd `AME(2δ + 1, d)` States

For every odd-party `AME(2δ + 1, d)` state (`K = 1`, `IsQuditPure (δ + 1)`, `n = 2δ + 1`), the
zero-th shadow coefficient vanishes identically (`QCode.quditShadowCoeff_zero_of_odd_finrank_one`),
so `Sh_0 ≥ 0` imposes no constraint on odd `n`. The first higher-weight shadow coefficient `Sh_1`
is therefore the leading shadow obstruction for odd `AME(2δ + 1, d)` states across all local
dimensions `d ≥ 2`.

## Main results

* `QCode.quditShadowCoeff_one_of_ame_odd`: **exact closed-form first shadow coefficient** of every
  odd-party `AME(2δ + 1, d)` state at arbitrary local dimension `d ≥ 2`:
  `d^{2δ + 1} Sh_1 = d² (d - 1) [(2δ + 1)(1 - d)^{2δ} + ∑_{s=1}^δ s C(2δ+1, s) (-d)^{s-1} ...]`
  (see theorem statement for the exact sum).
* `QCode.ame_odd_shadow_one_nonneg`: nonnegativity of the bracketed polynomial for every `d ≥ 2`
  and `δ ≥ 1`.
* Universal odd-length local-dimension lower bounds (`d ≥ 2`):
  `QCode.three_le_dim_of_ame_nine` (`AME(9, d) → 3 ≤ d`),
  `QCode.four_le_dim_of_ame_thirteen` (`AME(13, d) → 4 ≤ d`),
  `QCode.four_le_dim_of_ame_seventeen` (`AME(17, d) → 4 ≤ d`),
  `QCode.four_le_dim_of_ame_twentyOne` (`AME(21, d) → 4 ≤ d`),
  `QCode.five_le_dim_of_ame_twentyFive` (`AME(25, d) → 5 ≤ d`),
  `QCode.five_le_dim_of_ame_twentyNine` (`AME(29, d) → 5 ≤ d`),
  `QCode.five_le_dim_of_ame_thirtyThree` (`AME(33, d) → 5 ≤ d`),
  `QCode.five_le_dim_of_ame_thirtySeven` (`AME(37, d) → 5 ≤ d`).
* `QCode.qutrit_ame_card_bounds`: **complete LP+shadow classification of ALL qutrit `AME(n, 3)`
  states (even and odd)** — every pure qutrit `AME(n, 3)` state satisfies
  `n ∈ {0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 19, 23}` (ruling out `8, 12, 13, 16, 17, 18, 20,
  21, 22` and all `n ≥ 24`, matching Huber–Eltschka–Siewert–Gühne 2018, Table 2).
* `QCode.ququart_ame_card_bounds`: **complete LP+shadow classification of ALL ququart `AME(n, 4)`
  states (even and odd)** — every pure ququart `AME(n, 4)` state satisfies `n ≤ 39` and
  `n ∉ {12, 16, 20, 24, 25, 28, 29, 32, 33, 34, 36, 37, 38}`.

## References

* E. M. Rains, *Quantum shadow enumerators*, IEEE Trans. Inform. Theory 45 (1999), 2361–2366.
* F. Huber, C. Eltschka, J. Siewert, and O. Gühne, *Bounds on absolutely maximally entangled
  states from shadow inequalities, and the quantum MacWilliams identity*, J. Phys. A 51 (2018),
  175301, arXiv:1708.06298, Theorem 10 & Table 2.
* F. Huber and M. Grassl, *Quantum Codes of Maximal Distance and Highly Entangled Subspaces*,
  Quantum 4, 284 (2020), arXiv:1907.07733, Table 1.
-/

open Finset Module
open scoped BigOperators

namespace QCode

section OddShadowOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} [NeZero d] (Q : QCode (ι → ZMod d))

/-- Binomial derivative identity:
`∑_{s = 1}^{m} s * C(m, s) * (-x)^{s - 1} = m * (1 - x)^{m - 1}` for every `m : ℕ`, `x : ℝ`. -/
private theorem sum_mul_choose_neg_pow (m : ℕ) (x : ℝ) :
    ∑ s ∈ Icc 1 m, (s : ℝ) * (m.choose s : ℝ) * (-x) ^ (s - 1) =
      (m : ℝ) * (1 - x) ^ (m - 1) := by
  cases m with
  | zero => simp
  | succ m =>
    have hbij : ∑ s ∈ Icc 1 (m + 1), (s : ℝ) * ((m + 1).choose s : ℝ) * (-x) ^ (s - 1) =
        ∑ r ∈ range (m + 1), ((m + 1 : ℕ) : ℝ) * (m.choose r : ℝ) * (-x) ^ r := by
      refine sum_bij (fun s _ => s - 1)
        (fun s hs => by simp only [mem_Icc] at hs; simp only [mem_range]; omega)
        (fun s₁ hs₁ s₂ hs₂ h => by simp only [mem_Icc] at hs₁ hs₂; omega)
        (fun r hr => ⟨r + 1, by simp only [mem_range] at hr; simp only [mem_Icc]; omega, by omega⟩)
        (fun s hs => ?_)
      simp only [mem_Icc] at hs
      have hsucc : s = (s - 1) + 1 := by omega
      have hch : (s : ℕ) * (m + 1).choose s = (m + 1) * m.choose (s - 1) := by
        have h1 := Nat.add_one_mul_choose_eq m (s - 1)
        rw [← hsucc] at h1
        linarith
      have hchR : (s : ℝ) * ((m + 1).choose s : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (m.choose (s - 1) : ℝ) := by
        exact_mod_cast hch
      rw [hchR]
    rw [hbij, show m + 1 - 1 = m by omega]
    have hpow := add_pow (-x) (1 : ℝ) m
    rw [show -x + 1 = 1 - x by ring] at hpow
    rw [hpow, mul_sum]
    refine sum_congr rfl fun r _ => by ring

/-- Weighted binomial derivative identity:
`-(m : ℝ) * (1 - x) ^ m = (x - 1) * ∑ s ∈ Icc 1 m, s * C(m, s) * (-x)^{s - 1}` for every `m`. -/
private theorem neg_mul_one_sub_pow (m : ℕ) (x : ℝ) :
    -(m : ℝ) * (1 - x) ^ m =
      (x - 1) * ∑ s ∈ Icc 1 m, (s : ℝ) * (m.choose s : ℝ) * (-x) ^ (s - 1) := by
  rw [sum_mul_choose_neg_pow]
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, pow_succ]
    ring

/-- Explicit linear form of the degree-1 Krawtchouk polynomial:
`K_1(i; n, m + 1) = (m + 1) * (n - i) - n` for `i ≤ n`. -/
private theorem krawtchouk_one_cast {m n i : ℕ} (hi : i ≤ n) :
    (krawtchouk m n 1 i : ℝ) = ((m : ℝ) + 1) * ((n - i : ℕ) : ℝ) - (n : ℝ) := by
  simp only [krawtchouk, sum_range_succ, range_zero, sum_empty, zero_add,
    Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right,
    mul_one, one_mul, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  have hsub : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub hi
  rw [hsub]
  ring

/-- **Exact closed-form first shadow coefficient `Sh_1` of every odd-party `AME(2δ + 1, d)` state**:
for any `d ≥ 2`, `δ ≥ 1`, and any `AME(2δ + 1, d)` state `Q`, expresses `d^{2δ + 1} Sh_1` as
`d² (d - 1)` times an explicit alternating binomial polynomial in `d`. -/
theorem quditShadowCoeff_one_of_ame_odd {δ : ℕ} (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure (δ + 1)) (hn : Fintype.card ι = 2 * δ + 1) :
    (d : ℝ) ^ (2 * δ + 1) * Q.quditShadowCoeff 1 =
      (d : ℝ) ^ 2 * ((d : ℝ) - 1) *
        (((2 * δ + 1 : ℕ) : ℝ) * (1 - (d : ℝ)) ^ (2 * δ) +
          ∑ s ∈ Icc 1 δ, (s : ℝ) * ((2 * δ + 1).choose s : ℝ) *
            (-(d : ℝ)) ^ (s - 1) * ((d : ℝ) ^ (2 * (δ - s) + 1) - 1)) := by
  have hQ : Q ≠ ⊥ := fun h => by rw [h, finrank_bot] at hK; omega
  have hodd : Odd (Fintype.card ι) := ⟨δ, hn⟩
  have hsh0_zero : Q.quditShadowCoeff 0 = 0 :=
    Q.quditShadowCoeff_zero_of_odd_finrank_one hK hodd
  have hmac0 := Q.quditShadow_macWilliams 0
  rw [hsh0_zero, mul_zero, hK, Nat.cast_one, one_mul, hn] at hmac0
  simp only [krawtchouk_zero_left, Int.cast_one, mul_one] at hmac0
  have hsum0 : ∑ i ∈ range (2 * δ + 1 + 1),
      (-1 : ℝ) ^ i * ((d : ℝ) - 1) ^ (2 * δ + 1 - i) * Q.quditWeightCoeff i = 0 :=
    hmac0.symm
  have hmac1 := Q.quditShadow_macWilliams 1
  rw [hK, Nat.cast_one, one_mul, hn] at hmac1
  have hd2_ge : 1 ≤ d ^ 2 := by
    have : 1 ≤ d := NeZero.one_le
    nlinarith
  have hd2_sub : ((d ^ 2 - 1 : ℕ) : ℝ) + 1 = (d : ℝ) ^ 2 := by
    rw [Nat.cast_sub hd2_ge, Nat.cast_pow, Nat.cast_one]
    ring
  have hstep1 : (d : ℝ) ^ (2 * δ + 1) * Q.quditShadowCoeff 1 =
      (d : ℝ) ^ 2 * ∑ i ∈ range (2 * δ + 1 + 1),
        (-1 : ℝ) ^ i * ((d : ℝ) - 1) ^ (2 * δ + 1 - i) *
          ((2 * δ + 1 - i : ℕ) : ℝ) * Q.quditWeightCoeff i := by
    rw [hmac1]
    have hsplit : ∑ i ∈ range (2 * δ + 1 + 1),
          (-1 : ℝ) ^ i * ((d : ℝ) - 1) ^ (2 * δ + 1 - i) *
            (krawtchouk (d ^ 2 - 1) (2 * δ + 1) 1 i : ℝ) * Q.quditWeightCoeff i =
        (d : ℝ) ^ 2 * (∑ i ∈ range (2 * δ + 1 + 1),
            (-1 : ℝ) ^ i * ((d : ℝ) - 1) ^ (2 * δ + 1 - i) *
              ((2 * δ + 1 - i : ℕ) : ℝ) * Q.quditWeightCoeff i) -
        ((2 * δ + 1 : ℕ) : ℝ) * (∑ i ∈ range (2 * δ + 1 + 1),
            (-1 : ℝ) ^ i * ((d : ℝ) - 1) ^ (2 * δ + 1 - i) * Q.quditWeightCoeff i) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hile : i ≤ 2 * δ + 1 := Nat.lt_succ_iff.1 (mem_range.1 hi)
      rw [krawtchouk_one_cast hile, hd2_sub]
      ring
    rw [hsplit, hsum0, mul_zero, sub_zero]
  rw [hstep1]
  -- Expand each `(-1)^i (d - 1)^{n - i} (n - i)` using `neg_mul_one_sub_pow`.
  have hterm : ∀ i ∈ range (2 * δ + 1 + 1),
      (-1 : ℝ) ^ i * ((d : ℝ) - 1) ^ (2 * δ + 1 - i) *
        ((2 * δ + 1 - i : ℕ) : ℝ) * Q.quditWeightCoeff i =
      ((d : ℝ) - 1) * ∑ s ∈ Icc 1 (2 * δ + 1),
        (s : ℝ) * (-(d : ℝ)) ^ (s - 1) *
          (Q.quditWeightCoeff i * ((2 * δ + 1 - i).choose s : ℝ)) := by
    intro i hi
    have hile : i ≤ 2 * δ + 1 := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hsign : (-1 : ℝ) ^ i * ((d : ℝ) - 1) ^ (2 * δ + 1 - i) =
        -(1 - (d : ℝ)) ^ (2 * δ + 1 - i) := by
      have h1 : (1 - (d : ℝ)) ^ (2 * δ + 1 - i) =
          (-1 : ℝ) ^ (2 * δ + 1 - i) * ((d : ℝ) - 1) ^ (2 * δ + 1 - i) := by
        rw [← mul_pow]; congr 1; ring
      have h2 : (-1 : ℝ) ^ i * (-1 : ℝ) ^ (2 * δ + 1 - i) = -1 := by
        rw [← pow_add, show i + (2 * δ + 1 - i) = 2 * δ + 1 by omega]
        exact (Odd.neg_one_pow ⟨δ, rfl⟩)
      have hsq : (-1 : ℝ) ^ (2 * δ + 1 - i) * (-1 : ℝ) ^ (2 * δ + 1 - i) = 1 := by
        rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _)]
      calc (-1 : ℝ) ^ i * ((d : ℝ) - 1) ^ (2 * δ + 1 - i)
          = (-1 : ℝ) ^ i * (((-1 : ℝ) ^ (2 * δ + 1 - i) * (-1 : ℝ) ^ (2 * δ + 1 - i)) *
              ((d : ℝ) - 1) ^ (2 * δ + 1 - i)) := by rw [hsq, one_mul]
        _ = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ (2 * δ + 1 - i)) *
              ((-1 : ℝ) ^ (2 * δ + 1 - i) * ((d : ℝ) - 1) ^ (2 * δ + 1 - i)) := by ring
        _ = -(1 - (d : ℝ)) ^ (2 * δ + 1 - i) := by rw [h2, ← h1]; ring
    have hext : ∑ s ∈ Icc 1 (2 * δ + 1),
          (s : ℝ) * ((2 * δ + 1 - i).choose s : ℝ) * (-(d : ℝ)) ^ (s - 1) =
        ∑ s ∈ Icc 1 (2 * δ + 1 - i),
          (s : ℝ) * ((2 * δ + 1 - i).choose s : ℝ) * (-(d : ℝ)) ^ (s - 1) := by
      refine (sum_subset (Icc_subset_Icc_right (by omega)) fun s hs hnot => ?_).symm
      simp only [mem_Icc] at hs hnot
      have hgt : 2 * δ + 1 - i < s := by omega
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero, zero_mul]
    calc (-1 : ℝ) ^ i * ((d : ℝ) - 1) ^ (2 * δ + 1 - i) *
            ((2 * δ + 1 - i : ℕ) : ℝ) * Q.quditWeightCoeff i
        = (-((2 * δ + 1 - i : ℕ) : ℝ) * (1 - (d : ℝ)) ^ (2 * δ + 1 - i)) *
            Q.quditWeightCoeff i := by rw [hsign]; ring
      _ = ((d : ℝ) - 1) * (∑ s ∈ Icc 1 (2 * δ + 1 - i),
            (s : ℝ) * ((2 * δ + 1 - i).choose s : ℝ) * (-(d : ℝ)) ^ (s - 1)) *
            Q.quditWeightCoeff i := by rw [neg_mul_one_sub_pow]
      _ = ((d : ℝ) - 1) * (∑ s ∈ Icc 1 (2 * δ + 1),
            (s : ℝ) * ((2 * δ + 1 - i).choose s : ℝ) * (-(d : ℝ)) ^ (s - 1)) *
            Q.quditWeightCoeff i := by rw [hext]
      _ = ((d : ℝ) - 1) * ∑ s ∈ Icc 1 (2 * δ + 1),
            (s : ℝ) * (-(d : ℝ)) ^ (s - 1) *
              (Q.quditWeightCoeff i * ((2 * δ + 1 - i).choose s : ℝ)) := by
            rw [mul_assoc, sum_mul]
            congr 1
            refine sum_congr rfl fun s _ => by ring
  rw [sum_congr rfl hterm, ← mul_sum, sum_comm, ← mul_assoc]
  congr 1
  -- Evaluate the inner binomial moment for every `s ∈ Icc 1 (2δ + 1)`.
  have hinner : ∀ s ∈ Icc 1 (2 * δ + 1),
      ∑ i ∈ range (2 * δ + 1 + 1),
        (s : ℝ) * (-(d : ℝ)) ^ (s - 1) *
          (Q.quditWeightCoeff i * ((2 * δ + 1 - i).choose s : ℝ)) =
      (s : ℝ) * ((2 * δ + 1).choose s : ℝ) * (-(d : ℝ)) ^ (s - 1) +
        if s ≤ δ then
          (s : ℝ) * ((2 * δ + 1).choose s : ℝ) * (-(d : ℝ)) ^ (s - 1) *
            ((d : ℝ) ^ (2 * (δ - s) + 1) - 1)
        else 0 := by
    intro s hs
    rw [← mul_sum]
    by_cases hsδ : s ≤ δ
    · have hmom := Q.sum_quditWeightCoeff_mul_choose_of_ame_odd hK hp hn hsδ
      rw [hn] at hmom
      rw [hmom]
      simp only [hsδ, ↓reduceIte]
      ring
    · have hmom : ∑ i ∈ range (2 * δ + 1 + 1),
          Q.quditWeightCoeff i * ((2 * δ + 1 - i).choose s : ℝ) =
          ((2 * δ + 1).choose s : ℝ) := by
        rw [sum_eq_single 0]
        · rw [Q.quditWeightCoeff_zero hQ, one_mul, Nat.sub_zero]
        · intro i hi hi0
          have hile : i ≤ 2 * δ + 1 := Nat.lt_succ_iff.1 (mem_range.1 hi)
          by_cases hiδ : i ≤ δ
          · rw [(hp i (Nat.pos_of_ne_zero hi0) (by omega)).1, zero_mul]
          · have hlt : 2 * δ + 1 - i < s := by omega
            rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
        · intro h0; exact absurd (mem_range.2 (Nat.succ_pos _)) h0
      rw [hmom]
      simp only [hsδ, ↓reduceIte]
      ring
  rw [sum_congr rfl hinner, sum_add_distrib, sum_mul_choose_neg_pow, Nat.add_sub_cancel]
  congr 1
  rw [← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext s
  simp only [mem_filter, mem_Icc]
  omega

/-- **First shadow inequality for odd `AME(2δ + 1, d)` states (`d ≥ 2`):**
`0 ≤ (2δ + 1)(1 - d)^{2δ} + ∑_{s=1}^δ s C(2δ + 1, s) (-d)^{s - 1} (d^{2(δ - s) + 1} - 1)`. -/
theorem ame_odd_shadow_one_nonneg {δ : ℕ} (hd2 : 2 ≤ d) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure (δ + 1)) (hn : Fintype.card ι = 2 * δ + 1) :
    0 ≤ ((2 * δ + 1 : ℕ) : ℝ) * (1 - (d : ℝ)) ^ (2 * δ) +
      ∑ s ∈ Icc 1 δ, (s : ℝ) * ((2 * δ + 1).choose s : ℝ) *
        (-(d : ℝ)) ^ (s - 1) * ((d : ℝ) ^ (2 * (δ - s) + 1) - 1) := by
  have hsh : 0 ≤ (d : ℝ) ^ (2 * δ + 1) * Q.quditShadowCoeff 1 :=
    mul_nonneg (by positivity) (Q.quditShadowCoeff_nonneg 1)
  rw [Q.quditShadowCoeff_one_of_ame_odd hK hp hn] at hsh
  have hpos : (0 : ℝ) < (d : ℝ) ^ 2 * ((d : ℝ) - 1) := by
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    nlinarith
  exact (mul_nonneg_iff_of_pos_left hpos).1 hsh

/-! ### Universal odd-length local-dimension lower bounds from `Sh_1 ≥ 0` -/

/-- **`AME(9, d) ⇒ 3 ≤ d`** (`Sh_1 < 0` at `d = 2`). -/
theorem three_le_dim_of_ame_nine (hd2 : 2 ≤ d) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure 5) (hn : Fintype.card ι = 9) : 3 ≤ d := by
  have h := Q.ame_odd_shadow_one_nonneg (δ := 4) hd2 hK hp hn
  by_contra hlt
  have hd_eq : d = 2 := by omega
  subst hd_eq
  norm_num [Finset.sum_Icc_succ_top, Nat.choose] at h

/-- **`AME(13, d) ⇒ 4 ≤ d`** (`Sh_1 < 0` at `d = 2, 3`, ruling out `AME(13, 3)`). -/
theorem four_le_dim_of_ame_thirteen (hd2 : 2 ≤ d) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure 7) (hn : Fintype.card ι = 13) : 4 ≤ d := by
  have h := Q.ame_odd_shadow_one_nonneg (δ := 6) hd2 hK hp hn
  by_contra hlt
  have hcases : d = 2 ∨ d = 3 := by omega
  rcases hcases with rfl | rfl <;> norm_num [Finset.sum_Icc_succ_top, Nat.choose] at h

/-- **`AME(17, d) ⇒ 4 ≤ d`** (`Sh_1 < 0` at `d = 2, 3`, ruling out `AME(17, 3)`). -/
theorem four_le_dim_of_ame_seventeen (hd2 : 2 ≤ d) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure 9) (hn : Fintype.card ι = 17) : 4 ≤ d := by
  have h := Q.ame_odd_shadow_one_nonneg (δ := 8) hd2 hK hp hn
  by_contra hlt
  have hcases : d = 2 ∨ d = 3 := by omega
  rcases hcases with rfl | rfl <;> norm_num [Finset.sum_Icc_succ_top, Nat.choose] at h

/-- **`AME(21, d) ⇒ 4 ≤ d`** (`Sh_1 < 0` at `d = 2, 3`, ruling out `AME(21, 3)`). -/
theorem four_le_dim_of_ame_twentyOne (hd2 : 2 ≤ d) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure 11) (hn : Fintype.card ι = 21) : 4 ≤ d := by
  have h := Q.ame_odd_shadow_one_nonneg (δ := 10) hd2 hK hp hn
  by_contra hlt
  have hcases : d = 2 ∨ d = 3 := by omega
  rcases hcases with rfl | rfl <;> norm_num [Finset.sum_Icc_succ_top, Nat.choose] at h

/-- **`AME(25, d) ⇒ 5 ≤ d`** (`Sh_1 < 0` at `d = 2, 3, 4`, ruling out `AME(25, 4)`). -/
theorem five_le_dim_of_ame_twentyFive (hd2 : 2 ≤ d) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure 13) (hn : Fintype.card ι = 25) : 5 ≤ d := by
  have h := Q.ame_odd_shadow_one_nonneg (δ := 12) hd2 hK hp hn
  by_contra hlt
  have hcases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases hcases with rfl | rfl | rfl <;> norm_num [Finset.sum_Icc_succ_top, Nat.choose] at h

/-- **`AME(29, d) ⇒ 5 ≤ d`** (`Sh_1 < 0` at `d = 2, 3, 4`, ruling out `AME(29, 4)`). -/
theorem five_le_dim_of_ame_twentyNine (hd2 : 2 ≤ d) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure 15) (hn : Fintype.card ι = 29) : 5 ≤ d := by
  have h := Q.ame_odd_shadow_one_nonneg (δ := 14) hd2 hK hp hn
  by_contra hlt
  have hcases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases hcases with rfl | rfl | rfl <;> norm_num [Finset.sum_Icc_succ_top, Nat.choose] at h

/-- **`AME(33, d) ⇒ 5 ≤ d`** (`Sh_1 < 0` at `d = 2, 3, 4`, ruling out `AME(33, 4)`). -/
theorem five_le_dim_of_ame_thirtyThree (hd2 : 2 ≤ d) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure 17) (hn : Fintype.card ι = 33) : 5 ≤ d := by
  have h := Q.ame_odd_shadow_one_nonneg (δ := 16) hd2 hK hp hn
  by_contra hlt
  have hcases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases hcases with rfl | rfl | rfl <;> norm_num [Finset.sum_Icc_succ_top, Nat.choose] at h

/-- **`AME(37, d) ⇒ 5 ≤ d`** (`Sh_1 < 0` at `d = 2, 3, 4`, ruling out `AME(37, 4)`). -/
theorem five_le_dim_of_ame_thirtySeven (hd2 : 2 ≤ d) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure 19) (hn : Fintype.card ι = 37) : 5 ≤ d := by
  have h := Q.ame_odd_shadow_one_nonneg (δ := 18) hd2 hK hp hn
  by_contra hlt
  have hcases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases hcases with rfl | rfl | rfl <;> norm_num [Finset.sum_Icc_succ_top, Nat.choose] at h

/-! ### Complete LP+shadow classifications of all qutrit `AME(n, 3)` and ququart `AME(n, 4)` -/

/-- **Complete LP+shadow classification of ALL qutrit `AME(n, 3)` states (even and odd)**
(Huber–Eltschka–Siewert–Gühne, arXiv:1708.06298, Theorem 10 & Table 2):
every pure state on `n` qutrits pure to distance `⌊n / 2⌋ + 1` satisfies
`n ∈ {0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 19, 23}` (ruling out `8, 12, 16` via `Sh_0 < 0`,
`13, 17, 21` via `Sh_1 < 0`, and all other `n ≥ 18` via `A_{⌊n/2⌋ + 2} < 0`). -/
theorem qutrit_ame_card_bounds (Q : QCode (ι → ZMod 3)) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure (Fintype.card ι / 2 + 1)) :
    Fintype.card ι ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 19, 23} : Finset ℕ) := by
  rcases Nat.even_or_odd' (Fintype.card ι) with ⟨δ, heven | hodd⟩
  · have hdiv : Fintype.card ι / 2 = δ := by omega
    rw [hdiv] at hp
    have h := Q.qutrit_ame_even_card_bounds hK hp heven
    rcases h with h | h | h | h | h | h <;> simp [h]
  · have hdiv : Fintype.card ι / 2 = δ := by omega
    rw [hdiv] at hp
    rcases Nat.lt_or_ge δ 1 with hδ0 | hδ1
    · have : Fintype.card ι = 1 := by omega
      simp [this]
    · have hle := (Q.ame_odd_bounds (by decide) hK hδ1 hp hodd).2.2.1
      have hne13 : δ ≠ 6 := fun h6 => by
        subst h6
        have := Q.four_le_dim_of_ame_thirteen (by decide) hK hp hodd
        omega
      have hne17 : δ ≠ 8 := fun h8 => by
        subst h8
        have := Q.four_le_dim_of_ame_seventeen (by decide) hK hp hodd
        omega
      have hne21 : δ ≠ 10 := fun h10 => by
        subst h10
        have := Q.four_le_dim_of_ame_twentyOne (by decide) hK hp hodd
        omega
      have hcases :
          Fintype.card ι = 3 ∨ Fintype.card ι = 5 ∨ Fintype.card ι = 7 ∨
          Fintype.card ι = 9 ∨ Fintype.card ι = 11 ∨ Fintype.card ι = 15 ∨
          Fintype.card ι = 19 ∨ Fintype.card ι = 23 := by omega
      rcases hcases with h | h | h | h | h | h | h | h <;> simp [h]

/-- **Complete LP+shadow classification of ALL ququart `AME(n, 4)` states (even and odd)**
(Huber–Eltschka–Siewert–Gühne, arXiv:1708.06298, Theorem 10 & Table 2):
every pure state on `n` ququarts pure to distance `⌊n / 2⌋ + 1` satisfies `n ≤ 39` and
`n ∉ {12, 16, 20, 24, 25, 28, 29, 32, 33, 34, 36, 37, 38}` (ruling out even `12, 16, 20, 24, 28`
via `Sh_0 < 0`, odd `25, 29, 33, 37` via `Sh_1 < 0`, and all other `n ≥ 32` even / `n ≥ 41` odd
via `A_{⌊n/2⌋ + 2} < 0`). -/
theorem ququart_ame_card_bounds (Q : QCode (ι → ZMod 4)) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure (Fintype.card ι / 2 + 1)) :
    Fintype.card ι ≤ 39 ∧
      Fintype.card ι ∉ ({12, 16, 20, 24, 25, 28, 29, 32, 33, 34, 36, 37, 38} : Finset ℕ) := by
  rcases Nat.even_or_odd' (Fintype.card ι) with ⟨δ, heven | hodd⟩
  · have hdiv : Fintype.card ι / 2 = δ := by omega
    rw [hdiv] at hp
    rcases Nat.lt_or_ge δ 2 with hδ | hδ
    · refine ⟨by omega, ?_⟩
      simp only [mem_insert, mem_singleton]; omega
    · have hle := (Q.ame_even_bounds (by decide) hK hδ hp heven).2.2.1
      have hne12 : δ ≠ 6 := fun h6 => by
        subst h6
        have := Q.five_le_dim_of_ame_twelve (by decide) hK hp heven
        omega
      have hne16 : δ ≠ 8 := fun h8 => by
        subst h8
        have hsh := Q.ame_even_shadow_nonneg (δ := 8) hK hp heven
        norm_num [sum_range_succ, Nat.choose] at hsh
      have hne20 : δ ≠ 10 := fun h10 => by
        subst h10
        have hsh := Q.ame_even_shadow_nonneg (δ := 10) hK hp heven
        norm_num [sum_range_succ, Nat.choose] at hsh
      have hne24 : δ ≠ 12 := fun h12 => by
        subst h12
        have hsh := Q.ame_even_shadow_nonneg (δ := 12) hK hp heven
        norm_num [sum_range_succ, Nat.choose] at hsh
      have hne28 : δ ≠ 14 := fun h14 => by
        subst h14
        have hsh := Q.ame_even_shadow_nonneg (δ := 14) hK hp heven
        norm_num [sum_range_succ, Nat.choose] at hsh
      refine ⟨by omega, ?_⟩
      simp only [mem_insert, mem_singleton]; omega
  · have hdiv : Fintype.card ι / 2 = δ := by omega
    rw [hdiv] at hp
    rcases Nat.lt_or_ge δ 1 with hδ | hδ
    · refine ⟨by omega, ?_⟩
      simp only [mem_insert, mem_singleton]; omega
    · have hle := (Q.ame_odd_bounds (by decide) hK hδ hp hodd).2.2.1
      have hne25 : δ ≠ 12 := fun h12 => by
        subst h12
        have := Q.five_le_dim_of_ame_twentyFive (by decide) hK hp hodd
        omega
      have hne29 : δ ≠ 14 := fun h14 => by
        subst h14
        have := Q.five_le_dim_of_ame_twentyNine (by decide) hK hp hodd
        omega
      have hne33 : δ ≠ 16 := fun h16 => by
        subst h16
        have := Q.five_le_dim_of_ame_thirtyThree (by decide) hK hp hodd
        omega
      have hne37 : δ ≠ 18 := fun h18 => by
        subst h18
        have := Q.five_le_dim_of_ame_thirtySeven (by decide) hK hp hodd
        omega
      refine ⟨by omega, ?_⟩
      simp only [mem_insert, mem_singleton]; omega

/-- Unified **Scott local-dimension upper bound** for every even-party `AME(2δ, d)` state
(Scott, arXiv:quant-ph/0310137, eq. (35)): for every `d ≥ 2` and every even `n = Fintype.card ι`,
`n ≤ 2 * (d ^ 2 - 1)`. -/
theorem ame_even_card_le_of_dim (hd2 : 2 ≤ d) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure (Fintype.card ι / 2 + 1)) (heven : Even (Fintype.card ι)) :
    Fintype.card ι ≤ 2 * (d ^ 2 - 1) := by
  obtain ⟨δ, hδ_eq⟩ := heven
  have hn : Fintype.card ι = 2 * δ := by omega
  have hdiv : Fintype.card ι / 2 = δ := by omega
  rw [hdiv] at hp
  rcases Nat.lt_or_ge δ 2 with hlt | hge
  · have : 4 ≤ d ^ 2 := by nlinarith
    omega
  · exact (Q.ame_even_bounds hd2 hK hge hp hn).2.2.2

/-- Unified **Scott local-dimension upper bound** for every `AME(n, d)` state (even or odd,
Scott, arXiv:quant-ph/0310137, eqs. (35)–(36)): for every `d ≥ 2`,
`Fintype.card ι ≤ 2 * d * (d + 1) - 1`. -/
theorem ame_card_le_of_dim (hd2 : 2 ≤ d) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure (Fintype.card ι / 2 + 1)) :
    Fintype.card ι ≤ 2 * d * (d + 1) - 1 := by
  have hd_sq : 2 * d ^ 2 + 2 * d = 2 * d * (d + 1) := by ring
  have hd2_ge : 4 ≤ d ^ 2 := by nlinarith
  rcases Nat.even_or_odd' (Fintype.card ι) with ⟨δ, heven | hodd⟩
  · have hle := Q.ame_even_card_le_of_dim hd2 hK hp ⟨δ, by omega⟩
    omega
  · have hdiv : Fintype.card ι / 2 = δ := by omega
    rw [hdiv] at hp
    rcases Nat.lt_or_ge δ 1 with hlt | hge
    · omega
    · have hle := (Q.ame_odd_bounds hd2 hK hge hp hodd).2.2.2
      have : 2 * (d ^ 2 + d) = 2 * d * (d + 1) := by rw [mul_add, hd_sq]
      omega

/-- Integer form of `ame_even_shadow_nonneg` for fast kernel decision on higher even lengths. -/
private theorem ame_even_shadow_int_nonneg {δ : ℕ} (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure (δ + 1)) (hn : Fintype.card ι = 2 * δ) :
    (0 : ℤ) ≤ (-1 : ℤ) ^ δ * ((2 * δ).choose δ : ℤ) * (d : ℤ) ^ δ +
      2 * ∑ s ∈ range δ, (-1 : ℤ) ^ s * ((2 * δ).choose s : ℤ) * (d : ℤ) ^ (2 * δ - s) := by
  have h := Q.ame_even_shadow_nonneg hK hp hn
  exact_mod_cast h

/-- **`AME(28, d) ⇒ 6 ≤ d`** (`Sh_0 < 0` at `d = 4, 5`; `n > 2(d² - 1)` for `d = 2, 3`). -/
theorem six_le_dim_of_ame_twentyEight (hd2 : 2 ≤ d) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure 15) (hn : Fintype.card ι = 28) : 6 ≤ d := by
  by_contra hlt
  have hcases : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · have := (Q.ame_even_bounds (δ := 14) (by decide) hK (by omega) hp hn).2.2.2; omega
  · have := (Q.ame_even_bounds (δ := 14) (by decide) hK (by omega) hp hn).2.2.2; omega
  · exact absurd (Q.ame_even_shadow_int_nonneg (δ := 14) hK hp hn) (by decide)
  · exact absurd (Q.ame_even_shadow_int_nonneg (δ := 14) hK hp hn) (by decide)

/-- **`AME(32, d) ⇒ 6 ≤ d`** (`Sh_0 < 0` at `d = 5`; `n > 2(d² - 1)` for `d = 2, 3, 4`). -/
theorem six_le_dim_of_ame_thirtyTwo (hd2 : 2 ≤ d) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure 17) (hn : Fintype.card ι = 32) : 6 ≤ d := by
  by_contra hlt
  have hle5 : d ≤ 5 := by omega
  rcases lt_or_eq_of_le hle5 with hlt5 | rfl
  · have := (Q.ame_even_bounds (δ := 16) hd2 hK (by omega) hp hn).2.2.2
    have : d ^ 2 ≤ 16 := by nlinarith
    omega
  · exact absurd (Q.ame_even_shadow_int_nonneg (δ := 16) hK hp hn) (by decide)

/-- **`AME(36, d) ⇒ 6 ≤ d`** (`Sh_0 < 0` at `d = 5`; `n > 2(d² - 1)` for `d = 2, 3, 4`). -/
theorem six_le_dim_of_ame_thirtySix (hd2 : 2 ≤ d) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure 19) (hn : Fintype.card ι = 36) : 6 ≤ d := by
  by_contra hlt
  have hle5 : d ≤ 5 := by omega
  rcases lt_or_eq_of_le hle5 with hlt5 | rfl
  · have := (Q.ame_even_bounds (δ := 18) hd2 hK (by omega) hp hn).2.2.2
    have : d ^ 2 ≤ 16 := by nlinarith
    omega
  · exact absurd (Q.ame_even_shadow_int_nonneg (δ := 18) hK hp hn) (by decide)

/-- **`AME(40, d) ⇒ 6 ≤ d`** (`Sh_0 < 0` at `d = 5`; `n > 2(d² - 1)` for `d = 2, 3, 4`). -/
theorem six_le_dim_of_ame_forty (hd2 : 2 ≤ d) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure 21) (hn : Fintype.card ι = 40) : 6 ≤ d := by
  by_contra hlt
  have hle5 : d ≤ 5 := by omega
  rcases lt_or_eq_of_le hle5 with hlt5 | rfl
  · have := (Q.ame_even_bounds (δ := 20) hd2 hK (by omega) hp hn).2.2.2
    have : d ^ 2 ≤ 16 := by nlinarith
    omega
  · exact absurd (Q.ame_even_shadow_int_nonneg (δ := 20) hK hp hn) (by decide)

/-- **`AME(44, d) ⇒ 6 ≤ d`** (`Sh_0 < 0` at `d = 5`; `n > 2(d² - 1)` for `d = 2, 3, 4`). -/
theorem six_le_dim_of_ame_fortyFour (hd2 : 2 ≤ d) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure 23) (hn : Fintype.card ι = 44) : 6 ≤ d := by
  by_contra hlt
  have hle5 : d ≤ 5 := by omega
  rcases lt_or_eq_of_le hle5 with hlt5 | rfl
  · have := (Q.ame_even_bounds (δ := 22) hd2 hK (by omega) hp hn).2.2.2
    have : d ^ 2 ≤ 16 := by nlinarith
    omega
  · exact absurd (Q.ame_even_shadow_int_nonneg (δ := 22) hK hp hn) (by decide)

/-- **`AME(48, d) ⇒ 6 ≤ d`** (`Sh_0 < 0` at `d = 5`; `n > 2(d² - 1)` for `d = 2, 3, 4`). -/
theorem six_le_dim_of_ame_fortyEight (hd2 : 2 ≤ d) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure 25) (hn : Fintype.card ι = 48) : 6 ≤ d := by
  by_contra hlt
  have hle5 : d ≤ 5 := by omega
  rcases lt_or_eq_of_le hle5 with hlt5 | rfl
  · have := (Q.ame_even_bounds (δ := 24) hd2 hK (by omega) hp hn).2.2.2
    have : d ^ 2 ≤ 16 := by nlinarith
    omega
  · exact absurd (Q.ame_even_shadow_int_nonneg (δ := 24) hK hp hn) (by decide)

/-- **Complete LP+shadow classification of ALL ququint `AME(n, 5)` states (even and odd)**
(Huber–Eltschka–Siewert–Gühne, arXiv:1708.06298, Theorem 10 & Table 2):
every pure state on `n` ququints pure to distance `⌊n / 2⌋ + 1` satisfies `n ≤ 59` and
`n ∉ {28, 32, 36, 40, 44, 48, 50, 52, 54, 56, 58}` (ruling out even `28, 32, 36, 40, 44, 48` via
`Sh_0 < 0`, and all other even `n ≥ 50` and odd `n ≥ 61` via `A_{⌊n/2⌋ + 2} < 0`). -/
theorem ququint_ame_card_bounds (Q : QCode (ι → ZMod 5)) (hK : finrank ℂ Q = 1)
    (hp : Q.IsQuditPure (Fintype.card ι / 2 + 1)) :
    Fintype.card ι ≤ 59 ∧
      Fintype.card ι ∉ ({28, 32, 36, 40, 44, 48, 50, 52, 54, 56, 58} : Finset ℕ) := by
  rcases Nat.even_or_odd' (Fintype.card ι) with ⟨δ, heven | hodd⟩
  · have hle := Q.ame_even_card_le_of_dim (by decide) hK hp ⟨δ, by omega⟩
    have hdiv : Fintype.card ι / 2 = δ := by omega
    rw [hdiv] at hp
    have hne28 : δ ≠ 14 := fun h => by
      subst h; have := Q.six_le_dim_of_ame_twentyEight (by decide) hK hp heven; omega
    have hne32 : δ ≠ 16 := fun h => by
      subst h; have := Q.six_le_dim_of_ame_thirtyTwo (by decide) hK hp heven; omega
    have hne36 : δ ≠ 18 := fun h => by
      subst h; have := Q.six_le_dim_of_ame_thirtySix (by decide) hK hp heven; omega
    have hne40 : δ ≠ 20 := fun h => by
      subst h; have := Q.six_le_dim_of_ame_forty (by decide) hK hp heven; omega
    have hne44 : δ ≠ 22 := fun h => by
      subst h; have := Q.six_le_dim_of_ame_fortyFour (by decide) hK hp heven; omega
    have hne48 : δ ≠ 24 := fun h => by
      subst h; have := Q.six_le_dim_of_ame_fortyEight (by decide) hK hp heven; omega
    refine ⟨by omega, ?_⟩
    simp only [mem_insert, mem_singleton]; omega
  · have hle := Q.ame_card_le_of_dim (by decide) hK hp
    refine ⟨by omega, ?_⟩
    simp only [mem_insert, mem_singleton]; omega

end OddShadowOne

end QCode
