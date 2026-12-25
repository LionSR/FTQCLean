/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.RepetitionMemory
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# One postselected round of the repetition-code memory under coherent bit-flip noise

## The model

The `d`-qubit repetition code, `d = N + 1`, under **memoryless coherent bit-flip-type noise**.
A round has `L = 2N + 1` locations.
* **Data locations.** Each data qubit `i` undergoes `V_i = I + D_i`, `D_i = β_i I + α_i X_i`. The
  fault `D_i` lies in the span of the `X`-type Paulis on the qubit; `|α_i|, |β_i| ≤ q` (both
  follow from `‖D_i‖ ≤ q`, the eigenvalues of `D_i` being `β_i ± α_i`).
* **Check locations.** Check `j` measures `Z_j Z_{j+1}` with a fresh ancilla, the measurement
  deferred and postselected on `+1`. Its accepted part is `Π_even + D_j`,
  `D_j = c_j Π_even + m_j Π_odd`. The fault is in the span of `I` and `X` on the ancilla:
  `m_j` is the amplitude of a **misreported outcome**; `|c_j|, |m_j| ≤ q`. An `X` fault on a data
  qubit inside the check is the same as a data fault just before or after it.
* **Excluded: `Z`-type faults.** The repetition code does not detect phase flips, so a `Z`-type
  fault on one qubit is already a logical error and the fault-distance property fails. The
  theorem does not apply to them.

The round acts on amplitudes `f : (Fin (N + 1) → ZMod 2) → ℂ` by
`(K f)(y) = g(syn y) · Σ_e ∏_i coef_i(e_i) f(y + e)`: first the data layer
`⊗_i ((1 + β_i) I + α_i X_i)`, then the checks, diagonal in the syndrome. Here it is written
directly as its expansion over **fault configurations** `σ` (`RepetitionRound.round`): each
location is ideal or takes one of its fault terms.

## Results

* `RepetitionRound.tail_le`: configurations with at least `m` faults have total weight at most
  `e (2 L q) ^ m`.
-/

open Finset

namespace RepetitionRound

open RepetitionMemory

variable {N : ℕ}

/-- The noise parameters of one round. -/
structure Params (N : ℕ) where
  α : Fin (N + 1) → ℂ
  β : Fin (N + 1) → ℂ
  c : Fin N → ℂ
  m : Fin N → ℂ

/-- The parameters are at most `q`. -/
def Params.Bounded (P : Params N) (q : ℝ) : Prop :=
  (∀ i, ‖P.α i‖ ≤ q) ∧ (∀ i, ‖P.β i‖ ≤ q) ∧ (∀ j, ‖P.c j‖ ≤ q) ∧ (∀ j, ‖P.m j‖ ≤ q)

/-- A fault configuration: for each data location `0` (ideal), `1` (the term `β_i I`) or `2`
(the term `α_i X_i`); for each check `0` (ideal) or `1` (the fault term `D_j`). -/
abbrev Cfg (N : ℕ) := (Fin (N + 1) → Fin 3) × (Fin N → Fin 2)

/-- The bit flips of a configuration. -/
def flips (σ : Cfg N) : Fin (N + 1) → ZMod 2 := fun i => if σ.1 i = 2 then 1 else 0

/-- The number of faulty locations. -/
def nf (σ : Cfg N) : ℕ :=
  (univ.filter fun i => σ.1 i ≠ 0).card + (univ.filter fun j => σ.2 j ≠ 0).card

/-- The data amplitude of a configuration. -/
def amp (P : Params N) (σ : Cfg N) : ℂ := ∏ i, ![1, P.β i, P.α i] (σ.1 i)

/-- The check factor of a configuration at output syndrome `s`. -/
def chi (P : Params N) (σ : Cfg N) (s : Fin N → ZMod 2) : ℂ :=
  ∏ j, if σ.2 j = 0 then (if s j = 0 then 1 else 0) else (if s j = 0 then P.c j else P.m j)

/-- **The accepted operator of one round**, expanded over fault configurations. -/
def round (P : Params N) (f : (Fin (N + 1) → ZMod 2) → ℂ) : (Fin (N + 1) → ZMod 2) → ℂ :=
  fun y => ∑ σ : Cfg N, amp P σ * chi P σ (syn y) * f (y + flips σ)

theorem wt_flip_le (σ : Cfg N) : wt (flips σ) ≤ nf σ := by
  unfold wt nf flips
  refine le_trans (card_le_card fun i hi => ?_) (Nat.le_add_right _ _)
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  intro h; rw [h] at hi; simp at hi

theorem pow_card_filter {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (x : ℝ) :
    x ^ (univ.filter p).card = ∏ i, if p i then x else 1 := by
  rw [prod_ite, prod_const_one, mul_one, prod_const]

/-- The size of a configuration's amplitude: at most `q` per faulty location. -/
theorem norm_amp_chi_le (P : Params N) {q : ℝ} (hP : P.Bounded q) (hq1 : 1 ≤ 1 + q)
    (σ : Cfg N) (s : Fin N → ZMod 2) : ‖amp P σ * chi P σ s‖ ≤ q ^ nf σ := by
  have hq0 : 0 ≤ q := (norm_nonneg _).trans (hP.1 0)
  rw [norm_mul, nf, pow_add, pow_card_filter, pow_card_filter]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (prod_nonneg fun _ _ => by split_ifs <;> linarith)
  · rw [amp, norm_prod]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    generalize σ.1 i = c
    fin_cases c <;> simp [hP.2.1 i, hP.1 i]
  · rw [chi, norm_prod]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    generalize σ.2 j = c
    fin_cases c <;> split_ifs <;> simp_all [hP.2.2.1 j, hP.2.2.2 j]

/-- The generating function of a coordinate count: `Σ_σ r ^ #{σ i ≠ 0} = (Σ_c r^[c ≠ 0]) ^ n`. -/
theorem sum_pow_count {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]
    [Zero K] (r : ℝ) :
    ∑ σ : ι → K, r ^ (univ.filter fun i => σ i ≠ 0).card =
      ∏ _i : ι, ∑ c : K, if c ≠ 0 then r else 1 := by
  rw [Fintype.prod_sum]; exact sum_congr rfl fun σ _ => pow_card_filter _ r

/-- **The tail of the configurations**: those with at least `m` faults weigh at most
`e (2 L q) ^ m`, `L = 2N + 1`, when `2 L q ≤ 1`. -/
theorem tail_le {q : ℝ} (hq0 : 0 ≤ q) (hx : 2 * (2 * N + 1) * q ≤ 1) (m : ℕ) :
    ∑ σ : Cfg N, (if m ≤ nf σ then q ^ nf σ else 0) ≤
      Real.exp 1 * (2 * (2 * N + 1) * q) ^ m := by
  set x := 2 * (2 * (N : ℝ) + 1) * q
  set r := q / x
  have hx0 : 0 ≤ x := by positivity
  have hr0 : 0 ≤ r := div_nonneg hq0 hx0
  have hr1 : r * (2 * (2 * N + 1)) ≤ 1 := by
    rcases eq_or_lt_of_le hx0 with h | h
    · simp [r, ← h]
    · rw [div_mul_eq_mul_div, div_le_one h]; simp only [x]; linarith
  have hterm : ∀ σ : Cfg N, (if m ≤ nf σ then q ^ nf σ else 0) ≤ x ^ m * r ^ nf σ := fun σ => by
    split_ifs with h
    · rcases eq_or_lt_of_le hx0 with hz | hz
      · have hq : q = 0 := by
          have : (0 : ℝ) < 2 * (2 * N + 1) := by positivity
          simp only [x] at hz; nlinarith
        rcases Nat.eq_zero_or_pos (nf σ) with h0 | h0
        · rw [h0] at h ⊢; rw [Nat.le_zero.1 h]; simp
        · rw [hq, zero_pow h0.ne']; positivity
      · have e : q ^ nf σ = x ^ nf σ * r ^ nf σ := by
          rw [← mul_pow]; congr 1; simp only [r]; field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx0 (by simpa [x] using hx) h)
          (pow_nonneg hr0 _)
    · positivity
  refine (sum_le_sum fun σ _ => hterm σ).trans ?_
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx0 _)
  have hgen : ∑ σ : Cfg N, r ^ nf σ = (1 + 2 * r) ^ (N + 1) * (1 + r) ^ N := by
    rw [Fintype.sum_prod_type]
    simp only [nf, pow_add, ← mul_sum, ← sum_mul]
    rw [sum_pow_count, sum_pow_count]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, prod_const, card_univ, Fintype.card_fin]
    have h1 : ((if (0 : Fin 3) ≠ 0 then r else 1) + (if (1 : Fin 3) ≠ 0 then r else 1) +
        (if (2 : Fin 3) ≠ 0 then r else 1)) = 1 + 2 * r := by
      norm_num; ring
    have h2 : ((if (0 : Fin 2) ≠ 0 then r else 1) + (if (1 : Fin 2) ≠ 0 then r else 1)) =
        1 + r := by
      norm_num
    rw [h1, h2]; ring
  rw [hgen]
  calc (1 + 2 * r) ^ (N + 1) * (1 + r) ^ N ≤ Real.exp (2 * r) ^ (N + 1) * Real.exp r ^ N := by
        gcongr
        · linarith [Real.add_one_le_exp (2 * r)]
        · linarith [Real.add_one_le_exp r]
    _ = Real.exp (r * (3 * N + 2)) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]; push_cast; ring_nf
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 (by nlinarith)

end RepetitionRound
