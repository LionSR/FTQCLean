/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.CheckRound
import FTQCLean.FT.Postselection.SlicedBound

/-!
# Repeated check rounds of a distance-3 code: the hypotheses of the erasure bound

The rounds are those of `CheckRound`, for a stabilizer code with one logical qubit, distance at
least `3`, a table of least weight, and a weight-preserving Clifford check (`CheckFrame`).
This file splits each round into a good and a bad part and verifies the hypotheses of
`SlicedRounds.sliced_bound_code`.

**Good and bad configurations.** A configuration is good on the block from junk weight `w` to
`w'` if `w' = 0` and it has fewer than `E w 0 = max (3 - w) (max w 1)` faults.
* A block that ends in junk (`w' ≥ 1`) needs at least one misreport, plus at least
  `|w - w'|` data faults (FD1). For distance `3` this is at least `E w w'`.
* So the good blocks meet the check only in the code sector, where it is a projector of
  rank one: the projector onto the magic state.
* In the eigenbasis of that projector, the magic basis, the good part acts on the magic slice
  as a good round and kills the other slice.

This file:
* `CheckInstance.tail_le`: the tail of the configurations, `e (T q)^m` with
  `T = 4 |ι| + |κ|`.
* `CheckInstance.norm_amp_chi_le`: the amplitude of a configuration is at most `q^{nf σ}`.
-/

open Finset Matrix GradedCone

namespace CheckInstance

open Pauli StabCode StabilizerSectors CheckFrame CheckRound

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### The tail of the configurations -/

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem pow_card_filter {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (x : ℝ) :
    x ^ (univ.filter p).card = ∏ i, if p i then x else 1 := by
  rw [prod_ite, prod_const_one, mul_one, prod_const]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem sum_prod_pow {β α : Type*} [Fintype β] [DecidableEq β] [Fintype α] (g : α → ℝ) :
    ∑ x : β → α, ∏ i, g (x i) = (∑ a, g a) ^ Fintype.card β := by
  rw [← Fintype.prod_sum (fun _ a => g a), prod_const, card_univ]

/-- The generating function of the fault count. -/
theorem sum_pow_nf (r : ℝ) :
    ∑ σ : Cfg ι κ, r ^ nf σ = (1 + 4 * r) ^ Fintype.card ι * (1 + r) ^ Fintype.card κ := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [nf, pow_add, ← mul_sum, ← sum_mul, pow_card_filter]
  rw [sum_prod_pow (fun o : Option (F2 × F2) => if o ≠ none then r else 1),
    sum_prod_pow (fun c : Fin 2 => if c ≠ 0 then r else 1)]
  simp only [Fintype.sum_option, ne_eq, reduceCtorEq, not_false_eq_true, ite_true,
    not_true_eq_false, ite_false, sum_const, card_univ, Fintype.card_prod, ZMod.card,
    nsmul_eq_mul]
  norm_num

/-- **The tail**: the configurations with at least `m` faults weigh at most `e (T q)^m`. -/
theorem tail_le {q : ℝ} (hq0 : 0 ≤ q)
    (hx : (4 * Fintype.card ι + Fintype.card κ : ℝ) * q ≤ 1) (m : ℕ) :
    ∑ σ : Cfg ι κ, (if m ≤ nf σ then q ^ nf σ else 0) ≤
      Real.exp 1 * ((4 * Fintype.card ι + Fintype.card κ : ℝ) * q) ^ m := by
  set T : ℝ := 4 * Fintype.card ι + Fintype.card κ
  set x := T * q
  set r := q / x
  have hT : 0 ≤ T := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hr0 : 0 ≤ r := div_nonneg hq0 hx0
  have hr1 : r * T ≤ 1 := by
    rcases eq_or_lt_of_le hx0 with h | h
    · simp [r, ← h]
    · rw [div_mul_eq_mul_div, div_le_one h, mul_comm]
  have hterm : ∀ σ : Cfg ι κ, (if m ≤ nf σ then q ^ nf σ else 0) ≤ x ^ m * r ^ nf σ := fun σ => by
    split_ifs with h
    · rcases eq_or_lt_of_le hx0 with hz | hz
      · rcases Nat.eq_zero_or_pos (nf σ) with h0 | h0
        · rw [h0] at h ⊢; rw [Nat.le_zero.1 h]; simp
        · have hq : q = 0 ∨ T = 0 := by
            rcases mul_eq_zero.1 hz.symm with h1 | h1
            · exact Or.inr h1
            · exact Or.inl h1
          rcases hq with hq | hT0
          · rw [hq, zero_pow h0.ne']; positivity
          · -- no locations: the only configuration has no fault
            exfalso
            have h1 := card_filter_le (univ : Finset ι) fun i => σ.1 i ≠ none
            have h2 := card_filter_le (univ : Finset κ) fun j => σ.2 j ≠ 0
            have hi : Fintype.card ι = 0 := by simp only [T] at hT0; norm_cast at hT0; omega
            have hk : Fintype.card κ = 0 := by simp only [T] at hT0; norm_cast at hT0; omega
            simp only [card_univ, hi, hk] at h1 h2
            simp only [nf] at h0; omega
      · have e : q ^ nf σ = x ^ nf σ * r ^ nf σ := by
          rw [← mul_pow]; congr 1; simp only [r]; field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx0 hx h) (pow_nonneg hr0 _)
    · positivity
  refine (sum_le_sum fun σ _ => hterm σ).trans ?_
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx0 _)
  rw [sum_pow_nf]
  calc (1 + 4 * r) ^ Fintype.card ι * (1 + r) ^ Fintype.card κ
      ≤ Real.exp (4 * r) ^ Fintype.card ι * Real.exp r ^ Fintype.card κ := by
        gcongr
        · linarith [Real.add_one_le_exp (4 * r)]
        · linarith [Real.add_one_le_exp r]
    _ = Real.exp (r * T) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1; simp only [T]; ring
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 hr1

omit [DecidableEq ι] [DecidableEq κ] in
/-- **The amplitude of a configuration** is at most `q` per fault. -/
theorem norm_amp_chi_le (P : Params ι κ) {q : ℝ} (hP : P.Bounded q) (hq1 : 1 ≤ 1 + q)
    (σ : Cfg ι κ) (s : κ → F2) : ‖amp P σ * chi P σ s‖ ≤ q ^ nf σ := by
  rw [norm_mul, nf, pow_add, pow_card_filter, pow_card_filter]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (prod_nonneg fun _ _ => by split_ifs <;> linarith)
  · rw [amp, norm_prod]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rcases σ.1 i with _ | ab
    · simp
    · simpa using hP.1 i ab
  · rw [chi, norm_prod]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    generalize σ.2 j = c
    fin_cases c <;> split_ifs <;> simp_all [hP.2.1 j, hP.2.2 j]

end CheckInstance
