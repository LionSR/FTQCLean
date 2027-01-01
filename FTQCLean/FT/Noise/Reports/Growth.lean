/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Reports.Sizing
import FTQCLean.FT.Noise.Reports.BinaryRate
import FTQCLean.Classical.TensorCodes.RandomLocalCodesExist
import FTQCLean.Quantum.Channel.Diamond.IndependentNoiseBook

/-!
# Upper and lower budgets for storing reports

The location cost of `t` marks in `n` slots is about `t log₂(n/t)`.
We track the rounding and additive errors in bits. The two converses
come from different noise laws. Uniform size-`t` inputs give a lower
bound near the mean, whereas a law supported on subsets of a single
pattern forces exact decoding of that pattern at very high precision.
-/

open Finset Real IsLocalStochastic

namespace SparseReports

variable {X : Type*} [Fintype X] [DecidableEq X]
  {n t k b : ℕ} {q ε : ℝ}

/-- The cost of covering every subset of size at most `t` is at most
this expression for any choice of positive parameter `x ≤ 1`. -/
theorem bits_upper {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (n t : ℕ) :
    (bits n t : ℝ) ≤ t * BinaryRate.bits x + n * x / log 2 + 1 := by
  let V := hammingBallCard 2 n t
  have hv : (0 : ℝ) < V := by exact_mod_cast hammingBallCard_pos 2 n t
  have h := LinearCode.hammingBallCard_two_mul_pow_le n t hx.le hx'
  have he := log_le_log (mul_pos hv (pow_pos hx t)) h
  rw [log_mul hv.ne' (by positivity), log_pow, log_pow] at he
  have h₁ : log (1 + x) ≤ x := by linarith [log_le_sub_one_of_pos (by positivity : 0 < 1 + x)]
  have h₂ : log V ≤ n * x - t * log x := by
    linarith only [he, mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) n)]
  have h₃ : (Nat.log 2 V : ℝ) * log 2 ≤ log V := by
    rw [← log_pow]
    exact log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (hammingBallCard_pos 2 n t).ne')
  have h₄ : (bits n t : ℝ) ≤ (Nat.log 2 V : ℝ) + 1 := by
    exact_mod_cast Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) V).le
  refine h₄.trans (add_le_add_left ?_ _)
  rw [BinaryRate.bits, log_inv, ← mul_div_assoc, ← add_div, le_div_iff₀ (Real.log_pos one_lt_two)]
  linarith only [h₂,h₃]

/-- Lower bound on a shell, in bits. `x` may exceed the shell density. -/
theorem shell_lower {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1)
    (ht : 1 ≤ t) (hd : (t : ℝ) ≤ n * x) (hb : (n.choose t : ℝ) ≤ 2 ^ b) :
    t * BinaryRate.bits x ≤ b := by
  have htn : t ≤ n := by
    exact_mod_cast hd.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hx')
  have h : x⁻¹ ≤ (n : ℝ) / t := by
    rw [← one_div, div_le_div_iff₀ hx (by positivity), one_mul]
    exact hd
  have he := (pow_le_pow_left₀ (by positivity) h t).trans
    ((IndependentNoise.pow_div_le_choose htn).trans hb)
  have hl := log_le_log (by positivity) he
  rw [log_pow,log_pow] at hl
  rw [BinaryRate.bits, ← mul_div_assoc, div_le_iff₀ (Real.log_pos one_lt_two)]
  exact hl

theorem bits_lower {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (ht : 1 ≤ t)
    (hd : (t : ℝ) ≤ n * x) : t * BinaryRate.bits x ≤ bits n t := by
  refine shell_lower hx hx' ht hd ?_
  exact_mod_cast (choose_le_volume n t).trans (Nat.le_pow_clog (by decide : 1 < 2) _)

/-- At least `t log₂(1/q) - 1` bits are necessary for any `t ≤ nq`
as soon as success probability one half is required. -/
theorem Code.Reliable.mean_lower {C : Code X b} (hc : C.Reliable q ε)
    (hq : 0 < q) (hq' : q ≤ 1) (he : ε ≤ 1 / 2) (ht : 1 ≤ t)
    (hd : (t : ℝ) ≤ Fintype.card X * q) :
    t * BinaryRate.bits q ≤ (b : ℝ) + 1 := by
  have ht' : t ≤ Fintype.card X := by
    exact_mod_cast hd.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hq')
  have ha := hc.mass ht' zero_le_one le_rfl (Count.uniform ht' hq.le hq' hd)
  rw [← Nat.cast_one, ← Nat.cast_add]
  refine shell_lower hq hq' ht hd ?_
  rw [pow_succ]
  linarith only [ha, mul_le_mul_of_nonneg_right he
    (Nat.cast_nonneg (α := ℝ) ((Fintype.card X).choose t))]

/-- **High precision forces exact coverage.** Each particular set can
occur with mass `q^|S|` under an admissible product law. -/
theorem Code.Reliable.covers_of_pow {C : Code X b} (hc : C.Reliable q ε)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (he : ε < q ^ t) : C.Covers t := by
  intro S hS
  by_contra h
  let p (x : X) := if x ∈ S then q else 0
  have hp : ∀ x, 0 ≤ p x := fun x => by unfold p; split <;> first | assumption | exact le_rfl
  have hp' : ∀ x, p x ≤ q := fun x => by unfold p; split <;> first | assumption | exact le_rfl
  have hw := (isLocalStochastic_faultWeight hp (fun x => (hp' x).trans hq')).mono hp'
  have hmass : faultWeight p S = q ^ S.card := by
    have he : ∏ x ∈ Sᶜ, (1 - p x) = 1 :=
      prod_eq_one fun x hx => by simp [p, mem_compl.mp hx]
    rw [faultWeight, he, mul_one, ← prod_const]
    exact prod_congr rfl fun x hx => ite_eq_left hx
  refine he.not_ge ((pow_le_pow_of_le_one hq hq' hS).trans ?_)
  rw [← hmass]
  exact (single_le_sum (fun U _ => hw.nonneg U) (mem_filter.mpr ⟨mem_univ S,h⟩)).trans (hc _ hw)

/-- Reliable fixed-length transmission at target `2⁻ᵏ`. -/
def Feasible (n : ℕ) (q : ℝ) (k b : ℕ) : Prop :=
  ∃ C : Code (Fin n) b, C.Reliable q (1 / 2 ^ k)

theorem from_cap (h : ∀ w : Finset (Fin n) → ℝ, IsLocalStochastic w (fun _ => q) →
    ∑ S with t < S.card, w S ≤ 1 / 2 ^ k) : Feasible n q k (bits n t) := by
  obtain ⟨C,hc⟩ := (exists_cover_iff (Fin n) t (bits n t)).mpr (by simp)
  refine ⟨C,fun w hw => le_trans ?_ (h w hw)⟩
  exact sum_le_sum_of_subset_of_nonneg (fun S hs => mem_filter.mpr
    ⟨mem_univ _, Nat.lt_of_not_ge (fun he => (mem_filter.mp hs).2 (hc S he))⟩)
      (fun S _ _ => hw.nonneg S)

private theorem exists_feasible (n : ℕ) (q : ℝ) (k : ℕ) : ∃ b, Feasible n q k b := by
  refine ⟨bits n n, from_cap fun w hw => ?_⟩
  have he : (univ.filter fun S : Finset (Fin n) => n < S.card) = ∅ :=
    filter_eq_empty_iff.mpr fun S _ => not_lt.mpr ((card_le_univ S).trans_eq (Fintype.card_fin n))
  rw [he, sum_empty]
  positivity

/-- Least number of classical bits for a uniform local-stochastic guarantee. -/
noncomputable def optimal (n : ℕ) (q : ℝ) (k : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_feasible n q k)

theorem optimal_works (n : ℕ) (q : ℝ) (k : ℕ) : Feasible n q k (optimal n q k) := by
  classical
  exact Nat.find_spec (exists_feasible n q k)

theorem Feasible.min (h : Feasible n q k b) : optimal n q k ≤ b := by
  classical
  exact Nat.find_min' (exists_feasible n q k) h

end SparseReports
