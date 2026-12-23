/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.PhysicalClock
import FTQCLean.FT.AharonovBenOr.Foundation.Overhead
import FTQCLean.ForMathlib.Probability.StatDist

/-!
# One depth for every admissible physical law

SIAM §§7.6–7.7. The choice of depth depends only on the requested
accuracy, the number of roots (including boundary events), and the code.
This makes the order of quantifiers explicit. Rates can be zero, and a
rectangle can have fewer than `k + 1` children. No logarithms of physical
rates are used. The result also applies to a finite joint draw with a
side record observable by the replacement operations.
-/

open Finset
open scoped BigOperators

namespace FTQCLean.AharonovBenOr.PhysicalClock

noncomputable section

/-- Conservative rate with a factor-two margin in the recurrence. -/
def cap (m k : ℕ) : ℝ := 1 / (2 * ((m.choose (k + 1) : ℝ) + 1))

theorem cap_pos (m k : ℕ) : 0 < cap m k := by
  unfold cap
  positivity

theorem cap_le_one (m k : ℕ) : cap m k ≤ 1 := by
  unfold cap
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) (m.choose (k + 1))]

theorem cap_gain (m : ℕ) {k : ℕ} (hk : 0 < k) :
    (m.choose (k + 1) : ℝ) * cap m k ^ k ≤ 1 / 2 := by
  have hp := cap_pos m k
  have he : cap m k ^ k ≤ cap m k := by
    simpa only [pow_one] using pow_le_pow_of_le_one hp.le (cap_le_one m k) hk
  apply (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans
  unfold cap
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

/-- Written with a harmless `+ 1` for the empty computation. -/
def logTarget (v : ℕ) (ε : ℝ) : ℝ :=
  max 1 (Real.log (ε / ((v : ℝ) + 1)) / Real.log (1 / 2))

def depth (k v : ℕ) (ε : ℝ) : ℕ := targetLevel k (logTarget v ε)

theorem logTarget_ge (v : ℕ) (ε : ℝ) : 1 ≤ logTarget v ε := le_max_left _ _

/-- Choose enough levels for a factor-one-half recurrence. This also
supports signed expansions with a different prefactor. -/
theorem geometric_at_depth (v : ℕ) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ((v : ℝ) + 1) * (1 / 2 : ℝ) ^
      (∑ j ∈ range (depth k v ε), (k + 1) ^ j : ℕ) ≤ ε := by
  have hlog : Real.log (ε / ((v : ℝ) + 1)) / Real.log (1 / 2) ≤
      ((∑ j ∈ range (depth k v ε), (k + 1) ^ j : ℕ) : ℝ) := by
    apply (le_max_right (1 : ℝ) _).trans
    simpa only [Nat.cast_sum, Nat.cast_pow, depth, logTarget] using
      exponent_le_geometric hk (logTarget_ge v ε)
  rw [← le_div_iff₀' (by positivity : 0 < (v : ℝ) + 1)]
  exact pow_le_of_log_div_log_le (by norm_num) (by norm_num) (by positivity) hlog

theorem bound_at_depth (m v : ℕ) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    (v : ℝ) * bound m k (cap m k) (depth k v ε) ≤ ε := by
  rw [bound_eq, ← mul_assoc]
  apply le_trans _ (geometric_at_depth v hk hε)
  have hc := cap_pos m k
  exact mul_le_mul
    ((mul_le_of_le_one_right (Nat.cast_nonneg v) (cap_le_one m k)).trans
      (le_add_of_nonneg_right zero_le_one))
    (pow_le_pow_left₀ (by positivity) (cap_gain m hk) _) (by positivity) (by positivity)

/-- The price of a concrete multiplicative circuit count. -/
theorem resource_at_depth (v : ℕ) {k : ℕ} (hk : 0 < k) (ε : ℝ)
    (n b : ℕ) (hb : 1 ≤ b) :
    ((n * b ^ depth k v ε : ℕ) : ℝ) ≤
      n * ((b : ℝ) ^ 2 * logTarget v ε ^ Real.logb (k + 1 : ℝ) b) := by
  rw [Nat.cast_mul, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left
    (targetLevel_overhead hk (by exact_mod_cast hb) (logTarget_ge v ε)) (Nat.cast_nonneg _)

variable {A B Ω O : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype Ω] [Fintype O] {m r k : ℕ}

/-- An event expressed on the physical pairs is exactly the same event
evaluated on the coarse flags, summed with the pushforward weights. -/
theorem sum_pairs (law : FaultRecordLaw A Ω) (mark : Finset A → Finset B)
    (P : Finset B → Prop) [DecidablePred P] :
    (∑ x : Finset A × Ω with P (mark x.1), law.joint x.1 x.2) =
      ∑ S with P S, ∑ o, law.pushJoint (fun F _ => mark F) S o := by
  rw [sum_comm (s := univ.filter P)]
  simp_rw [law.sum_filter_pushJoint]
  simp only [sum_filter]
  rw [Fintype.sum_prod_type, sum_comm]

/-- Joint probability that at least one root fails. The restrictions of
the microscopic law may be correlated across every boundary. -/
theorem bad_mass (law : FaultRecordLaw A Ω) (wire : B × Address m r → Option A)
    (k : ℕ) {μ : ℕ} (hm : ReuseLE wire μ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hr : ∀ a, law.rates a ≤ q ^ μ) :
    (∑ x : Finset A × Ω with (coarse wire k x.1).Nonempty, law.joint x.1 x.2) ≤
      Fintype.card B * bound m k q r := by
  rw [sum_pairs law (coarse wire k) Finset.Nonempty]
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    (coarse_stochastic law wire k hm hq hq1 hr).sum_nonempty_le

/-- Sum over the actual physical pairs, including unsuccessful runs. -/
def mix (law : FaultRecordLaw A Ω) (out : Finset A × Ω → O → ℝ) (o : O) : ℝ :=
  ∑ x, law.joint x.1 x.2 * out x o

theorem mix_isProbDist (law : FaultRecordLaw A Ω) (out : Finset A × Ω → O → ℝ)
    (hout : ∀ x, IsProbDist (out x)) : IsProbDist (mix law out) := by
  constructor
  · intro o
    exact sum_nonneg fun x _ => mul_nonneg (law.joint_nonneg _ _) ((hout x).nonneg o)
  · unfold mix
    rw [sum_comm]
    simp_rw [← mul_sum, (hout _).sum_eq_one, mul_one]
    rw [Fintype.sum_prod_type]
    exact law.stochastic.sum_eq_one

/-- An averaging lemma. The physical good-path theorem must be proved
for the executed program, independently of this inequality. -/
theorem mix_le (law : FaultRecordLaw A Ω) (wire : B × Address m r → Option A)
    (k : ℕ) {μ : ℕ} (hm : ReuseLE wire μ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hr : ∀ a, law.rates a ≤ q ^ μ) (out : Finset A × Ω → O → ℝ)
    (hout : ∀ x, IsProbDist (out x)) {ideal : O → ℝ} (hi : IsProbDist ideal)
    (he : ∀ x, coarse wire k x.1 = ∅ → out x = ideal) :
    statDist (mix law out) ideal ≤ Fintype.card B * bound m k q r := by
  apply le_trans _ (bad_mass law wire k hm hq hq1 hr)
  exact statDist_mixture_le (fun _ => law.joint_nonneg _ _)
    (by rw [Fintype.sum_prod_type]; exact law.stochastic.sum_eq_one) hout hi
    (fun x => (coarse wire k x.1).Nonempty) (fun x h => he x (not_nonempty_iff_eq_empty.mp h))

end

end FTQCLean.AharonovBenOr.PhysicalClock
