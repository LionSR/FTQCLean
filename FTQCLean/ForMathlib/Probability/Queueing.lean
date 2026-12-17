/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.MetropolisHastings
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Little's law and birth–death queues

* `Queueing.integral_count` and `Queueing.little` (**Little's law**, sample-path form). If
  customers `i` arrive at `a i` and leave at `d i`, all within `[0, T]`, then the time-integral of
  the number in the system equals the total time spent in the system, so
  `L = λ W`: the time-average number in the system `L = (1/T) ∫₀ᵀ N(t) dt` equals the arrival
  rate `λ = n / T` times the average sojourn time `W = (1/n) ∑ (d i - a i)`.
* `Queueing.birthDeath_detailedBalance`, `Queueing.birthDeath_stationary`: the birth–death
  chain on `{0, …, n}` moving up with probability `p`, down with probability `q` and otherwise
  staying put is reversible with respect to `π k = (p / q)^k`, the truncated geometric law of
  the `M/M/1` queue.

## References

* J. D. C. Little, *A proof for the queuing formula L = λW*, Oper. Res. 9 (1961).
* S. Stidham, *A last word on L = λW*, Oper. Res. 22 (1974).
-/

open MeasureTheory Set Finset

namespace Queueing

variable {ι : Type*} [Fintype ι] (a d : ι → ℝ)

/-- Number of customers in the system at time `t`. -/
noncomputable def count (t : ℝ) : ℝ := ∑ i, (Ico (a i) (d i)).indicator 1 t

/-- The time-integral of the number in the system is the total sojourn time. -/
theorem integral_count {T : ℝ} (h : ∀ i, 0 ≤ a i ∧ a i ≤ d i ∧ d i ≤ T) :
    ∫ t in Icc 0 T, count a d t = ∑ i, (d i - a i) := by
  unfold count
  have hint : ∀ i ∈ (univ : Finset ι), Integrable (fun t => (Ico (a i) (d i)).indicator
      (1 : ℝ → ℝ) t) (volume.restrict (Icc 0 T)) := fun i _ =>
    (integrable_const (1 : ℝ)).indicator measurableSet_Ico
  rw [integral_finsetSum univ hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_one measurableSet_Ico, Measure.real, Measure.restrict_apply
    measurableSet_Ico]
  obtain ⟨h1, h2, h3⟩ := h i
  rw [Set.inter_eq_left.2 (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc h1 h3)),
    Real.volume_Ico,
    ENNReal.toReal_ofReal (by linarith)]

/-- **Little's law** `L = λ W`. -/
theorem little {T : ℝ} (hT : 0 < T) (hn : 0 < Fintype.card ι)
    (h : ∀ i, 0 ≤ a i ∧ a i ≤ d i ∧ d i ≤ T) :
    (1 / T) * ∫ t in Icc 0 T, count a d t =
      (Fintype.card ι / T) * ((1 / Fintype.card ι) * ∑ i, (d i - a i)) := by
  rw [integral_count a d h]
  have : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-! ### Birth–death chains -/

open MetropolisHastings Matrix

/-- The birth–death chain on `Fin (n + 1)`. -/
noncomputable def birthDeath (n : ℕ) (p q : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j =>
    if (j : ℕ) = i + 1 then p
    else if (i : ℕ) = j + 1 then q
    else if i = j then 1 - (if (i : ℕ) < n then p else 0) - (if 0 < (i : ℕ) then q else 0)
    else 0

/-- **Detailed balance** for the birth–death chain with respect to `(p / q)^k`. -/
theorem birthDeath_detailedBalance (n : ℕ) {p q : ℝ} (hq : q ≠ 0) :
    DetailedBalance (birthDeath n p q) fun k : Fin (n + 1) => (p / q) ^ (k : ℕ) := by
  intro i j
  simp only [birthDeath]
  split_ifs <;> first
    | omega
    | (subst_vars; rfl)
    | (rw [show (j : ℕ) = i + 1 by omega, pow_succ]; field_simp)
    | (rw [show (i : ℕ) = j + 1 by omega, pow_succ]; field_simp)
    | simp

/-- The truncated geometric law is **stationary** for the birth–death chain. -/
theorem birthDeath_stationary (n : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hpq : p + q ≤ 1) :
    (fun k : Fin (n + 1) => (p / q) ^ (k : ℕ)) ᵥ* birthDeath n p q =
      fun k : Fin (n + 1) => (p / q) ^ (k : ℕ) := by
  refine stationary_of_detailedBalance ⟨fun i j => ?_, fun i => ?_⟩
    (birthDeath_detailedBalance n hq.ne')
  · simp only [birthDeath]
    split_ifs <;> linarith
  · have e : ∀ j, birthDeath n p q i j = (if (j : ℕ) = i + 1 then p else 0) +
        (if (i : ℕ) = j + 1 then q else 0) +
        (if i = j then 1 - (if (i : ℕ) < n then p else 0) - (if 0 < (i : ℕ) then q else 0)
          else 0) := fun j => by
      simp only [birthDeath]
      split_ifs <;> first | omega | (subst_vars; omega) | simp_all
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq univ i]
    simp only [Finset.mem_univ, ↓reduceIte]
    have e1 : ∑ j : Fin (n + 1), (if (j : ℕ) = i + 1 then p else 0) =
        if (i : ℕ) < n then p else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => if k = (i : ℕ) + 1 then p else 0),
        Finset.sum_ite_eq' (Finset.range (n + 1))]
      simp [Finset.mem_range]
    have e2 : ∑ j : Fin (n + 1), (if (i : ℕ) = j + 1 then q else 0) =
        if 0 < (i : ℕ) then q else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => if (i : ℕ) = k + 1 then q else 0)]
      by_cases hi : 0 < (i : ℕ)
      · simp only [hi, ↓reduceIte]
        rw [Finset.sum_eq_single ((i : ℕ) - 1)]
        · rw [ite_eq_left_iff]; intro h; omega
        · intro k _ hk; rw [ite_eq_right_iff]; intro h; omega
        · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
      · simp only [hi, ↓reduceIte]
        exact Finset.sum_eq_zero fun k _ => by rw [ite_eq_right_iff]; intro h; omega
    rw [e1, e2]
    ring

end Queueing
