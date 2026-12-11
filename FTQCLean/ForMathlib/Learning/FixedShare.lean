/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Fixed share: tracking the best expert

Hedge competes with the best *fixed* expert.  When the best expert changes over time one wants
to compete with the best *sequence* of experts `σ 0, σ 1, …` with few switches.  The
*fixed-share* algorithm (Herbster and Warmuth, 1998) does this.  It runs the exponential-weights
update and then redistributes a fraction `α` of the total weight uniformly:

`w_{t+1}(i) = (1 - α) w_t(i) e^{-η ℓ_t(i)} + (α / N) ∑_j w_t(j) e^{-η ℓ_t(j)}`,

starting from `w_0 ≡ 1/N`.

The performance is measured by the *mix loss* `m_t = -(1/η) log (∑_i w_t(i) e^{-η ℓ_t(i)} /
∑_i w_t(i))`.  This is exactly the log loss of the mixture when `η = 1` and the `ℓ` are log
losses, and it upper-bounds the Hedge loss up to `η/8` per round for losses in `[0, 1]`.

**Theorem** (`FixedShare.mixLoss_le`).  For every comparator sequence `σ` with `k` switches
in the first `T` rounds,

`∑_{t<T} m_t ≤ ∑_{t<T} ℓ_t(σ t) + (log N + k log(N/α) + (T - k) log(1/(1-α))) / η`.

The proof:

* the mixing step preserves the total weight, so the mix losses telescope to
  `-(1/η) log W_T` (`sum_mixLoss`);
* following the comparator path keeps at least the weight
  `(1/N) (1-α)^{T-k} (α/N)^k e^{-η L_T(σ)}` (`path_le`).
-/

open Finset Real

namespace FixedShare

variable {ι : Type*} [Fintype ι]

/-- Exponentially discounted weights `v(i) = w(i) e^{-η ℓ(i)}`. -/
noncomputable def v (η : ℝ) (w ℓ : ι → ℝ) (i : ι) : ℝ := w i * exp (-η * ℓ i)

/-- One fixed-share step. -/
noncomputable def step (η α : ℝ) (w ℓ : ι → ℝ) (i : ι) : ℝ :=
  (1 - α) * v η w ℓ i + α / Fintype.card ι * ∑ j, v η w ℓ j

/-- The fixed-share weights. -/
noncomputable def wt (η α : ℝ) (ℓ : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => fun _ => 1 / Fintype.card ι
  | t + 1 => step η α (wt η α ℓ t) (ℓ t)

/-- The mix loss at round `t`. -/
noncomputable def mixLoss (η α : ℝ) (ℓ : ℕ → ι → ℝ) (t : ℕ) : ℝ :=
  -(1 / η) * log ((∑ i, v η (wt η α ℓ t) (ℓ t) i) / ∑ i, wt η α ℓ t i)

/-- Number of switches of `σ` among the transitions `s → s+1`, `s < T`. -/
def switches [DecidableEq ι] (σ : ℕ → ι) (T : ℕ) : ℕ := #{s ∈ range T | σ (s + 1) ≠ σ s}

variable [Nonempty ι] {η α : ℝ} {ℓ : ℕ → ι → ℝ}

lemma card_pos' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos

/-- Mixing preserves the total weight. -/
theorem sum_step (w ℓ' : ι → ℝ) : ∑ i, step η α w ℓ' i = ∑ i, v η w ℓ' i := by
  simp only [step, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  have := (card_pos' (ι := ι)).ne'
  field_simp
  ring

theorem wt_pos (hα0 : 0 ≤ α) (hα1 : α < 1) (t : ℕ) (i : ι) : 0 < wt η α ℓ t i := by
  induction t generalizing i with
  | zero => simp [wt, Fintype.card_pos]
  | succ t ih =>
    simp only [wt, step]
    have h1 : 0 < (1 - α) * v η (wt η α ℓ t) (ℓ t) i :=
      mul_pos (by linarith) (mul_pos (ih i) (exp_pos _))
    have h2 : 0 ≤ α / Fintype.card ι * ∑ j, v η (wt η α ℓ t) (ℓ t) j :=
      mul_nonneg (div_nonneg hα0 card_pos'.le)
        (sum_nonneg fun j _ => (mul_pos (ih j) (exp_pos _)).le)
    linarith

lemma sum_wt_zero : ∑ i, wt η α ℓ 0 i = 1 := by
  simp [wt, card_pos'.ne']

/-- The mix losses telescope. -/
theorem sum_mixLoss (hα0 : 0 ≤ α) (hα1 : α < 1) (T : ℕ) :
    ∑ t ∈ range T, mixLoss η α ℓ t = -(1 / η) * log (∑ i, wt η α ℓ T i) := by
  induction T with
  | zero => simp [sum_wt_zero]
  | succ T ih =>
    rw [sum_range_succ, ih, mixLoss]
    have hW : 0 < ∑ i, wt η α ℓ T i := sum_pos (fun i _ => wt_pos hα0 hα1 T i) univ_nonempty
    have hV : 0 < ∑ i, v η (wt η α ℓ T) (ℓ T) i :=
      sum_pos (fun i _ => mul_pos (wt_pos hα0 hα1 T i) (exp_pos _)) univ_nonempty
    rw [log_div hV.ne' hW.ne']
    change _ = -(1 / η) * log (∑ i, step η α (wt η α ℓ T) (ℓ T) i)
    rw [sum_step]
    ring

/-- **Path lower bound.**  The weight on the comparator `σ t` is at least
`(1/N) (1-α)^{t - k} (α/N)^k e^{-η L_t(σ)}`, where `k` is the number of switches so far. -/
theorem path_le [DecidableEq ι] (hα0 : 0 ≤ α) (hα1 : α < 1) (σ : ℕ → ι) (t : ℕ) :
    1 / Fintype.card ι * (1 - α) ^ (t - switches σ t) * (α / Fintype.card ι) ^ switches σ t *
      exp (-η * ∑ s ∈ range t, ℓ s (σ s)) ≤ wt η α ℓ t (σ t) := by
  induction t with
  | zero => simp [wt, switches]
  | succ t ih =>
    have hN := card_pos' (ι := ι)
    have hk : switches σ t ≤ t := (card_filter_le _ _).trans (card_range t).le
    have hv : v η (wt η α ℓ t) (ℓ t) (σ t) ≤ ∑ j, v η (wt η α ℓ t) (ℓ t) j :=
      single_le_sum (f := fun j => v η (wt η α ℓ t) (ℓ t) j)
        (fun j _ => (mul_pos (wt_pos hα0 hα1 t j) (exp_pos _)).le) (mem_univ _)
    have hexp : exp (-η * ∑ s ∈ range (t + 1), ℓ s (σ s)) =
        exp (-η * ∑ s ∈ range t, ℓ s (σ s)) * exp (-η * ℓ t (σ t)) := by
      rw [sum_range_succ, ← exp_add]; ring_nf
    have hA : 0 ≤ 1 / Fintype.card ι * (1 - α) ^ (t - switches σ t) *
        (α / Fintype.card ι) ^ switches σ t := by
      have : 0 ≤ 1 - α := by linarith
      positivity
    have hstep : wt η α ℓ (t + 1) (σ (t + 1)) =
        (1 - α) * v η (wt η α ℓ t) (ℓ t) (σ (t + 1)) +
          α / Fintype.card ι * ∑ j, v η (wt η α ℓ t) (ℓ t) j := rfl
    have hsum0 : 0 ≤ ∑ j, v η (wt η α ℓ t) (ℓ t) j :=
      sum_nonneg fun j _ => (mul_pos (wt_pos hα0 hα1 t j) (exp_pos _)).le
    have hv0 : ∀ j, 0 ≤ v η (wt η α ℓ t) (ℓ t) j :=
      fun j => (mul_pos (wt_pos hα0 hα1 t j) (exp_pos _)).le
    have hαN : 0 ≤ α / Fintype.card ι := div_nonneg hα0 hN.le
    by_cases hs : σ (t + 1) = σ t
    · -- no switch
      have hsw : switches σ (t + 1) = switches σ t := by
        rw [switches, range_add_one, filter_insert]
        simp only [ne_eq, hs, not_true_eq_false, ↓reduceIte]; rfl
      rw [hsw, show t + 1 - switches σ t = (t - switches σ t) + 1 by omega, hstep, hs, hexp]
      have hmix : 0 ≤ α / Fintype.card ι * ∑ j, v η (wt η α ℓ t) (ℓ t) j :=
        mul_nonneg hαN hsum0
      have key : (1 / Fintype.card ι * (1 - α) ^ (t - switches σ t) *
          (α / Fintype.card ι) ^ switches σ t * exp (-η * ∑ s ∈ range t, ℓ s (σ s))) *
          exp (-η * ℓ t (σ t)) ≤ v η (wt η α ℓ t) (ℓ t) (σ t) :=
        mul_le_mul_of_nonneg_right ih (exp_pos _).le
      have h1α : 0 ≤ 1 - α := by linarith
      calc 1 / (Fintype.card ι : ℝ) * (1 - α) ^ (t - switches σ t + 1) *
            (α / Fintype.card ι) ^ switches σ t *
            (exp (-η * ∑ s ∈ range t, ℓ s (σ s)) * exp (-η * ℓ t (σ t)))
          = (1 - α) * ((1 / Fintype.card ι * (1 - α) ^ (t - switches σ t) *
            (α / Fintype.card ι) ^ switches σ t * exp (-η * ∑ s ∈ range t, ℓ s (σ s))) *
            exp (-η * ℓ t (σ t))) := by ring
        _ ≤ (1 - α) * v η (wt η α ℓ t) (ℓ t) (σ t) := mul_le_mul_of_nonneg_left key h1α
        _ ≤ _ := le_add_of_nonneg_right hmix
    · -- a switch
      have hsw : switches σ (t + 1) = switches σ t + 1 := by
        rw [switches, range_add_one, filter_insert]
        simp only [ne_eq, hs, not_false_eq_true, ↓reduceIte]
        rw [card_insert_of_notMem]
        · rfl
        · simp
      rw [hsw, show t + 1 - (switches σ t + 1) = t - switches σ t by omega, hstep, hexp]
      have key : (1 / Fintype.card ι * (1 - α) ^ (t - switches σ t) *
          (α / Fintype.card ι) ^ switches σ t * exp (-η * ∑ s ∈ range t, ℓ s (σ s))) *
          exp (-η * ℓ t (σ t)) ≤ ∑ j, v η (wt η α ℓ t) (ℓ t) j :=
        (mul_le_mul_of_nonneg_right ih (exp_pos _).le).trans hv
      have hfirst : 0 ≤ (1 - α) * v η (wt η α ℓ t) (ℓ t) (σ (t + 1)) :=
        mul_nonneg (by linarith) (hv0 _)
      calc 1 / (Fintype.card ι : ℝ) * (1 - α) ^ (t - switches σ t) *
            (α / Fintype.card ι) ^ (switches σ t + 1) *
            (exp (-η * ∑ s ∈ range t, ℓ s (σ s)) * exp (-η * ℓ t (σ t)))
          = α / Fintype.card ι * ((1 / Fintype.card ι * (1 - α) ^ (t - switches σ t) *
            (α / Fintype.card ι) ^ switches σ t * exp (-η * ∑ s ∈ range t, ℓ s (σ s))) *
            exp (-η * ℓ t (σ t))) := by ring
        _ ≤ α / Fintype.card ι * ∑ j, v η (wt η α ℓ t) (ℓ t) j :=
            mul_le_mul_of_nonneg_left key hαN
        _ ≤ _ := le_add_of_nonneg_left hfirst

/-- **Fixed-share tracking bound** (Herbster–Warmuth).  For `0 < α < 1`, `η > 0` and every
comparator sequence `σ` with `k = switches σ T` switches,
`∑_{t<T} m_t ≤ ∑_{t<T} ℓ_t(σ t) + (log N + k log(N/α) + (T-k) log(1/(1-α))) / η`. -/
theorem mixLoss_le [DecidableEq ι] (hη : 0 < η) (hα0 : 0 < α) (hα1 : α < 1) (σ : ℕ → ι) (T : ℕ) :
    ∑ t ∈ range T, mixLoss η α ℓ t ≤ ∑ t ∈ range T, ℓ t (σ t) +
      (log (Fintype.card ι) + switches σ T * log (Fintype.card ι / α) +
        (T - switches σ T : ℕ) * log (1 / (1 - α))) / η := by
  rw [sum_mixLoss hα0.le hα1]
  have hN := card_pos' (ι := ι)
  set k := switches σ T
  set L := ∑ t ∈ range T, ℓ t (σ t)
  have hP := path_le (η := η) (ℓ := ℓ) hα0.le hα1 σ T
  have hle : wt η α ℓ T (σ T) ≤ ∑ i, wt η α ℓ T i :=
    single_le_sum (fun i _ => (wt_pos hα0.le hα1 T i).le) (mem_univ _)
  have h1α : 0 < 1 - α := by linarith
  have hlow : 0 < 1 / Fintype.card ι * (1 - α) ^ (T - k) * (α / Fintype.card ι) ^ k *
      exp (-η * L) := by positivity
  have hlog := log_le_log hlow (hP.trans hle)
  rw [log_mul (by positivity) (exp_pos _).ne', log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp, log_pow, log_pow, one_div, log_inv,
    log_div hα0.ne' hN.ne'] at hlog
  rw [one_div (1 - α), log_inv, log_div hN.ne' hα0.ne']
  have hneg : -(1 / η) ≤ 0 := by have := one_div_pos.mpr hη; linarith
  calc -(1 / η) * log (∑ i, wt η α ℓ T i)
      ≤ -(1 / η) * (-log (Fintype.card ι) + ((T - k : ℕ) : ℝ) * log (1 - α) +
          k * (log α - log (Fintype.card ι)) + -η * L) := mul_le_mul_of_nonpos_left hlog hneg
    _ = _ := by field_simp; ring

end FixedShare
