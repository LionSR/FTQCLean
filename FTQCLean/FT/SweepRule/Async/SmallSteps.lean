/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SweepRule.Async.Independence
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import QICLean.Analysis.Exponential.ProductFormula

/-!
# From small steps to a Markov chain in continuous time

A finite set `J` of events. In a small step the events are independent, with the probabilities
`q r j`, and a set `Φ` of events changes the state by `step Φ`.

* `tendsto_pow_exp`: `M(t / n) ^ n → exp (t G)` if `M 0 = 1` and `G` is the derivative at `0`.
* `hasDerivAt_stepOp`: **the derivative of the small step is the generator in which every event `j`
  happens alone, with the rate `r j`.** What two events do together does not matter.
* `sum_path`: the sum over all histories of `n` small steps.
-/

open Finset Filter Topology

namespace SweepRule.SmallSteps

open Dim (faultWeight_eq_prod_ite)

/-! ### Powers of a small step -/

theorem tendsto_pow_exp {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (h1 : ‖(1 : A)‖ ≤ 1) {M : ℝ → A} {G : A} (hM : HasDerivAt M G 0) (hM0 : M 0 = 1) (t : ℝ) :
    Tendsto (fun n : ℕ => M (t / n) ^ n) atTop (𝓝 (NormedSpace.exp (t • G))) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  -- the first order of a function with the derivative `G`
  have key : ∀ {F : ℝ → A}, HasDerivAt F G 0 → F 0 = 1 →
      Tendsto (fun n : ℕ => (n : ℝ) • (F (t / n) - 1)) atTop (𝓝 (t • G)) := by
    intro F hF hF0
    have h2 : HasDerivAt (fun s => F (t * s)) (t • G) 0 := by
      have h3 : HasDerivAt (fun s : ℝ => t * s) t 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul t
      exact HasDerivAt.scomp (0 : ℝ) (by simpa using hF) h3
    have h3 := h2.tendsto_slope_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ), eventually_atTop.2 ⟨1, fun n hn => by
        have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        simpa using this⟩⟩)
    refine h3.congr fun n => ?_
    simp [hF0, div_eq_mul_inv]
  have hE : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • G)) G 0 := by
    simpa [NormedSpace.exp_zero] using hasDerivAt_exp_smul_const (𝕂 := ℝ) G (0 : ℝ)
  have hA := key hM hM0
  have hB := key hE (by simp [NormedSpace.exp_zero])
  set C := ‖t • G‖ + 1
  have hbound : ∀ {F : ℝ → A}, Tendsto (fun n : ℕ => (n : ℝ) • (F (t / n) - 1)) atTop
      (𝓝 (t • G)) → ∀ᶠ n : ℕ in atTop, ‖F (t / n)‖ ≤ Real.exp (C / n) := by
    intro F hF
    filter_upwards [hF.norm.eventually_le_const (lt_add_one _), eventually_ge_atTop 1] with n h2 h3
    have hn : (0 : ℝ) < n := by exact_mod_cast h3
    rw [norm_smul, Real.norm_natCast, mul_comm, ← le_div_iff₀ hn] at h2
    calc _ = ‖1 + (F (t / n) - 1)‖ := by rw [add_sub_cancel]
      _ ≤ 1 + C / n := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ _ := by linarith [Real.add_one_le_exp (C / n)]
  have hdiff : Tendsto (fun n : ℕ => Real.exp C * ‖(n : ℝ) • (M (t / n) - 1) -
      (n : ℝ) • (NormedSpace.exp ((t / n) • G) - 1)‖) atTop (𝓝 0) := by
    simpa using ((hA.sub hB).norm.const_mul (Real.exp C))
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hdiff
  filter_upwards [hbound hA, hbound (F := fun s => NormedSpace.exp (s • G)) hB,
    eventually_ge_atTop 1] with n h2 h3 h4
  have hn : (0 : ℝ) < n := by exact_mod_cast h4
  have h5 : NormedSpace.exp ((t / n) • G) ^ n = NormedSpace.exp (t • G) := by
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ hn.ne']
  rw [← h5, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_natCast]
  refine (ProductFormula.norm_pow_sub_pow_le h2 h3 n).trans ?_
  have h6 : Real.exp (C / n) ^ (n - 1) ≤ Real.exp C := by
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    rw [mul_div_assoc', div_le_iff₀ hn, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le n 1) (by positivity)
  calc _ ≤ n * Real.exp C * ‖M (t / n) - NormedSpace.exp ((t / n) • G)‖ := by gcongr
    _ = _ := by ring

/-! ### The small step -/

variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]

/-- The change of a distribution by the map `f`. -/
noncomputable def push (f : S → S) : (S → ℝ) →L[ℝ] (S → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun μ b => ∑ a, if f a = b then μ a else 0
      map_add' := fun μ ν => by
        funext b
        rw [Pi.add_apply, ← sum_add_distrib]
        exact sum_congr rfl fun a _ => by split_ifs <;> simp
      map_smul' := fun c μ => by
        funext b
        simp [mul_sum] }

theorem push_apply (f : S → S) (μ : S → ℝ) (b : S) :
    push f μ b = ∑ a, if f a = b then μ a else 0 := rfl

theorem push_id : push (id : S → S) = 1 := by
  ext μ b
  simp [push_apply]

/-- The expectation of `g`. -/
theorem sum_push (f : S → S) (μ g : S → ℝ) : ∑ b, push f μ b * g b = ∑ a, μ a * g (f a) := by
  simp only [push_apply, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by simp

/-- One small step, with the probabilities `r j` of the events. -/
noncomputable def stepOp (step : Finset J → S → S) (r : J → ℝ) : (S → ℝ) →L[ℝ] (S → ℝ) :=
  ∑ Φ, faultWeight r Φ • push (step Φ)

theorem sum_stepOp (step : Finset J → S → S) (r : J → ℝ) (μ g : S → ℝ) :
    ∑ b, stepOp step r μ b * g b = ∑ Φ, faultWeight r Φ * ∑ a, μ a * g (step Φ a) := by
  have h : ∀ b, stepOp step r μ b = ∑ Φ, faultWeight r Φ * push (step Φ) μ b := fun b => by
    simp [stepOp]
  simp only [h, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun Φ _ => by rw [← mul_sum, sum_push]

/-- The generator: every event `j` happens alone, with the rate `r j`. -/
noncomputable def gen (step : Finset J → S → S) (r : J → ℝ) : (S → ℝ) →L[ℝ] (S → ℝ) :=
  ∑ j, r j • (push (step {j}) - 1)

theorem stepOp_zero {step : Finset J → S → S} (h : step ∅ = id) : stepOp step 0 = 1 := by
  rw [stepOp, sum_eq_single ∅ (fun Φ _ hΦ => ?_) (by simp), h, push_id]
  · simp [faultWeight]
  · obtain ⟨j, hj⟩ := ne_empty_iff_nonempty.1 hΦ
    rw [faultWeight, prod_eq_zero hj rfl, zero_mul, zero_smul]

/-- **The derivative of the small step is the generator.** -/
theorem hasDerivAt_stepOp {step : Finset J → S → S} (h : step ∅ = id) (r : J → ℝ) :
    HasDerivAt (fun q : ℝ => stepOp step fun j => q * r j) (gen step r) 0 := by
  have h1 : ∀ Φ : Finset J, HasDerivAt (fun q : ℝ => faultWeight (fun j => q * r j) Φ)
      (∑ j, (if Φ ⊆ {j} then 1 else 0) * (if j ∈ Φ then r j else -r j)) 0 := by
    intro Φ
    have h2 : ∀ j ∈ (univ : Finset J), HasDerivAt
        (fun q : ℝ => if j ∈ Φ then q * r j else 1 - q * r j) (if j ∈ Φ then r j else -r j) 0 := by
      intro j _
      have h3 : HasDerivAt (fun q : ℝ => q * r j) (r j) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (r j)
      split_ifs
      · exact h3
      · simpa using h3.const_sub 1
    have h4 := HasDerivAt.fun_finsetProd h2
    simp only [faultWeight_eq_prod_ite]
    refine h4.congr_deriv (sum_congr rfl fun j _ => ?_)
    rw [smul_eq_mul]
    congr 1
    have h5 : ∀ k, (if k ∈ Φ then (0 : ℝ) * r k else 1 - 0 * r k) = if k ∉ Φ then 1 else 0 :=
      fun k => by by_cases hk : k ∈ Φ <;> simp [hk]
    simp only [h5]
    by_cases hs : Φ ⊆ {j}
    · rw [ite_eq_left hs]
      exact prod_eq_one fun k hk => ite_eq_left fun hk' =>
        (mem_erase.1 hk).1 (mem_singleton.1 (hs hk'))
    · obtain ⟨k, hk, hkj⟩ := not_subset.1 hs
      rw [ite_eq_right hs]
      exact prod_eq_zero (mem_erase.2 ⟨by simpa using hkj, mem_univ k⟩) (by simp [hk])
  have h2 := HasDerivAt.fun_sum fun Φ (_ : Φ ∈ (univ : Finset (Finset J))) =>
    (h1 Φ).smul_const (push (step Φ))
  refine h2.congr_deriv ?_
  simp only [sum_smul]
  rw [sum_comm, gen]
  refine sum_congr rfl fun j _ => ?_
  have h3 : ∀ Φ : Finset J, ((if Φ ⊆ {j} then (1 : ℝ) else 0) * if j ∈ Φ then r j else -r j) •
      push (step Φ) = if Φ ∈ ({∅, {j}} : Finset (Finset J)) then
        (if j ∈ Φ then r j else -r j) • push (step Φ) else 0 := by
    intro Φ
    have : Φ ∈ ({∅, {j}} : Finset (Finset J)) ↔ Φ ⊆ {j} := by
      rw [mem_insert, mem_singleton, subset_singleton_iff]
    simp only [this]
    split_ifs <;> simp
  rw [sum_congr rfl fun Φ _ => h3 Φ, sum_ite_mem, univ_inter,
    sum_pair (singleton_nonempty j).ne_empty.symm, h, push_id]
  simp [sub_eq_neg_add]

/-! ### Histories -/

/-- The events of the round `t`. -/
def slice {n : ℕ} (Φ : Finset (Fin n × J)) (t : ℕ) : Finset J :=
  univ.filter fun j => ∃ h : t < n, (⟨t, h⟩, j) ∈ Φ

/-- The state after `n` rounds. -/
def run (step : Finset J → S → S) (ω : ℕ → Finset J) (x : S) : ℕ → S
  | 0 => x
  | t + 1 => step (ω t) (run step ω x t)

/-- The distribution after `n` rounds, with the probabilities `R t j`. -/
noncomputable def law (step : Finset J → S → S) (R : ℕ → J → ℝ) (x : S) : ℕ → S → ℝ
  | 0 => Pi.single x 1
  | t + 1 => stepOp step (R t) (law step R x t)

omit [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J] in
theorem run_congr {step : Finset J → S → S} {ω ω' : ℕ → Finset J} {x : S} : ∀ {n : ℕ},
    (∀ t < n, ω t = ω' t) → run step ω x n = run step ω' x n
  | 0, _ => rfl
  | n + 1, h => by
    rw [run, run, run_congr fun t ht => h t (by omega), h n n.lt_succ_self]

/-- **The sum over all histories.** -/
theorem sum_path (step : Finset J → S → S) (R : ℕ → J → ℝ) (x : S) (g : S → ℝ) (n : ℕ) :
    ∑ Φ : Finset (Fin n × J), faultWeight (fun l => R l.1 l.2) Φ * g (run step (slice Φ) x n) =
      ∑ a, law step R x n a * g a := by
  induction n generalizing g with
  | zero =>
    have : ∀ Φ : Finset (Fin 0 × J), Φ = ∅ := fun Φ => eq_empty_of_isEmpty Φ
    rw [Fintype.sum_eq_single ∅ fun Φ h => absurd (this Φ) h]
    simp [faultWeight, run, law, Pi.single_apply]
  | succ n ih =>
    let e : Finset (Fin (n + 1) × J) → Finset (Fin n × J) × Finset J := fun Φ =>
      (univ.filter fun l => (l.1.castSucc, l.2) ∈ Φ, slice Φ n)
    let e' : Finset (Fin n × J) × Finset J → Finset (Fin (n + 1) × J) := fun z =>
      univ.filter fun l => if h : (l.1 : ℕ) < n then (⟨l.1, h⟩, l.2) ∈ z.1 else l.2 ∈ z.2
    have hsum : ∑ Φ : Finset (Fin (n + 1) × J), faultWeight (fun l => R l.1 l.2) Φ *
        g (run step (slice Φ) x (n + 1)) = ∑ z : Finset (Fin n × J) × Finset J,
          faultWeight (fun l => R l.1 l.2) z.1 * faultWeight (R n) z.2 *
            g (step z.2 (run step (slice z.1) x n)) := by
      refine sum_nbij' e e' (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun Φ _ => ?_)
        (fun z _ => ?_) fun Φ _ => ?_
      · ext ⟨i, j⟩
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [e, e', slice, Fin.last]
      · refine Prod.ext ?_ ?_
        · ext ⟨i, j⟩
          simp [e, e']
        · ext j
          simp [e, e', slice]
      · have h1 : run step (slice Φ) x n = run step (slice (e Φ).1) x n :=
          run_congr fun t ht => by
            ext j
            simp [e, slice, ht, Nat.lt_succ_of_lt ht]
        rw [run, h1]
        congr 1
        simp only [faultWeight_eq_prod_ite, Fintype.prod_prod_type]
        rw [Fin.prod_univ_castSucc]
        simp [e, slice, Fin.last]
    rw [hsum, Fintype.sum_prod_type_right]
    have h2 : ∀ X : Finset J, ∑ Φ : Finset (Fin n × J), faultWeight (fun l => R l.1 l.2) Φ *
        faultWeight (R n) X * g (step X (run step (slice Φ) x n)) =
          faultWeight (R n) X * ∑ a, law step R x n a * g (step X a) := fun X => by
      rw [← ih fun a => g (step X a), mul_sum]
      exact sum_congr rfl fun Φ _ => by ring
    rw [sum_congr rfl fun X _ => h2 X, law, sum_stepOp]

end SweepRule.SmallSteps
