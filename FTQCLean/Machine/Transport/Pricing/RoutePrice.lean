/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Trial.Route

/-!
# Resource weights on a physical schedule

The same rule covers a hard deadline, an exponential discount and
history-dependent mixtures of the two. The geometric mean of work
and parallel transport may be much smaller than the estimate using
all atoms at every step.
-/

open Real

namespace AtomArray.Transport.PhaseNoise

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params} {c : Conf A}
  {u n d v e R : ℕ} {W : List (Op A) → ℝ} {m Z y : ℝ}

/-- A nonnegative multiplier on the terminal score, uniform over all
physically attainable cut demands. -/
structure RoutePrice (params : Params) (c : Conf A) (u : ℕ) (H : ℕ → ℕ)
    (n d : ℕ) (m Z y : ℝ) (W : List (Op A) → ℝ) : Prop where
  nonneg : ∀ σ, 0 ≤ W σ
  cost : ∀ σ, MovesWithin params c σ u H →
    ∀ tr, Schedule.run (Machine params A) c σ = some tr → ∀ k : ℕ,
      k ^ 2 * d ≤ 108 * n * budget params c σ * work (links params c σ) →
        W σ ≤ exp ((y - min Z k) / m * log 2)

namespace RoutePrice

/-- Discount by the square root of work times parallel displacement.
This test does not require a move law. -/
theorem geometric (params : Params) (c : Conf A) (u n : ℕ) (H : ℕ → ℕ)
    (hd : 2 ≤ d) (hm : 0 < m) :
    RoutePrice params c u H n d m Z 0
      (fun σ => exp (-√(108 * n * budget params c σ * work (links params c σ) / (d : ℝ)) /
        m * log 2)) := by
  refine ⟨fun _ => (exp_pos _).le, ?_⟩
  intro σ _ _ _ k hk
  have hd' : 0 < (d : ℝ) := by exact_mod_cast show 0 < d by omega
  rw [zero_sub, exp_le_exp]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
  apply div_le_div_of_nonneg_right _ hm.le
  rw [neg_le_neg_iff]
  refine (min_le_right _ _).trans ?_
  rw [le_sqrt (by positivity) (by positivity), le_div_iff₀ hd']
  exact_mod_cast hk

/-- Compare any time-dependent price to a physical displacement law.
Use `e = 1` for a velocity limit, or `e = 2` for bounded acceleration
on moves starting and finishing at rest. -/
theorem clock (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (he : 0 < e) (hR : params.rGate2 ≤ (R : ℤ) ^ 2)
    (hg : u * R ≤ v * params.tRydberg ^ e) {p : ℕ → ℝ} (hn : ∀ t, 0 ≤ p t)
    (hcap : ∀ t k : ℕ, u ^ 2 * k ^ 2 * d ≤ 108 * n * Fintype.card A * v ^ 2 * t ^ (2 * e) →
      p t ≤ exp ((y - min Z k) / m * log 2)) :
    RoutePrice params c u (fun t => v * t ^ e) n d m Z y
      (fun σ => p (σ.map ((Machine params A).dur c)).sum) := by
  refine ⟨fun _ => hn _, ?_⟩
  intro σ hm tr hr k hk
  rw [← trace_duration hr]
  apply hcap
  apply cost_time _ (budget_le_time hr he hm hR hg)
  refine hk.trans ((Nat.mul_le_mul_left _ (run_spec hp hsep hr).2.1.work_le).trans_eq ?_)
  ring

private theorem square {k : ℕ} (hd : 2 ≤ d) (hu : 0 < u) (hy : 0 ≤ y)
    (h : (u : ℝ) ^ 2 * k ^ 2 * d ≤ u ^ 2 * y ^ 2 * d) : (k : ℝ) ≤ y := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast show 0 < d by omega
  rw [mul_le_mul_iff_left₀ hd', mul_le_mul_iff_right₀ (by positivity),
    sq_le_sq₀ (by positivity) hy] at h
  exact h

/-- Restrict the test to completions by time `L`. No bound is required
on latency or transport on any of the other histories. -/
theorem deadline {L : ℕ} (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (he : 0 < e) (hR : params.rGate2 ≤ (R : ℤ) ^ 2)
    (hg : u * R ≤ v * params.tRydberg ^ e) (hd : 2 ≤ d) (hu : 0 < u)
    (hm : 0 < m) (hy : 0 ≤ y)
    (hcap : (108 : ℝ) * n * Fintype.card A * v ^ 2 * L ^ (2 * e) ≤ u ^ 2 * y ^ 2 * d) :
    RoutePrice params c u (fun t => v * t ^ e) n d m Z y
      (fun σ => if (σ.map ((Machine params A).dur c)).sum ≤ L then 1 else 0) := by
  refine clock hp hsep he hR hg (p := fun t => if t ≤ L then 1 else 0)
    (fun t => by split <;> norm_num) ?_
  intro t k hk
  by_cases ht : t ≤ L
  · rw [ite_eq_left ht, one_le_exp_iff]
    apply mul_nonneg _ (log_nonneg (by norm_num))
    apply div_nonneg _ hm.le
    apply sub_nonneg.mpr
    refine (min_le_right _ _).trans ?_
    apply square hd hu hy
    exact le_trans (by exact_mod_cast hk.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left ht _))) hcap
  rw [ite_eq_right ht]
  exact (exp_pos _).le

/-- **Linear price for a nonlinear move law.** If transport could
pay the full demand in time `τ`, charge only the fraction of `τ`
actually used. Before `τ`, raising this fraction to a higher power
only decreases it. Beyond `τ`, the trivial score cap suffices.
This controls mean latency even for quadratic displacement. -/
theorem laplace {τ : ℝ} (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (he : 0 < e) (hR : params.rGate2 ≤ (R : ℤ) ^ 2)
    (hg : u * R ≤ v * params.tRydberg ^ e) (hd : 2 ≤ d) (hu : 0 < u)
    (hm : 0 < m) (hZ : 0 ≤ Z) (hτ : 0 < τ)
    (hcap : (108 : ℝ) * n * Fintype.card A * v ^ 2 * τ ^ (2 * e) ≤ u ^ 2 * Z ^ 2 * d) :
    RoutePrice params c u (fun t => v * t ^ e) n d m Z 0
      (fun σ => exp (-(Z * ((σ.map ((Machine params A).dur c)).sum / τ)) / m * log 2)) := by
  refine clock hp hsep he hR hg (p := fun t => exp (-(Z * (t / τ)) / m * log 2))
    (fun _ => (exp_pos _).le) ?_
  intro t k hk
  rw [zero_sub, exp_le_exp]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
  apply div_le_div_of_nonneg_right _ hm.le
  rw [neg_le_neg_iff]
  rcases le_total (t / τ) 1 with ht | ht
  · refine (min_le_right _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (pow_le_of_le_one (by positivity) ht he.ne') hZ))
    apply square hd hu (by positivity)
    have hl := mul_le_mul_of_nonneg_right hcap (by positivity : 0 ≤ (t / τ) ^ (2 * e))
    have heq : τ ^ (2 * e) * (t / τ) ^ (2 * e) = (t : ℝ) ^ (2 * e) := by
      rw [← mul_pow, mul_div_cancel₀ _ hτ.ne']
    rw [mul_assoc _ (τ ^ _) _, heq] at hl
    refine le_trans (by exact_mod_cast hk) (hl.trans_eq ?_)
    rw [mul_comm 2 e, pow_mul]
    ring
  exact (min_le_left _ _).trans (le_mul_of_one_le_right hZ ht)

end RoutePrice

end AtomArray.Transport.PhaseNoise
