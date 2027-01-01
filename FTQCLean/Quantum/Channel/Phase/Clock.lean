/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Phase.Law

/-!
# Independent dephasing with a separate clock for each atom

Binary convolution adds elapsed times on each atom. In particular an
independent phase word may be split by sites and by time, or recombined
at a common cut. The clocks here count natural time units.
-/

open Finset Real

namespace KrausFamily

variable {A : Type} [Fintype A] [DecidableEq A] {T₂ : ℝ}

local notation "Word" => A → F2

/-- Phase noise accumulated over `d i` time units on each atom `i`. -/
noncomputable def clockLaw (T₂ : ℝ) (d : A → ℕ) : Word → ℝ :=
  phaseLaw (fun i => t2DephasingParam T₂ (d i))

omit [DecidableEq A] in
theorem clockLaw_nonneg (hT : 0 < T₂) (d : A → ℕ) (x : Word) :
    0 ≤ clockLaw T₂ d x :=
  phaseLaw_nonneg (fun _ => t2DephasingParam_nonneg hT (by positivity))
    (fun _ => t2DephasingParam_le_one) _

omit [DecidableEq A] in
theorem clockLaw_support {d : A → ℕ} {x : Word} (hx : clockLaw T₂ d x ≠ 0)
    {i : A} (hi : d i = 0) : x i = 0 := by
  by_contra hn
  apply hx
  exact prod_eq_zero (mem_univ i) (by simp [hi, hn, t2DephasingParam])

omit [DecidableEq A] in
theorem clockLaw_zero (T₂ : ℝ) (x : Word) :
    clockLaw T₂ 0 x = if x = 0 then 1 else 0 := by
  classical
  split_ifs with h
  · simp [h, clockLaw, phaseLaw, t2DephasingParam]
  by_contra hn
  exact h (funext fun _ => clockLaw_support hn rfl)

theorem clockLaw_add (T₂ : ℝ) (d e : A → ℕ) (x : Word) :
    clockLaw T₂ (d + e) x = ∑ y, clockLaw T₂ d y * clockLaw T₂ e (y + x) := by
  let p := fun i => t2DephasingParam T₂ (d i)
  let q := fun i => t2DephasingParam T₂ (e i)
  let f := fun i (b : F2) => (if b = 0 then 1 - p i else p i) *
    (if b + x i = 0 then 1 - q i else q i)
  simp only [clockLaw, phaseLaw, ← Finset.prod_mul_distrib, Pi.add_apply]
  rw [← Fintype.prod_sum f]
  refine prod_congr rfl fun i _ => ?_
  rw [show (∑ b, f i b) = f i 0 + f i 1 from Fin.sum_univ_two (f i)]
  rcases F2.eq_zero_or_eq_one (x i) with hi | hi <;>
    simp [hi, f, p, q, t2DephasingParam, F2.add_self, add_div, exp_add] <;> ring

/-- Average over a hidden phase word. -/
noncomputable def clockAvg (T₂ : ℝ) (d : A → ℕ) (F : Word → ℝ) : ℝ :=
  ∑ x, clockLaw T₂ d x * F x

theorem clockAvg_zero (T₂ : ℝ) (F : Word → ℝ) : clockAvg T₂ 0 F = F 0 := by
  simp [clockAvg, clockLaw_zero]

/-- Independent phase words add their clocks. -/
theorem clockAvg_add (T₂ : ℝ) (d e : A → ℕ) (F : Word → ℝ) :
    clockAvg T₂ (d + e) F = clockAvg T₂ d (fun x => clockAvg T₂ e (fun y => F (x + y))) := by
  simp only [clockAvg, clockLaw_add, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft x)]
  simp only [Equiv.coe_addLeft, ← add_assoc, F2.vec_add_self, zero_add, mul_assoc]

theorem clockAvg_comm (T₂ : ℝ) (d e : A → ℕ) (F : Word → Word → ℝ) :
    clockAvg T₂ d (fun x => clockAvg T₂ e (F x)) =
      clockAvg T₂ e (fun y => clockAvg T₂ d (fun x => F x y)) := by
  simp only [clockAvg, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem clockAvg_congr {d : A → ℕ} {F G : Word → ℝ}
    (h : ∀ x, clockLaw T₂ d x ≠ 0 → F x = G x) :
    clockAvg T₂ d F = clockAvg T₂ d G := by
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : clockLaw T₂ d x = 0
  · rw [hx, zero_mul, zero_mul]
  rw [h x hx]

theorem clockAvg_witness (hT : 0 < T₂) (d : A → ℕ) (F : Word → ℝ) :
    ∃ x, clockAvg T₂ d F ≤ F x := by
  obtain ⟨x, _, hx⟩ := exists_max_image univ F univ_nonempty
  refine ⟨x, (sum_le_sum fun y hy =>
    mul_le_mul_of_nonneg_left (hx y hy) (clockLaw_nonneg hT d y)).trans_eq ?_⟩
  rw [← Finset.sum_mul, clockLaw, sum_phaseLaw, one_mul]

end KrausFamily
