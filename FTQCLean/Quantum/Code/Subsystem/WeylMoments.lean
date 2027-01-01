/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Enumerators.WeylAdjacency

/-!
# Moments of the weight of a Weyl label

Two functions with the same Fourier transform on a ball integrate
every polynomial in the weight of degree at most the radius equally.
The functions can be signed. This form is useful when comparing an
input code with its possibly much larger noisy image.
-/

open Finset Polynomial

namespace QuditPauli

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g : Symp ι (ZMod d) → ℝ} {t : ℕ}

private theorem weight_fourier [Nonempty ι] (hd : 1 < d)
    (f : Symp ι (ZMod d) → ℝ) (x : Symp ι (ZMod d)) :
    weylFourier (fun y ↦ (Symp.weight y : ℝ) * f y) x =
      weylDegree ι d / (d : ℝ) ^ 2 *
        (weylFourier f x - weylNeighborMean (weylFourier f) x) := by
  have hp : 0 < weylDegree ι d := by
    have := Nat.sub_pos_of_lt (one_lt_pow₀ hd (show 2 ≠ 0 by decide))
    unfold weylDegree
    positivity
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [weylNeighborMean_weylFourier]
  simp only [weylFourier, weylMultiplier_eq hd, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  field_simp
  ring

/-- Multiplication by the weight loses at most one degree of agreement. -/
theorem weight_moment_step (hd : 1 < d) (h : ∀ x, Symp.weight x ≤ t + 1 →
    weylFourier f x = weylFourier g x) (x) (hx : Symp.weight x ≤ t) :
    weylFourier (fun y ↦ (Symp.weight y : ℝ) * f y) x =
      weylFourier (fun y ↦ (Symp.weight y : ℝ) * g y) x := by
  cases isEmpty_or_nonempty ι with
  | inl hi =>
    have hz (y : Symp ι (ZMod d)) : Symp.weight y = 0 :=
      Nat.eq_zero_of_le_zero ((Symp.weight_le_card _).trans (by simp))
    simp [hz]
  | inr hi =>
    have hh : weylNeighborMean (weylFourier f) x = weylNeighborMean (weylFourier g) x := by
      unfold weylNeighborMean
      congr 1
      refine sum_congr rfl fun z hz ↦ h _ ?_
      rw [sub_eq_add_neg]
      exact (Symp.weight_add_le _ _).trans
        (Nat.add_le_add hx (by rw [Symp.weight_neg, (mem_filter.mp hz).2]))
    rw [weight_fourier hd, weight_fourier hd, hh, h x (by omega)]

theorem weight_moment_pow (hd : 1 < d)
    (h : ∀ x, Symp.weight x ≤ t → weylFourier f x = weylFourier g x) :
    ∑ y, (Symp.weight y : ℝ) ^ t * f y = ∑ y, (Symp.weight y : ℝ) ^ t * g y := by
  induction t generalizing f g with
  | zero =>
    have he := h 0 (by simp)
    rw [weylFourier_zero, weylFourier_zero] at he
    simpa only [pow_zero, one_mul] using mul_left_cancel₀ (by positivity) he
  | succ t ih =>
    simpa only [pow_succ, mul_assoc] using ih (weight_moment_step hd h)

/-- Matching Fourier coefficients on the t-ball implies matching
weight moments through order t, also for signed weights. -/
theorem weight_moments (hd : 1 < d)
    (h : ∀ x, Symp.weight x ≤ t → weylFourier f x = weylFourier g x)
    {p : ℝ[X]} (hp : p.natDegree ≤ t) :
    ∑ y, p.eval (Symp.weight y : ℝ) * f y =
      ∑ y, p.eval (Symp.weight y : ℝ) * g y := by
  simp only [eval_eq_sum_range, sum_mul, mul_assoc]
  rw [sum_comm, sum_comm (s := univ) (t := range _)]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← mul_sum, ← mul_sum]
  exact congrArg (p.coeff j * ·) (weight_moment_pow hd fun x hx ↦
    h x (hx.trans ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hp)))

end QuditPauli
