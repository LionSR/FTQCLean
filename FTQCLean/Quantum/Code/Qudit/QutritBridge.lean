/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.Lloyd

/-!
# DRAFT qutrit bridge
-/

open Finset Polynomial

namespace QuditBridge

theorem one_sub_X_ne_zero : (1 - X : ℤ[X]) ≠ 0 := fun h => by
  have := congrArg (fun p : ℤ[X] => p.coeff 0) h
  simp at this

theorem one_add_CX_ne_zero (c : ℕ) : (1 + C (c : ℤ) * X : ℤ[X]) ≠ 0 := fun h => by
  have := congrArg (fun p : ℤ[X] => p.coeff 0) h
  simp at this

/-- The Krawtchouk generating polynomial `(1 + cX)^(n−w) (1 − X)^w`. -/
noncomputable def Gk (c n w : ℕ) : ℤ[X] := (1 + C (c : ℤ) * X) ^ (n - w) * (1 - X) ^ w

/-- **The dual recurrence of the Krawtchouk polynomials**, in the point `z`:
`(c+1) j K_j(z) = (c(n−z) + z) K_j(z) − c(n−z) K_j(z+1) − z K_j(z−1)` for `z ≤ n`. -/
theorem krawtchouk_dual (c n j z : ℕ) (hz : z ≤ n) :
    ((c : ℤ) + 1) * j * krawtchouk c n j z =
      ((c : ℤ) * ((n : ℤ) - z) + z) * krawtchouk c n j z -
        (c : ℤ) * ((n : ℤ) - z) * krawtchouk c n j (z + 1) - z * krawtchouk c n j (z - 1) := by
  set G : ℕ → ℤ[X] := Gk c n
  have hG : ∀ w, krawtchouk c n j w = (G w).coeff j := fun w => krawtchouk_eq_coeff c n j w
  -- the polynomial identity, after multiplying by `(1 − X)(1 + cX)`
  have key : (C ((c : ℤ) + 1) * X * derivative (G z)) * ((1 - X) * (1 + C (c : ℤ) * X)) =
      (C ((c : ℤ) * ((n : ℤ) - z) + z) * G z - C ((c : ℤ) * ((n : ℤ) - z)) * G (z + 1) -
        C (z : ℤ) * G (z - 1)) * ((1 - X) * (1 + C (c : ℤ) * X)) := by
    have hd := QuditLloyd.derivative_identity c (n - z) z
    have e1 : C ((c : ℤ) * ((n : ℤ) - z)) * G (z + 1) * (1 + C (c : ℤ) * X) =
        C ((c : ℤ) * ((n : ℤ) - z)) * G z * (1 - X) := by
      rcases Nat.lt_or_ge z n with h | h
      · simp only [G, Gk]
        rw [show n - z = n - (z + 1) + 1 by omega, pow_succ, pow_succ]; ring
      · have : (n : ℤ) - z = 0 := by omega
        simp [this]
    have e2 : C (z : ℤ) * G (z - 1) * (1 - X) = C (z : ℤ) * G z * (1 + C (c : ℤ) * X) := by
      rcases Nat.eq_zero_or_pos z with h | h
      · subst h; simp
      · simp only [G, Gk]
        rw [show n - (z - 1) = n - z + 1 by omega, show z = z - 1 + 1 by omega,
          Nat.add_sub_cancel, pow_succ, pow_succ]; ring
    have hcast : ((n - z : ℕ) : ℤ) = (n : ℤ) - z := by omega
    simp only [hcast] at hd
    have hd' : derivative (G z) * (1 - X) * (1 + C (c : ℤ) * X) = G z *
        (C ((c : ℤ) * ((n : ℤ) - z) - z) - C ((c : ℤ) * ((n : ℤ) - z + z)) * X) := hd
    calc (C ((c : ℤ) + 1) * X * derivative (G z)) * ((1 - X) * (1 + C (c : ℤ) * X))
        = C ((c : ℤ) + 1) * X * (derivative (G z) * (1 - X) * (1 + C (c : ℤ) * X)) := by ring
      _ = C ((c : ℤ) + 1) * X * (G z * (C ((c : ℤ) * ((n : ℤ) - z) - z) -
            C ((c : ℤ) * ((n : ℤ) - z + z)) * X)) := by rw [hd']
      _ = _ := by
          simp only [C_add, C_mul, C_sub, map_natCast, C_1] at e1 e2 ⊢
          linear_combination (1 - X) * e1 + (1 + (c : ℤ[X]) * X) * e2
  have hne : ((1 - X) * (1 + C (c : ℤ) * X) : ℤ[X]) ≠ 0 :=
    mul_ne_zero one_sub_X_ne_zero (one_add_CX_ne_zero c)
  have hpoly := mul_right_cancel₀ hne key
  have hc := congrArg (fun p : ℤ[X] => p.coeff j) hpoly
  simp only [coeff_sub, coeff_C_mul] at hc
  rw [hG z, hG (z + 1), hG (z - 1)]
  rw [← hc]
  rcases j with _ | j
  · simp [mul_assoc]
  · simp only [mul_assoc, coeff_C_mul, coeff_X_mul, coeff_derivative]
    push_cast
    ring

/-- The dual operator: `(Top u)(z) = (c(n−z) + z) u(z) − c(n−z) u(z+1) − z u(z−1)`. -/
def Top (c n : ℕ) (u : ℕ → ℤ) (z : ℕ) : ℤ :=
  ((c : ℤ) * ((n : ℤ) - z) + z) * u z - (c : ℤ) * ((n : ℤ) - z) * u (z + 1) - z * u (z - 1)

/-- The transform `ĝ(z) = ∑_{i ≤ n} g(i) K_i(z)`. -/
def tr (c n : ℕ) (g : ℕ → ℤ) (z : ℕ) : ℤ := ∑ i ∈ range (n + 1), g i * krawtchouk c n i z

/-- Multiplying by `i` on the Fourier side is `Top/(c+1)` on the distance side. -/
theorem tr_mul_id (c n : ℕ) (g : ℕ → ℤ) (z : ℕ) (hz : z ≤ n) :
    ((c : ℤ) + 1) * tr c n (fun i => i * g i) z = Top c n (tr c n g) z := by
  simp only [tr, Top, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have := krawtchouk_dual c n i z hz
  linear_combination g i * this

theorem Top_congr (c n : ℕ) (u v : ℕ → ℤ) (z : ℕ)
    (h : ∀ w, w + 1 ≤ z + 2 → u w = v w) : Top c n u z = Top c n v z := by
  simp only [Top, h z (by omega), h (z + 1) (by omega), h (z - 1) (by omega)]

theorem Top_smul (c n : ℕ) (k : ℤ) (u : ℕ → ℤ) (z : ℕ) :
    Top c n (fun w => k * u w) z = k * Top c n u z := by
  simp only [Top]; ring

/-- **The transform of a quadratically weighted function.** For `z + 1 ≤ n`:
`(c+1)² ∑ (α i² + β i + γ) g(i) K_i(z) = α Top(Top ĝ)(z) + β (c+1) Top ĝ(z) + γ (c+1)² ĝ(z)`. -/
theorem tr_quadratic (c n : ℕ) (g : ℕ → ℤ) (α β γ : ℤ) (z : ℕ) (hz : z + 1 ≤ n) :
    ((c : ℤ) + 1) ^ 2 * tr c n (fun i => (α * i ^ 2 + β * i + γ) * g i) z =
      α * Top c n (Top c n (tr c n g)) z + β * ((c : ℤ) + 1) * Top c n (tr c n g) z +
        γ * ((c : ℤ) + 1) ^ 2 * tr c n g z := by
  have h1 : ∀ w, w ≤ n → ((c : ℤ) + 1) * tr c n (fun i => i * g i) w = Top c n (tr c n g) w :=
    fun w hw => tr_mul_id c n g w hw
  have h2 : ((c : ℤ) + 1) * tr c n (fun i => i * (i * g i)) z =
      Top c n (tr c n fun i => i * g i) z := tr_mul_id c n _ z (by omega)
  have h2' : ((c : ℤ) + 1) ^ 2 * tr c n (fun i => i * (i * g i)) z =
      Top c n (Top c n (tr c n g)) z := by
    rw [sq, mul_assoc, h2, ← Top_smul]
    exact Top_congr c n _ _ z fun w hw => h1 w (by omega)
  have e : tr c n (fun i => (α * i ^ 2 + β * i + γ) * g i) z =
      α * tr c n (fun i => i * (i * g i)) z + β * tr c n (fun i => i * g i) z +
        γ * tr c n g z := by
    simp only [tr, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e, ← h2', ← h1 z (by omega)]
  ring

end QuditBridge
