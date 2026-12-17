/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.FenchelConjugate

/-!
# Proximal operators and the Moreau envelope

For `f : E → ℝ`, a proximal map is a map `p` with `x - p x ∈ ∂f(p x)` for all `x` (the
optimality condition of `p x = argmin_z f z + ½‖z - x‖²`). The Moreau envelope is
`e_f x = f (p x) + ½‖x - p x‖²`.

* `Moreau.prox_min`: `p x` minimises `z ↦ f z + ½‖z - x‖²`, with the quadratic growth
  `f (p x) + ½‖x - p x‖² + ½‖z - p x‖² ≤ f z + ½‖z - x‖²`; in particular `e_f ≤ f`.
* `Moreau.env_lower`, `Moreau.env_upper` (**gradient of the envelope**):
  `e(x) + ⟨x - p x, z - x⟩ ≤ e(z) ≤ e(x) + ⟨x - p x, z - x⟩ + ½‖z - x‖²`, so `e_f` is
  differentiable with gradient `x - p x` and the gradient is `1`-Lipschitz.
* `Moreau.conj_subdiff`: if `y = x - p x` then `p x ∈ ∂f*(y)`, so `x ↦ x - p x` is a proximal
  map of `f*` (**Moreau's decomposition** `x = prox_f x + prox_{f*} x`).
* `Moreau.env_add_env_conj`: `e_f x + e_{f*} x = ½‖x‖²`.
* `Moreau.env_ge_of_lipschitz` (**smoothing accuracy**): if `f` is `G`-Lipschitz then
  `f x - G²/2 ≤ e_f x ≤ f x`, so the envelope is a `1`-smooth `G²/2`-approximation of `f`.

## References

* J.-J. Moreau, *Proximité et dualité dans un espace hilbertien*, Bull. Soc. Math. France 93
  (1965).
* N. Parikh, S. Boyd, *Proximal algorithms*, Found. Trends Optim. 1 (2014), §2–3.
-/

open MonoOp Fenchel

namespace Moreau

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : E → ℝ} {p : E → E}

/-- A proximal map of `f`. -/
def IsProx (f : E → ℝ) (p : E → E) : Prop := ∀ x, x - p x ∈ subdiff f (p x)

/-- The Moreau envelope. -/
noncomputable def env (f : E → ℝ) (p : E → E) (x : E) : ℝ := f (p x) + ‖x - p x‖ ^ 2 / 2

/-- **The proximal point is a strict minimiser.** -/
theorem prox_min (hp : IsProx f p) (x z : E) :
    f (p x) + ‖x - p x‖ ^ 2 / 2 + ‖z - p x‖ ^ 2 / 2 ≤ f z + ‖z - x‖ ^ 2 / 2 := by
  have h := hp x z
  have e : z - x = (z - p x) - (x - p x) := by abel
  have h2 := norm_sub_sq_real (z - p x) (x - p x)
  rw [real_inner_comm] at h2
  rw [e, h2]
  linarith

theorem env_le (hp : IsProx f p) (x : E) : env f p x ≤ f x := by
  have := prox_min hp x x
  unfold env
  rw [sub_self, norm_zero] at this
  nlinarith [sq_nonneg ‖x - p x‖]

/-- **Lower gradient inequality for the envelope.** -/
theorem env_lower (hp : IsProx f p) (x z : E) :
    env f p x + inner ℝ (x - p x) (z - x) ≤ env f p z := by
  have h := hp x (p z)
  unfold env
  set u := x - p x
  set v := z - p z
  have e : p z - p x = (u - v) + (z - x) := by simp only [u, v]; abel
  rw [e, inner_add_right, inner_sub_right, real_inner_self_eq_norm_sq] at h
  have := sq_nonneg ‖u - v‖
  rw [norm_sub_sq_real] at this
  linarith

/-- **Upper gradient inequality for the envelope.** -/
theorem env_upper (hp : IsProx f p) (x z : E) :
    env f p z ≤ env f p x + inner ℝ (x - p x) (z - x) + ‖z - x‖ ^ 2 / 2 := by
  have h := prox_min hp z (p x)
  unfold env
  have e : p x - z = -((z - x) + (x - p x)) := by abel
  rw [e, norm_neg, norm_add_sq_real, real_inner_comm] at h
  nlinarith [sq_nonneg ‖p x - p z‖, norm_nonneg (p x - p z)]

/-- **Moreau decomposition**: `p x ∈ ∂f*(x - p x)`. -/
theorem conj_subdiff (hp : IsProx f p) (hb : ∀ y, Bdd f y) (x : E) :
    p x ∈ subdiff (conj f) (x - p x) := by
  intro w
  have h1 := conj_eq_of_subdiff (hp x)
  have h2 := le_conj (hb w) (p x)
  rw [h1, inner_sub_right, real_inner_comm w (p x), real_inner_comm (x - p x) (p x)]
  linarith

/-- `x ↦ x - p x` is a proximal map of `f*`. -/
theorem isProx_conj (hp : IsProx f p) (hb : ∀ y, Bdd f y) :
    IsProx (conj f) (fun x => x - p x) := fun x => by
  simpa only [sub_sub_cancel] using conj_subdiff hp hb x

/-- **Envelope identity** `e_f + e_{f*} = ½‖·‖²`. -/
theorem env_add_env_conj (hp : IsProx f p) (x : E) :
    env f p x + env (conj f) (fun x => x - p x) x = ‖x‖ ^ 2 / 2 := by
  unfold env
  rw [conj_eq_of_subdiff (hp x), sub_sub_cancel]
  have e : x = (x - p x) + p x := by abel
  conv_rhs => rw [e]
  rw [norm_add_sq_real]
  ring

omit [InnerProductSpace ℝ E] in
/-- **Smoothing accuracy of the Moreau envelope.** -/
theorem env_ge_of_lipschitz {G : ℝ} (hf : ∀ a b, |f a - f b| ≤ G * ‖a - b‖) (x : E) :
    f x - G ^ 2 / 2 ≤ env f p x := by
  unfold env
  have h := (abs_le.1 (hf x (p x))).2
  nlinarith [sq_nonneg (‖x - p x‖ - G)]

end Moreau
