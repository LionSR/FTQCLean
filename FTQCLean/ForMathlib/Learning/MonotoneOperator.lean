/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.FirmlyNonexpansive

/-!
# Monotone operators, resolvents and the proximal point method

A set-valued operator `A : E → Set E` on a real inner product space is *monotone* if
`⟨u - u', v - v'⟩ ≥ 0` whenever `v ∈ A u` and `v' ∈ A u'`. Its *resolvent* with parameter
`γ > 0` sends `x` to the point `u` with `x ∈ u + γ A u`. Here a resolvent is any map `J` with
`x - J x ∈ γ A (J x)`, which is how it enters the proximal point method `x_{k+1} = J x_k`.

* `MonoOp.subdiff_monotone`: the subdifferential of any function is monotone.
* `MonoOp.resolvent_unique`: for monotone `A` and `γ > 0` the equation `x = u + γ v`,
  `v ∈ A u`, has at most one solution `u`.
* `MonoOp.resolvent_firmly`: **resolvents of monotone operators are firmly nonexpansive**.
* `MonoOp.fixed_iff_zero`: fixed points of the resolvent are exactly the zeros of `A`.
* `MonoOp.resolvent_contract`: for `μ`-strongly monotone `A`,
  `(1 + γμ) ‖J x - J y‖ ≤ ‖x - y‖`, so the proximal point method converges linearly.
* `MonoOp.prox_point_rate`: the proximal point method satisfies
  `(K + 1) ‖x_K - J x_K‖² ≤ ‖x₀ - p‖²` for every zero `p` of `A`.

## References

* R. T. Rockafellar, *Monotone operators and the proximal point algorithm*, SIAM J. Control
  Optim. 14 (1976).
* G. J. Minty, *Monotone (nonlinear) operators in Hilbert space*, Duke Math. J. 29 (1962).
-/

namespace MonoOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Monotone set-valued operators. -/
def Monotone (A : E → Set E) : Prop :=
  ∀ u u' v v', v ∈ A u → v' ∈ A u' → 0 ≤ inner ℝ (u - u') (v - v')

/-- `μ`-strongly monotone set-valued operators. -/
def StronglyMonotone (μ : ℝ) (A : E → Set E) : Prop :=
  ∀ u u' v v', v ∈ A u → v' ∈ A u' → μ * ‖u - u'‖ ^ 2 ≤ inner ℝ (u - u') (v - v')

/-- The subdifferential of `f`. -/
def subdiff (f : E → ℝ) (u : E) : Set E := {v | ∀ w, f u + inner ℝ v (w - u) ≤ f w}

theorem subdiff_monotone (f : E → ℝ) : Monotone (subdiff f) := by
  intro u u' v v' hv hv'
  have h1 := hv u'
  have h2 := hv' u
  have e : inner ℝ (u - u') (v - v') = -(inner ℝ v (u' - u) + inner ℝ v' (u - u')) := by
    rw [inner_sub_right, real_inner_comm v, real_inner_comm v',
      show u' - u = -(u - u') by abel, inner_neg_right]
    ring
  rw [e]
  linarith

theorem StronglyMonotone.monotone {μ : ℝ} {A : E → Set E} (hμ : 0 ≤ μ)
    (hA : StronglyMonotone μ A) : Monotone A := fun u u' v v' hv hv' =>
  (mul_nonneg hμ (sq_nonneg _)).trans (hA u u' v v' hv hv')

/-- **Uniqueness of the resolvent.** -/
theorem resolvent_unique {A : E → Set E} (hA : Monotone A) {γ : ℝ} (hγ : 0 < γ)
    {u u' v v' : E} (hv : v ∈ A u) (hv' : v' ∈ A u') (h : u + γ • v = u' + γ • v') :
    u = u' := by
  have e : u - u' = γ • (v' - v) := by
    rw [smul_sub]; rw [← sub_eq_zero] at h ⊢; rw [← h]; abel
  have hm := hA u u' v v' hv hv'
  rw [e, real_inner_smul_left, show v - v' = -(v' - v) by abel, inner_neg_right,
    real_inner_self_eq_norm_sq] at hm
  have : ‖v' - v‖ ^ 2 ≤ 0 := by nlinarith
  have hz : v' - v = 0 := by
    rw [← norm_eq_zero]; exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1
      (le_antisymm this (sq_nonneg _))
  rw [← sub_eq_zero, e, hz, smul_zero]

variable {A : E → Set E} {γ : ℝ} {J : E → E}

/-- `J` is a resolvent of `γ A`: `x - J x ∈ γ A (J x)`. -/
def IsResolvent (A : E → Set E) (γ : ℝ) (J : E → E) : Prop :=
  ∀ x, ∃ v ∈ A (J x), x = J x + γ • v

/-- **Resolvents of monotone operators are firmly nonexpansive.** -/
theorem resolvent_firmly (hA : Monotone A) (hγ : 0 ≤ γ) (hJ : IsResolvent A γ J) :
    FNE.Firmly J := by
  intro x y
  obtain ⟨v, hv, hx⟩ := hJ x
  obtain ⟨v', hv', hy⟩ := hJ y
  have e : x - y = (J x - J y) + γ • (v - v') := by
    rw [smul_sub]; conv_lhs => rw [hx, hy]
    abel
  rw [e, inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_comm]
  have := hA (J x) (J y) v v' hv hv'
  nlinarith

/-- **Fixed points of the resolvent are the zeros of `A`.** -/
theorem fixed_iff_zero (hA : Monotone A) (hγ : 0 < γ) (hJ : IsResolvent A γ J) (p : E) :
    J p = p ↔ (0 : E) ∈ A p := by
  constructor
  · intro h
    obtain ⟨v, hv, hp⟩ := hJ p
    rw [h] at hv hp
    have : γ • v = 0 := by
      have := congrArg (· - p) hp
      simp only [sub_self, add_sub_cancel_left] at this
      exact this.symm
    rcases smul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hγ.ne'
    · rwa [h0] at hv
  · intro h0
    obtain ⟨v, hv, hp⟩ := hJ p
    exact resolvent_unique hA hγ hv h0 (by rw [← hp, smul_zero, add_zero])

/-- **Strongly monotone operators have contractive resolvents.** -/
theorem resolvent_contract {μ : ℝ} (hA : StronglyMonotone μ A) (hγ : 0 ≤ γ)
    (hJ : IsResolvent A γ J) (x y : E) :
    (1 + γ * μ) * ‖J x - J y‖ ≤ ‖x - y‖ := by
  obtain ⟨v, hv, hx⟩ := hJ x
  obtain ⟨v', hv', hy⟩ := hJ y
  have e : x - y = (J x - J y) + γ • (v - v') := by
    rw [smul_sub]; conv_lhs => rw [hx, hy]
    abel
  have hin : (1 + γ * μ) * ‖J x - J y‖ ^ 2 ≤ inner ℝ (J x - J y) (x - y) := by
    rw [e, inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
    have := hA (J x) (J y) v v' hv hv'
    nlinarith
  have hcs : inner ℝ (J x - J y) (x - y) ≤ ‖J x - J y‖ * ‖x - y‖ := real_inner_le_norm _ _
  rcases (norm_nonneg (J x - J y)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · have : (1 + γ * μ) * ‖J x - J y‖ * ‖J x - J y‖ ≤ ‖x - y‖ * ‖J x - J y‖ := by nlinarith
    exact le_of_mul_le_mul_right this hpos

/-- **Proximal point method: last-iterate rate.** -/
theorem prox_point_rate (hA : Monotone A) (hγ : 0 < γ) (hJ : IsResolvent A γ J) {p : E}
    (hp : (0 : E) ∈ A p) (x₀ : E) (K : ℕ) :
    (K + 1 : ℝ) * ‖FNE.iter J x₀ K - J (FNE.iter J x₀ K)‖ ^ 2 ≤ ‖x₀ - p‖ ^ 2 :=
  FNE.last_residual_le (resolvent_firmly hA hγ.le hJ) ((fixed_iff_zero hA hγ hJ p).2 hp) x₀ K

/-- **Proximal point method for strongly monotone operators converges linearly.** -/
theorem prox_point_linear {μ : ℝ} (hμ : 0 ≤ μ) (hA : StronglyMonotone μ A) (hγ : 0 < γ)
    (hJ : IsResolvent A γ J) {p : E} (hp : (0 : E) ∈ A p) (x₀ : E) (K : ℕ) :
    (1 + γ * μ) ^ K * ‖FNE.iter J x₀ K - p‖ ≤ ‖x₀ - p‖ := by
  have hfix : J p = p := (fixed_iff_zero (hA.monotone hμ) hγ hJ p).2 hp
  have hc : 0 ≤ 1 + γ * μ := by nlinarith
  induction K with
  | zero => simp [FNE.iter]
  | succ K ih =>
    have h := resolvent_contract hA hγ.le hJ (FNE.iter J x₀ K) p
    rw [hfix] at h
    calc (1 + γ * μ) ^ (K + 1) * ‖FNE.iter J x₀ (K + 1) - p‖
        = (1 + γ * μ) ^ K * ((1 + γ * μ) * ‖J (FNE.iter J x₀ K) - p‖) := by
          rw [pow_succ]; simp only [FNE.iter]; ring
      _ ≤ (1 + γ * μ) ^ K * ‖FNE.iter J x₀ K - p‖ :=
          mul_le_mul_of_nonneg_left h (pow_nonneg hc K)
      _ ≤ _ := ih

end MonoOp
