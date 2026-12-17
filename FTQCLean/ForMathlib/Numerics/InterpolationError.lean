/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Finset.Sort

/-!
# The error of polynomial interpolation

* `exists_iteratedDeriv_eq_zero` (**iterated Rolle**): if a `C^k` function `g : ℝ → ℝ` has
  `k + 1` distinct zeros in `[a, b]`, then `g^{(k)}` vanishes somewhere in `[a, b]`;
* `iteratedDeriv_eval`: `(d/dx)^m p(x) = (p^{(m)})(x)` for a polynomial `p`;
* `interpolation_error` (**Cauchy's remainder**): if `f` is `C^{n+1}` and `p` interpolates `f`
  at `n + 1` nodes `x₀, …, xₙ ∈ [a, b]`, then for every `x ∈ [a, b]` there is `ξ ∈ [a, b]` with

    `f(x) - p(x) = f^{(n+1)}(ξ) / (n+1)! · ∏ᵢ (x - xᵢ)`;

* `abs_interpolation_error_le`: if `|f^{(n+1)}| ≤ M` on `[a, b]`, then
  `|f(x) - p(x)| ≤ M / (n+1)! · ∏ᵢ |x - xᵢ|`.

## References

* A.-L. Cauchy, *Sur les fonctions interpolaires*, C. R. Acad. Sci. Paris 11 (1840).
* K. E. Atkinson, *An Introduction to Numerical Analysis* (2nd ed., 1989), Thm. 3.2.
-/

open Set Finset Polynomial

namespace InterpolationError

/-- **Iterated Rolle theorem.** -/
theorem exists_iteratedDeriv_eq_zero (k : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ k g) (s : Finset ℝ)
    (hs : s.card = k + 1) (hz : ∀ z ∈ s, g z = 0) {a b : ℝ} (hab : ∀ z ∈ s, z ∈ Icc a b) :
    ∃ ξ ∈ Icc a b, iteratedDeriv k g ξ = 0 := by
  induction k generalizing g s with
  | zero =>
    obtain ⟨z, hz'⟩ := card_pos.1 (by omega : 0 < s.card)
    exact ⟨z, hab z hz', by simpa using hz z hz'⟩
  | succ k ih =>
    have hg' := hg
    push_cast at hg'
    have hdiff := (contDiff_succ_iff_deriv.1 hg').2.2
    set e := s.orderEmbOfFin hs
    have hzero : ∀ i : Fin (k + 2), g (e i) = 0 := fun i => hz _ (s.orderEmbOfFin_mem hs i)
    have hrolle : ∀ i : Fin (k + 1), ∃ c ∈ Ioo (e i.castSucc) (e i.succ), deriv g c = 0 :=
      fun i => exists_deriv_eq_zero (e.strictMono (Fin.castSucc_lt_succ (i := i)))
        hg.continuous.continuousOn (by rw [hzero, hzero])
    choose c hc hc0 using hrolle
    have hmono : StrictMono c := by
      intro i j hij
      calc c i < e i.succ := (hc i).2
        _ ≤ e j.castSucc := e.monotone (Fin.succ_le_castSucc_iff.2 hij)
        _ < c j := (hc j).1
    obtain ⟨ξ, hξ, hξ0⟩ := ih hdiff (univ.image c)
      (by rw [Finset.card_image_of_injective _ hmono.injective, card_univ, Fintype.card_fin])
      (fun z hz' => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 hz'
        exact hc0 i)
      (fun z hz' => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 hz'
        exact ⟨(hab _ (s.orderEmbOfFin_mem hs _)).1.trans (hc i).1.le,
          (hc i).2.le.trans (hab _ (s.orderEmbOfFin_mem hs _)).2⟩)
    exact ⟨ξ, hξ, by rw [iteratedDeriv_succ']; exact hξ0⟩

/-- Iterated derivatives of polynomial functions. -/
theorem iteratedDeriv_eval (m : ℕ) (p : ℝ[X]) :
    iteratedDeriv m (fun x => p.eval x) = fun x => (derivative^[m] p).eval x := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have : deriv (fun x => p.eval x) = fun x => (derivative p).eval x :=
      funext fun x => Polynomial.deriv p
    rw [this, ih, Function.iterate_succ_apply]

/-- The nodal polynomial `ω = ∏ᵢ (X - xᵢ)` has `(#s)`-th derivative `(#s)!`. -/
lemma iterate_derivative_nodal (s : Finset ℝ) :
    derivative^[s.card] (∏ z ∈ s, (X - C z)) = (s.card.factorial : ℝ[X]) := by
  rw [iterate_derivative_prod_X_sub_C le_rfl, Nat.sub_self, powersetCard_zero, sum_singleton,
    Finset.prod_empty, mul_one]

/-- **Cauchy's interpolation remainder.** -/
theorem interpolation_error {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f) (s : Finset ℝ)
    (hs : s.card = n + 1) {a b : ℝ} (hsab : ∀ z ∈ s, z ∈ Icc a b) {x : ℝ} (hx : x ∈ Icc a b) :
    ∃ ξ ∈ Icc a b, f x - (Lagrange.interpolate s id f).eval x =
      iteratedDeriv (n + 1) f ξ / (n + 1).factorial * ∏ z ∈ s, (x - z) := by
  set p := Lagrange.interpolate s id f
  have hinj : Set.InjOn (id : ℝ → ℝ) s := Function.injective_id.injOn
  have hnode : ∀ z ∈ s, p.eval z = f z := fun z hz =>
    Lagrange.eval_interpolate_at_node (r := f) hinj hz
  by_cases hxs : x ∈ s
  · refine ⟨x, hx, ?_⟩
    rw [hnode x hxs, sub_self, prod_eq_zero hxs (sub_self x), mul_zero]
  set W : ℝ[X] := ∏ z ∈ s, (X - C z)
  have hWx : W.eval x = ∏ z ∈ s, (x - z) := by simp [W, eval_prod]
  have hW0 : W.eval x ≠ 0 := by
    rw [hWx, prod_ne_zero_iff]
    exact fun z hz h => hxs (by rwa [sub_eq_zero.1 h])
  set K := (f x - p.eval x) / W.eval x
  set Q : ℝ[X] := p + C K * W
  set g : ℝ → ℝ := fun t => f t - Q.eval t
  have hQ : ContDiff ℝ (n + 1) fun t => Q.eval t := by
    simpa using Q.contDiff_aeval (𝕜 := ℝ) (n + 1)
  have hg : ContDiff ℝ (n + 1) g := hf.sub hQ
  have hgz : ∀ z ∈ insert x s, g z = 0 := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · simp only [g, Q, eval_add, eval_mul, eval_C, K]
      field_simp
      ring
    · have hWz : W.eval z = 0 := by
        simp only [W, eval_prod, eval_sub, eval_X, eval_C]
        exact prod_eq_zero hz (sub_self z)
      simp [g, Q, hnode z hz, hWz]
  obtain ⟨ξ, hξ, hξ0⟩ := exists_iteratedDeriv_eq_zero (n + 1) (by exact_mod_cast hg) (insert x s)
    (by rw [card_insert_of_notMem hxs, hs]) hgz
    (fun z hz => by rcases mem_insert.1 hz with rfl | hz; exacts [hx, hsab z hz])
  have hsub : iteratedDeriv (n + 1) g ξ = iteratedDeriv (n + 1) f ξ -
      iteratedDeriv (n + 1) (fun t => Q.eval t) ξ :=
    iteratedDeriv_sub (hf.contDiffAt) (hQ.contDiffAt)
  have hpd : derivative^[n + 1] p = 0 :=
    iterate_derivative_eq_zero_of_degree_lt (by
      have := Lagrange.degree_interpolate_lt (r := f) hinj
      rwa [hs] at this)
  have hQd : iteratedDeriv (n + 1) (fun t => Q.eval t) ξ = K * (n + 1).factorial := by
    rw [iteratedDeriv_eval]
    simp only [Q]
    rw [iterate_map_add, hpd, zero_add, iterate_derivative_C_mul, ← hs, iterate_derivative_nodal]
    simp
  rw [hsub, hQd] at hξ0
  refine ⟨ξ, hξ, ?_⟩
  have hK : K = iteratedDeriv (n + 1) f ξ / (n + 1).factorial := by
    rw [eq_div_iff (by positivity)]; linarith
  rw [← hWx, ← hK]
  simp only [K]
  field_simp

/-- **Interpolation error bound.** -/
theorem abs_interpolation_error_le {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f)
    (s : Finset ℝ) (hs : s.card = n + 1) {a b : ℝ} (hsab : ∀ z ∈ s, z ∈ Icc a b) {M : ℝ}
    (hM : ∀ ξ ∈ Icc a b, |iteratedDeriv (n + 1) f ξ| ≤ M) {x : ℝ} (hx : x ∈ Icc a b) :
    |f x - (Lagrange.interpolate s id f).eval x| ≤
      M / (n + 1).factorial * ∏ z ∈ s, |x - z| := by
  obtain ⟨ξ, hξ, h⟩ := interpolation_error hf s hs hsab hx
  rw [h, abs_mul, abs_div, ← abs_prod, Nat.abs_cast]
  gcongr
  exact hM ξ hξ

end InterpolationError
