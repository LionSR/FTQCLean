/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Galerkin methods: Céa's lemma and its companions

Let `E` be a real normed space, `a` a bilinear form on `E` that is **bounded**,
`|a u v| ≤ M ‖u‖ ‖v‖`, and **coercive**, `α ‖u‖² ≤ a u u` with `α > 0`, and `f` a linear
functional. The exact solution satisfies `a u v = f v` for all `v`; the **Galerkin
approximation** on a subspace `V` satisfies `u_h ∈ V` and `a u_h v = f v` for all `v ∈ V`.

* `galerkin_orthogonality`: `a (u - u_h) v = 0` for every `v ∈ V`;
* `galerkin_unique`: the Galerkin solution is unique;
* `stability`: if `|f v| ≤ F ‖v‖` then `α ‖u_h‖ ≤ F`;
* `cea` (**Céa's lemma**): `α ‖u - u_h‖ ≤ M ‖u - v‖` for every `v ∈ V`: the Galerkin error is
  quasi-optimal, within a factor `M/α` of the best approximation from `V`;
* `energy_pythagoras`, `energy_best` (symmetric `a`): in the energy norm `a(w, w)` the Galerkin
  solution is the *best* approximation, `a(e, e) ≤ a(u - v, u - v)`;
* `aubin_nitsche` (**duality argument**): if `φ` solves the adjoint problem `a w φ = g w`, then
  `|g (u - u_h)| ≤ M ‖u - u_h‖ ‖φ - v‖` for every `v ∈ V`: a weaker norm of the error gains
  the approximation order of the dual solution.

## References

* J. Céa, *Approximation variationnelle des problèmes aux limites*, Ann. Inst. Fourier 14
  (1964).
* S. C. Brenner, L. R. Scott, *The Mathematical Theory of Finite Element Methods*, Ch. 2, 5.
-/

namespace Galerkin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (a : LinearMap.BilinForm ℝ E) (f : E →ₗ[ℝ] ℝ) (V : Submodule ℝ E)

/-- `u` solves the variational problem. -/
def IsSolution (u : E) : Prop := ∀ v, a u v = f v

/-- `uh` is the Galerkin approximation on `V`. -/
def IsGalerkin (uh : E) : Prop := uh ∈ V ∧ ∀ v ∈ V, a uh v = f v

variable {a f V}

theorem galerkin_orthogonality {u uh : E} (hu : IsSolution a f u) (huh : IsGalerkin a f V uh)
    {v : E} (hv : v ∈ V) : a (u - uh) v = 0 := by
  rw [map_sub, LinearMap.sub_apply, hu v, huh.2 v hv, sub_self]

theorem galerkin_unique {α : ℝ} (hα : 0 < α) (hcoer : ∀ w, α * ‖w‖ ^ 2 ≤ a w w) {uh uh' : E}
    (h1 : IsGalerkin a f V uh) (h2 : IsGalerkin a f V uh') : uh = uh' := by
  have hmem : uh - uh' ∈ V := V.sub_mem h1.1 h2.1
  have h0 : a (uh - uh') (uh - uh') = 0 := by
    rw [LinearMap.map_sub₂, h1.2 _ hmem, h2.2 _ hmem, sub_self]
  have := hcoer (uh - uh')
  rw [h0] at this
  have hn : ‖uh - uh'‖ ^ 2 ≤ 0 := by
    by_contra h; push Not at h; nlinarith
  have : ‖uh - uh'‖ = 0 := by nlinarith [norm_nonneg (uh - uh')]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

theorem stability {α F : ℝ} (hF : 0 ≤ F) (hcoer : ∀ w, α * ‖w‖ ^ 2 ≤ a w w)
    (hf : ∀ v, |f v| ≤ F * ‖v‖) {uh : E} (huh : IsGalerkin a f V uh) : α * ‖uh‖ ≤ F := by
  have h1 := hcoer uh
  rw [huh.2 uh huh.1] at h1
  have h2 := (le_abs_self (f uh)).trans (hf uh)
  rcases (norm_nonneg uh).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact hF
  · have : α * ‖uh‖ * ‖uh‖ ≤ F * ‖uh‖ := by nlinarith
    exact le_of_mul_le_mul_right this hpos

/-- **Céa's lemma**. -/
theorem cea {α M : ℝ} (hα : 0 < α) (hcoer : ∀ w, α * ‖w‖ ^ 2 ≤ a w w)
    (hbdd : ∀ w z, |a w z| ≤ M * ‖w‖ * ‖z‖) {u uh : E} (hu : IsSolution a f u)
    (huh : IsGalerkin a f V uh) {v : E} (hv : v ∈ V) : α * ‖u - uh‖ ≤ M * ‖u - v‖ := by
  set e := u - uh
  have horth : a e (uh - v) = 0 := galerkin_orthogonality hu huh (V.sub_mem huh.1 hv)
  have h1 : a e e = a e (u - v) := by
    have : u - v = e + (uh - v) := by simp [e]
    rw [this, map_add, horth, add_zero]
  have h2 := hcoer e
  have h3 : a e (u - v) ≤ M * ‖e‖ * ‖u - v‖ := (le_abs_self _).trans (hbdd e (u - v))
  rcases (norm_nonneg e).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    by_cases hM : 0 ≤ M
    · exact mul_nonneg hM (norm_nonneg _)
    · push Not at hM
      have hb := hbdd (u - v) (u - v)
      have hc := hcoer (u - v)
      have h4 : α * ‖u - v‖ ^ 2 ≤ 0 := by
        nlinarith [le_abs_self (a (u - v) (u - v)), sq_nonneg ‖u - v‖]
      have h5 : ‖u - v‖ = 0 := by
        have : ‖u - v‖ ^ 2 ≤ 0 := by
          by_contra h; push Not at h; nlinarith
        nlinarith [norm_nonneg (u - v)]
      rw [h5, mul_zero]
  · have : α * ‖e‖ * ‖e‖ ≤ M * ‖u - v‖ * ‖e‖ := by nlinarith
    exact le_of_mul_le_mul_right this hpos

/-- **Pythagoras in the energy norm** (symmetric forms). -/
theorem energy_pythagoras (hsymm : ∀ w z, a w z = a z w) {u uh : E} (hu : IsSolution a f u)
    (huh : IsGalerkin a f V uh) {v : E} (hv : v ∈ V) :
    a (u - v) (u - v) = a (u - uh) (u - uh) + a (uh - v) (uh - v) := by
  have horth : a (u - uh) (uh - v) = 0 := galerkin_orthogonality hu huh (V.sub_mem huh.1 hv)
  have h2 : a (uh - v) (u - uh) = 0 := by rw [hsymm]; exact horth
  have : u - v = (u - uh) + (uh - v) := by abel
  rw [this, LinearMap.map_add₂, map_add, map_add, horth, h2]
  ring

/-- **Best approximation in the energy norm**. -/
theorem energy_best (hsymm : ∀ w z, a w z = a z w) (hpos : ∀ w, 0 ≤ a w w) {u uh : E}
    (hu : IsSolution a f u) (huh : IsGalerkin a f V uh) {v : E} (hv : v ∈ V) :
    a (u - uh) (u - uh) ≤ a (u - v) (u - v) := by
  rw [energy_pythagoras hsymm hu huh hv]
  linarith [hpos (uh - v)]

/-- **The Aubin–Nitsche duality bound**. -/
theorem aubin_nitsche {M : ℝ} (hbdd : ∀ w z, |a w z| ≤ M * ‖w‖ * ‖z‖) {u uh : E}
    (hu : IsSolution a f u) (huh : IsGalerkin a f V uh) {g : E →ₗ[ℝ] ℝ} {φ : E}
    (hφ : ∀ w, a w φ = g w) {v : E} (hv : v ∈ V) :
    |g (u - uh)| ≤ M * ‖u - uh‖ * ‖φ - v‖ := by
  have horth := galerkin_orthogonality hu huh hv
  have : g (u - uh) = a (u - uh) (φ - v) := by
    rw [← hφ, LinearMap.map_sub (a (u - uh)), horth, sub_zero]
  rw [this]
  exact hbdd _ _

end Galerkin
