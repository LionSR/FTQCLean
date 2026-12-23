/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-!
# Electrical networks: the Dirichlet problem and Rayleigh monotonicity

A finite network has symmetric nonnegative conductances `c x y`. The Laplacian is
`Δf x = ∑_y c x y (f y - f x)` and the energy is `E f = ∑_{x,y} c x y (f x - f y)^2`. Fix a set
`B` of boundary vertices, and assume every vertex is joined to `B` by a path of positive
conductances.

* `ElectricalNetworks.green`: `∑_{x,y} c x y (f x - f y)(u x - u y) = -2 ∑_x u x Δf x`.
* `ElectricalNetworks.eq_zero_of_harmonic`: a function harmonic off `B` and zero on `B` is zero.
* `ElectricalNetworks.exists_harmonic`, `ElectricalNetworks.harmonic_unique`: the Dirichlet
  problem has exactly one solution for every boundary datum.
* `ElectricalNetworks.dirichlet_principle` (Dirichlet, Thomson): the harmonic extension has the
  least energy among all functions with the same boundary values.
* `ElectricalNetworks.rayleigh` (Rayleigh monotonicity): raising conductances does not lower
  the energy of the harmonic extension; in particular effective conductances increase.
-/

namespace ElectricalNetworks

open Finset Relation

variable {V : Type*} [Fintype V] (c : V → V → ℝ)

/-- The graph Laplacian. -/
def lap (f : V → ℝ) (x : V) : ℝ := ∑ y, c x y * (f y - f x)

/-- The (doubled) Dirichlet energy. -/
def energy (f : V → ℝ) : ℝ := ∑ x, ∑ y, c x y * (f x - f y) ^ 2

/-- The bilinear form of the energy. -/
def form (f u : V → ℝ) : ℝ := ∑ x, ∑ y, c x y * ((f x - f y) * (u x - u y))

variable {c}

/-- **Green's identity.** -/
theorem green (hsymm : ∀ x y, c x y = c y x) (f u : V → ℝ) :
    form c f u = -2 * ∑ x, u x * lap c f x := by
  have h1 : ∑ x, ∑ y, c x y * ((f x - f y) * u y) = ∑ x, u x * lap c f x := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [lap, mul_sum]
    exact sum_congr rfl fun x _ => by rw [hsymm x y]; ring
  have h2 : ∑ x, ∑ y, c x y * ((f x - f y) * u x) = -∑ x, u x * lap c f x := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [lap, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun y _ => by ring
  have : form c f u = ∑ x, ∑ y, c x y * ((f x - f y) * u x) -
      ∑ x, ∑ y, c x y * ((f x - f y) * u y) := by
    rw [form, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by rw [← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring
  rw [this, h1, h2]; ring

theorem energy_eq_form (f : V → ℝ) : energy c f = form c f f := by
  unfold energy form; simp only [sq]

theorem energy_add (f u : V → ℝ) :
    energy c (f + u) = energy c f + 2 * form c f u + energy c u := by
  unfold energy form
  simp only [Pi.add_apply, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem energy_nonneg (hc : ∀ x y, 0 ≤ c x y) (f : V → ℝ) : 0 ≤ energy c f :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hc x y) (sq_nonneg _)

variable (B : Finset V)

/-- Every vertex is joined to the boundary by a path of positive conductances. -/
def Connected (c : V → V → ℝ) : Prop :=
  ∀ x, ∃ b ∈ B, ReflTransGen (fun u v => 0 < c u v) x b

variable {B}

/-- A function harmonic off `B` and vanishing on `B` is zero. -/
theorem eq_zero_of_harmonic (hsymm : ∀ x y, c x y = c y x) (hc : ∀ x y, 0 ≤ c x y)
    (hconn : Connected B c) {h : V → ℝ} (hB : ∀ x ∈ B, h x = 0)
    (hharm : ∀ x ∉ B, lap c h x = 0) : h = 0 := by
  have hE : energy c h = 0 := by
    rw [energy_eq_form, green hsymm]
    have : ∀ x, h x * lap c h x = 0 := fun x => by
      by_cases hx : x ∈ B
      · rw [hB x hx, zero_mul]
      · rw [hharm x hx, mul_zero]
    simp [this]
  have hterm : ∀ x y, c x y * (h x - h y) ^ 2 = 0 := by
    intro x y
    have hx := (sum_eq_zero_iff_of_nonneg (fun x _ => sum_nonneg fun y _ =>
      mul_nonneg (hc x y) (sq_nonneg (h x - h y)))).1 hE x (mem_univ x)
    exact (sum_eq_zero_iff_of_nonneg (fun y _ => mul_nonneg (hc x y)
      (sq_nonneg (h x - h y)))).1 hx y (mem_univ y)
  have hedge : ∀ x y, 0 < c x y → h x = h y := by
    intro x y hxy
    have := hterm x y
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hxy.ne'
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
      linarith
  funext x
  obtain ⟨b, hb, hpath⟩ := hconn x
  have key : ∀ b, ReflTransGen (fun u v => 0 < c u v) x b → h x = h b := by
    intro b hp
    induction hp with
    | refl => rfl
    | tail _ hst ih => exact ih.trans (hedge _ _ hst)
  rw [key b hpath, hB b hb]; rfl

theorem lap_add (f g : V → ℝ) (x : V) : lap c (f + g) x = lap c f x + lap c g x := by
  simp only [lap, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => by ring

theorem lap_smul (a : ℝ) (f : V → ℝ) (x : V) : lap c (a • f) x = a * lap c f x := by
  simp only [lap, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun y _ => by ring

variable (c B) in
/-- The Dirichlet operator: boundary values on `B`, Laplacian elsewhere. -/
def T [DecidableEq V] : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f x := if x ∈ B then f x else lap c f x
  map_add' f g := by
    funext x; simp only [Pi.add_apply]; split_ifs <;> simp [lap_add]
  map_smul' a f := by
    funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp [lap_smul]

/-- **Uniqueness for the Dirichlet problem.** -/
theorem harmonic_unique (hsymm : ∀ x y, c x y = c y x) (hc : ∀ x y, 0 ≤ c x y)
    (hconn : Connected B c) {h h' : V → ℝ} (hB : ∀ x ∈ B, h x = h' x)
    (hh : ∀ x ∉ B, lap c h x = 0) (hh' : ∀ x ∉ B, lap c h' x = 0) : h = h' := by
  have := eq_zero_of_harmonic hsymm hc hconn (h := h - h') (fun x hx => by
    simp [hB x hx]) (fun x hx => by
      have e : h - h' = h + (-1 : ℝ) • h' := by funext y; simp; ring
      rw [e, lap_add, lap_smul, hh x hx, hh' x hx]; ring)
  exact sub_eq_zero.1 this

/-- **Existence for the Dirichlet problem.** -/
theorem exists_harmonic (hsymm : ∀ x y, c x y = c y x) (hc : ∀ x y, 0 ≤ c x y)
    (hconn : Connected B c) (φ : V → ℝ) :
    ∃ h : V → ℝ, (∀ x ∈ B, h x = φ x) ∧ ∀ x ∉ B, lap c h x = 0 := by
  classical
  have hinj : Function.Injective (T c B) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    refine eq_zero_of_harmonic hsymm hc hconn (fun x hx => ?_) (fun x hx => ?_)
    · have := congrFun hf x
      simpa [T, hx] using this
    · have := congrFun hf x
      simpa [T, hx] using this
  obtain ⟨h, hh⟩ := (LinearMap.injective_iff_surjective.1 hinj)
    (fun x => if x ∈ B then φ x else 0)
  refine ⟨h, fun x hx => ?_, fun x hx => ?_⟩
  · have := congrFun hh x
    simpa [T, hx] using this
  · have := congrFun hh x
    simpa [T, hx] using this

/-- **The Dirichlet principle.** -/
theorem dirichlet_principle (hsymm : ∀ x y, c x y = c y x) (hc : ∀ x y, 0 ≤ c x y)
    {h f : V → ℝ} (hh : ∀ x ∉ B, lap c h x = 0) (hB : ∀ x ∈ B, f x = h x) :
    energy c h ≤ energy c f := by
  have hf : f = h + (f - h) := by funext x; simp
  have hcross : form c h (f - h) = 0 := by
    rw [green hsymm]
    have : ∀ x, (f - h) x * lap c h x = 0 := fun x => by
      by_cases hx : x ∈ B
      · simp [hB x hx]
      · rw [hh x hx, mul_zero]
    rw [sum_eq_zero fun x _ => this x, mul_zero]
  rw [hf, energy_add, hcross]
  linarith [energy_nonneg hc (f - h)]

/-- **Rayleigh monotonicity.** If `c ≤ c'` and `h`, `h'` are the harmonic extensions of the
same boundary datum for `c` and `c'`, then `E_c h ≤ E_{c'} h'`. -/
theorem rayleigh {c' : V → V → ℝ} (hsymm : ∀ x y, c x y = c y x) (hc : ∀ x y, 0 ≤ c x y)
    (hle : ∀ x y, c x y ≤ c' x y) {h h' : V → ℝ} (hh : ∀ x ∉ B, lap c h x = 0)
    (hB : ∀ x ∈ B, h' x = h x) : energy c h ≤ energy c' h' := by
  refine (dirichlet_principle hsymm hc hh hB).trans ?_
  exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_right (hle x y) (sq_nonneg _)

end ElectricalNetworks
