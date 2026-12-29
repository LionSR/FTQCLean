/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.LaunchWork
import FTQCLean.Machine.Transport.SiteCZ

/-!
# An exponential moment for local transport

Assign a nonnegative density to the lattice. A surviving directed edge
earns its length times the density at its source, capped at one. Only
the densities at sites of actual CZ contacts are charged. No bound on
the support or the maximum of the density is assumed.
-/

open Real Finset AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport.PhaseNoise.Feedback

variable {A Ω : Type} [Fintype A] [DecidableEq A] {params : Params} {c : Conf A}
  {κ : SiteLaw A} {ν : Conf A → PhaseNoise A} {K : κ.Split ν params} {prog : Feedback A Ω}
  {T₂ s D : ℝ} {u : ℕ} {H : ℕ → ℕ} {a : Point → ℝ}

/-- One endpoint and one outgoing wire, measured at a tilt up to `log 2`. -/
noncomputable def transportRange (params : Params) (D : ℝ) : ℝ :=
  contactLength params + 3 / 2 * D

theorem range_nonneg (params : Params) (hD : 0 ≤ D) : 0 ≤ transportRange params D := by
  unfold transportRange
  positivity

private theorem cap_slope {x : ℝ} (hs : 0 ≤ s) (hs' : s ≤ log 2) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    exp (s * x) - 1 ≤ 3 / 2 * s * x := by
  have hh := SiteLaw.unit_price (s / 2) (by positivity : 0 ≤ 2 * x) (by linarith)
  rw [show 2 * x * (s / 2) = s * x by ring, SiteLaw.slope] at hh
  have he := exp_small (by positivity : 0 ≤ s / 2) (by linarith)
  linarith only [hh, mul_le_mul_of_nonneg_right he hx]

private theorem quote (params : Params) (hu : 0 < u)
    (hD : ∀ t : ℕ, H t * exp (-(t / T₂)) ≤ u * D)
    (ha : ∀ p, 0 ≤ a p) (hs : 0 ≤ s) (hs' : s ≤ log 2) :
    SitePrice params u H T₂ (fun p => s * contactLength params * a p)
      (fun p => 3 / 2 * s * D * a p) (fun e => exp (s * clipped a e)) := by
  refine ⟨fun p => by simp [clipped, length], fun e => (exp_pos _).le, ?_, ?_⟩
  · intro e h
    apply exp_le_exp.mpr
    refine (mul_le_mul_of_nonneg_left ((min_le_right ..).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (ha e.1))) hs).trans ?_
    rw [mul_comm (a e.1), ← mul_assoc]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (ha _))
  intro e t ht
  have hl : length e * exp (-(t / T₂)) ≤ D := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (u : ℝ))
    rw [← mul_assoc, ← Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (exp_pos _).le).trans (hD t)
  have he := (cap_slope hs hs' (clipped_nonneg ha e) (min_le_left ..)).trans
    (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity))
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  convert mul_le_mul_of_nonneg_left hl
    (mul_nonneg (by positivity : 0 ≤ 3 / 2 * s) (ha e.1)) using 1 <;> ring

private theorem debit (params : Params) (c : Conf A) (σ : List (Op A))
    (ha : ∀ p, 0 ≤ a p) (hs : 0 ≤ s) (hD : 0 ≤ D) :
    pathCost params (fun p => s * contactLength params * a p) (fun p => 3 / 2 * s * D * a p)
      c σ ≤ s * transportRange params D * launches params a c σ := by
  induction σ generalizing c with
  | nil => simp [launches, pathCost]
  | cons o σ ih =>
    rw [pathCost, launches, mul_add, endpointCost, mul_sum]
    refine add_le_add (sum_le_sum fun i _ => ?_) (ih _)
    have hv : 0 ≤ 3 / 2 * s * D * a (c.pos i) := mul_nonneg (by positivity) (ha _)
    have he := log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg zero_lt_one hv)
    unfold transportRange
    linarith

/-- The excess of the clipped traffic over the charge paid at launch. -/
noncomputable def surplus (params : Params) (D : ℝ) (a : Point → ℝ) (c : Conf A)
    (σ : List (Op A)) (R : List (MaskedLayer A)) : ℝ :=
  ((wireNetwork params c σ R).map (clipped a)).sum -
    transportRange params D * launches params a c σ

/-- A launch-dependent density can be used in the exponential moment
if further launches never change the price at a visited point. -/
theorem predictable_moment {a : List Point → Point → ℝ} (hl : Legal K u H c prog)
    (hk : κ.OnMovers T₂) (hu : 0 < u) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hD : ∀ t : ℕ, H t * exp (-(t / T₂)) ≤ u * D) (hD' : 0 ≤ D)
    (ha : ∀ X p, 0 ≤ a X p)
    (hfix : ∀ X Y p, p ∈ X → a (X ++ Y) p = a X p)
    (hs : 0 ≤ s) (hs' : s ≤ log 2) (x : A → F2) :
    collect K c prog (fun _ σ R r =>
      exp (s * surplus params D (a (launchLog params c σ)) c σ R) * recordMass R x r) ≤ 1 := by
  let q : PredictablePrice params u H T₂ := {
    α := fun X p => s * contactLength params * a X p
    β := fun X p => 3 / 2 * s * D * a X p
    g := fun X e => exp (s * clipped (a X) e)
    price := fun X => quote params hu hD (ha X) hs hs'
    stable := fun X Y p hp => by simp [clipped, hfix X Y p hp] }
  refine le_trans (collect_le K c prog _ _ ?_) (predictable_product hl hk hH q x)
  intro ω σ R r _
  let z := a (launchLog params c σ)
  dsimp only [q]
  refine mul_le_mul_of_nonneg_right ?_ (recordMass_nonneg ..)
  have he (E : List Link) :
      (E.map fun e => exp (s * clipped z e)).prod = exp (s * (E.map (clipped z)).sum) := by
    rw [← List.sum_map_mul_left, exp_list_sum, List.map_map]
    rfl
  rw [he, ← exp_add, exp_le_exp, surplus]
  linarith only [debit params c σ (ha (launchLog params c σ)) hs hD']

theorem spatial_moment (hl : Legal K u H c prog)
    (hk : κ.OnMovers T₂) (hu : 0 < u) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hD : ∀ t : ℕ, H t * exp (-(t / T₂)) ≤ u * D) (hD' : 0 ≤ D)
    (ha : ∀ p, 0 ≤ a p) (hs : 0 ≤ s) (hs' : s ≤ log 2) (x : A → F2) :
    collect K c prog (fun _ σ R r => exp (s * surplus params D a c σ R) *
      recordMass R x r) ≤ 1 := by
  exact predictable_moment (a := fun _ => a) hl hk hu hH hD hD'
    (fun _ => ha) (fun _ _ _ _ => rfl) hs hs' x

end AtomArray.Transport.PhaseNoise.Feedback
