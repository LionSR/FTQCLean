/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.FeedbackReadout
import FTQCLean.Machine.Transport.SpatialMoment

/-!
# The probability law of an adaptive history

`mean` includes both the dephasing flags and the conditional Born law
of each word. To certify a deficit for every allowed test, it suffices
to control the single moment at one bit per missing check.
-/

open Finset Real Module AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport.PhaseNoise.Feedback

variable {A Ω δ : Type} [Fintype A] [DecidableEq A] [Fintype δ]
  {params : Params} {c : Conf A} {κ : SiteLaw A} {ν : Conf A → PhaseNoise A}
  {K : κ.Split ν params} {prog : Feedback A Ω} {ok : Ω → Prop}
  {f : Ω → δ ↪ A} {C : StabCode δ} {q : ℝ}

/-- A function of the result, actual operations, flags and measurement word. -/
abbrev Statistic (A Ω : Type) [Fintype A] [DecidableEq A] :=
  Ω → List (Op A) → List (MaskedLayer A) → List F2 → ℝ

theorem collect_add (K : κ.Split ν params) (c : Conf A) (prog : Feedback A Ω)
    (F G : Statistic A Ω) :
    collect K c prog (fun ω σ R r => F ω σ R r + G ω σ R r) =
      collect K c prog F + collect K c prog G := by
  simpa [Fintype.sum_bool] using collect_sum K c prog (fun i : Bool => if i then F else G)

/-- Normalized expectation on histories for a fixed basis input. -/
noncomputable def mean (K : κ.Split ν params) (c : Conf A) (prog : Feedback A Ω) (x : A → F2) :
    Statistic A Ω →ₗ[ℝ] ℝ where
  toFun F := collect K c prog fun ω σ R r => F ω σ R r * recordMass R x r
  map_add' F G := by
    simp only [Pi.add_apply, add_mul]
    exact collect_add K c prog _ _
  map_smul' b F := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
    exact collect_mul K c prog b _

theorem mean_const (K : κ.Split ν params) (c : Conf A) (prog : Feedback A Ω) (x : A → F2)
    (b : ℝ) : mean K c prog x (fun _ _ _ _ => b) = b := by
  change collect K c prog (fun _ _ R r => b * recordMass R x r) = b
  rw [collect_mul, normalized, mul_one]

theorem mean_le {F G : Statistic A Ω} {x : A → F2}
    (h : ∀ ω σ R r, Path K c prog ω σ R r → F ω σ R r ≤ G ω σ R r) :
    mean K c prog x F ≤ mean K c prog x G :=
  collect_le K c prog _ _ fun ω σ R r hp =>
    mul_le_mul_of_nonneg_right (h ω σ R r hp) (recordMass_nonneg ..)

theorem mean_le_const {F : Statistic A Ω} {x : A → F2} {b : ℝ}
    (h : ∀ ω σ R r, Path K c prog ω σ R r → F ω σ R r ≤ b) :
    mean K c prog x F ≤ b :=
  le_trans (mean_le h) (mean_const K c prog x b).le

open scoped Classical in
/-- A branch with `t` missing checks contributes `2^(q-t)` when accepted. -/
noncomputable def bitTest (ok : Ω → Prop) (C : StabCode δ) (f : Ω → δ ↪ A)
    (q : ℝ) : Statistic A Ω :=
  fun ω _ R _ => if ok ω then
    exp ((q - ((C.rank - finrank F2 (checks R (f ω) C) : ℕ) : ℝ)) * log 2) else 0

private theorem interpolate {η a : ℝ} (hη : 0 < η) (hη' : η ≤ log 2) :
    exp (a * η) ≤ (1 - η / log 2) + η / log 2 * exp (a * log 2) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (a * log 2))
    (sub_nonneg.mpr ((div_le_one hl).mpr hη')) (by positivity : 0 ≤ η / log 2) (by ring)
  simpa only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one,
    show η / log 2 * (a * log 2) = a * η by field_simp] using h

/-- One moment controls every allowed exponential tilt, including the
ones needed for coherent repair. There is no division by the probability
of any individual record. -/
theorem deficit_of_bits (h : ∀ x, mean K c prog x (bitTest ok C f q) ≤ 1) :
    Deficit K c prog ok C f q := by
  classical
  intro η b hη hη' x T ht
  let p := η / log 2
  have hp : 0 ≤ p := div_nonneg hη.le (log_nonneg (by norm_num))
  have hp' : p ≤ 1 := (div_le_one (log_pos (by norm_num))).mpr hη'
  let B := bitTest ok C f q
  let Y : Statistic A Ω := (fun _ _ _ _ => 1 - p) + p • B
  have hY : mean K c prog x Y ≤ 1 := by
    rw [show Y = (fun _ _ _ _ => 1 - p) + p • B from rfl, map_add, mean_const,
      map_smul, smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (h x) hp]
  rw [accepted, ← mul_one (exp _), ← inv_mul_le_iff₀ (exp_pos _), ← exp_neg, ← collect_mul]
  refine le_trans (collect_le K c prog _ _ ?_) hY
  intro ω σ R r _
  let t := C.rank - finrank F2 (checks R (f ω) C)
  have hm := recordMass_nonneg R x r
  by_cases hok : ok ω
  · simp only [Y, B, bitTest, hok, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have he : exp (-(b - q * η)) * T ω R r =
        exp ((q - t) * η - b) * (exp (t * η) * T ω R r) := by
      rw [← mul_assoc, ← exp_add]
      congr 2
      ring
    rw [he]
    refine (mul_le_mul_of_nonneg_left (ht ω R r hok) (exp_pos _).le).trans ?_
    rw [← mul_assoc, ← exp_add, sub_add_cancel]
    exact mul_le_mul_of_nonneg_right (interpolate hη hη') hm
  simp only [Y, B, bitTest, hok, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_zero, add_zero]
  exact mul_nonneg (sub_nonneg.mpr hp') hm

end AtomArray.Transport.PhaseNoise.Feedback
