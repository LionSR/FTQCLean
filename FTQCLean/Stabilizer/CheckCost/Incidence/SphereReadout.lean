/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Boltzmann.SyndromeEntropy
import FTQCLean.Quantum.Code.Enumerators.KrawtchoukBias
import FTQCLean.Stabilizer.CheckCost.Priority.FreeReadout
import FTQCLean.Symplectic.GilbertVarshamov
import Mathlib.Analysis.Real.Sqrt

/-!
# A check-density converse on every weight sphere

For an arbitrary list of checks, write `B` for the mean absolute
syndrome bias on the uniform weight-`t` sphere. Even if only a
`1 − ε` fraction of the sphere has distinct syndromes, that fraction
requires `(B − ε)₊²/2` additional nats per bit over the packing count.
The sphere estimate then translates this into bounds on the mean
check weight, and on the mean deviation from three-quarter density.
The checks need not commute.
-/

open Finset Real QHBCrude QCode.Sphere

namespace Symp.Checks

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- All phase-free errors of exact weight `t`. -/
def sphere (t : ℕ) : Finset (Symp ι F2) := univ.filter fun v => weight v = t

variable {ι} {t : ℕ}

@[simp] theorem mem_sphere {v : Symp ι F2} : v ∈ sphere ι t ↔ weight v = t := by
  simp [sphere]

theorem card_sphere (ι : Type*) [Fintype ι] [DecidableEq ι] (t : ℕ) :
    #(sphere ι t) = w t (Fintype.card ι) := by
  have h := card_weight_eq_of_field (K := F2) (ι := ι) t
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ZMod.card] at h
  rw [sphere, h, w, mul_comm]
  rfl

theorem sphere_nonempty (ht : t ≤ Fintype.card ι) : (sphere ι t).Nonempty := by
  rw [← card_pos, card_sphere]
  exact w_pos ht

variable {κ : Type*} {g : κ → Symp ι F2}

/-- The exact signed bias, before normalization. All labels are
included, so this estimate does not reduce the sphere to binary flips. -/
theorem sum_sign_sphere (ht : t ≤ Fintype.card ι) (g : κ → Symp ι F2) (j : κ) :
    ∑ v ∈ sphere ι t, F2.sign ℝ (readout g v j) =
      #(sphere ι t) * bias (Fintype.card ι) (weight (g j)) t := by
  rw [card_sphere, w_mul_bias (weight_le_card _) ht, kp_eq_krawtchouk,
    Nat.sub_add_cancel (weight_le_card _), ← Pauli.sum_f2Sign_form, Int.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  change F2.sign ℝ (form (g j) v) = _
  rw [form_comm]
  rcases F2.eq_zero_or_eq_one (form v (g j)) with he | he <;>
    norm_num [he, F2.sign, F2, ZMod.val_one]

variable [Fintype κ] {A : Finset (Symp ι F2)} {ε q C : ℝ}

/-- A partial injection forces a small bias budget. -/
theorem partial_entropy (ht : t ≤ Fintype.card ι) (ha : A ⊆ sphere ι t)
    (hi : Set.InjOn (readout g) A) (he : ε < 1)
    (hsize : (1 - ε) * w t (Fintype.card ι) ≤ (#A : ℝ))
    (hb : Fintype.card κ * q ≤ ∑ j, |bias (Fintype.card ι) (weight (g j)) t|) :
    log ((1 - ε) * w t (Fintype.card ι)) + Fintype.card κ * (max 0 (q - ε)) ^ 2 / 2 ≤
      Fintype.card κ * log 2 := by
  rw [← card_sphere] at hsize ⊢
  apply F2.log_card_of_partial_injection_abs (sphere_nonempty ht) ha hi he hsize
  simp_rw [sum_sign_sphere ht, abs_mul, Nat.abs_cast, ← mul_sum]
  gcongr

theorem partial_bias_budget (ht : t ≤ Fintype.card ι) (ha : A ⊆ sphere ι t)
    (hi : Set.InjOn (readout g) A) (he : ε < 1)
    (hsize : (1 - ε) * w t (Fintype.card ι) ≤ (#A : ℝ)) (hr : 0 < Fintype.card κ)
    (hc : 0 < C) (hp : 0 < width (Fintype.card ι) t C) (hq : 0 ≤ q)
    (hd : Fintype.card κ * (width (Fintype.card ι) t C * q + (3 + C) * t) ≤
      ∑ j, |3 * (Fintype.card ι : ℝ) - 4 * weight (g j)|) :
    q ^ t ≤ budget (Fintype.card ι) t (Fintype.card κ) C ε := by
  have hh := partial_entropy ht ha hi he hsize
    (mean_bias (fun j => weight (g j)) hr ht (fun _ => weight_le_card _) hc hp hq hd)
  have hr' : (0 : ℝ) < Fintype.card κ := by positivity
  have hs : (max 0 (q ^ t - C⁻¹ ^ t - ε)) ^ 2 ≤ 2 * (log 2 -
      log ((1 - ε) * w t (Fintype.card ι)) / Fintype.card κ) := by
    field_simp
    rw [one_div]
    linarith only [hh]
  unfold budget
  linarith only [(le_max_right _ _).trans (Real.le_sqrt_of_sq_le hs)]

/-- **General finite concentration estimate.** The absolute deviation
from the balanced row weight is limited by the fraction of the sphere
that can be distinguished. -/
theorem partial_deviation (ht₀ : 0 < t) (ht : t ≤ Fintype.card ι) (ha : A ⊆ sphere ι t)
    (hi : Set.InjOn (readout g) A) (he : ε < 1)
    (hsize : (1 - ε) * w t (Fintype.card ι) ≤ (#A : ℝ)) (hr : 0 < Fintype.card κ)
    (hc : 0 < C) (hp : 0 < width (Fintype.card ι) t C) :
    ∑ j, |3 * (Fintype.card ι : ℝ) - 4 * weight (g j)| ≤
      Fintype.card κ * (width (Fintype.card ι) t C *
        root (Fintype.card ι) t (Fintype.card κ) C ε + (3 + C) * t) := by
  let d := ∑ j, |3 * (Fintype.card ι : ℝ) - 4 * weight (g j)|
  let r : ℝ := Fintype.card κ
  let L := width (Fintype.card ι) t C
  let x := (d / r - (3 + C) * t) / L
  have hr' : 0 < r := by unfold r; positivity
  have hx : r * (L * x + (3 + C) * t) = d := by
    unfold x
    rw [mul_div_cancel₀ _ hp.ne', sub_add_cancel, mul_div_cancel₀ _ hr'.ne']
  have hu : x ≤ root (Fintype.card ι) t (Fintype.card κ) C ε := by
    rcases le_total x 0 with h | h
    · exact h.trans (exp_pos _).le
    exact le_root ht₀ (partial_bias_budget ht ha hi he hsize hr hc hp h hx.le)
  exact hx.ge.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left hu hp.le) _) hr'.le)

/-- **Incidence floor** on a sphere, permitting a fraction of
indistinguishable errors. -/
theorem partial_cost (ht₀ : 0 < t) (ht : t ≤ Fintype.card ι) (ha : A ⊆ sphere ι t)
    (hi : Set.InjOn (readout g) A) (he : ε < 1)
    (hsize : (1 - ε) * w t (Fintype.card ι) ≤ (#A : ℝ)) (hr : 0 < Fintype.card κ)
    (hc : 0 < C) (hp : 0 < width (Fintype.card ι) t C) :
    Fintype.card κ * width (Fintype.card ι) t C *
      (1 - root (Fintype.card ι) t (Fintype.card κ) C ε) ≤
        4 * ((∑ j, weight (g j) : ℕ) : ℝ) := by
  have hh := partial_deviation ht₀ ht ha hi he hsize hr hc hp
  have hd := (sum_le_sum (s := univ) fun j _ =>
    le_abs_self (3 * (Fintype.card ι : ℝ) - 4 * weight (g j))).trans hh
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hd
  unfold width at hd ⊢
  rw [Nat.cast_sum]
  linarith only [hd]

end Symp.Checks
