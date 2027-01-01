/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Adaptive.FeedbackNetwork
import FTQCLean.Machine.Transport.Spatial.Radial

/-!
# Density charged at the beginning of each wire

An atom launches one wire per contact. A uniform density counts every
launch. A localized density has a cost per pulse independent of the
number of ancillary atoms. Both accounting rules hold pathwise.
-/

open Finset Real

namespace AtomArray.Transport.PhaseNoise.Feedback

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params}
  {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}

/-- Sum the density at the two endpoints of each actual CZ. -/
noncomputable def launches (params : Params) (a : Point → ℝ) (c : Conf A) :
    List (Op A) → ℝ
  | [] => 0
  | o :: σ => (∑ i ∈ coupled o, a (c.pos i)) +
      launches params a ((Machine params A).next c o) σ

theorem launches_add (params : Params) (a b : Point → ℝ) (c : Conf A) (σ : List (Op A)) :
    launches params (fun p => a p + b p) c σ =
      launches params a c σ + launches params b c σ := by
  induction σ generalizing c with
  | nil => simp [launches]
  | cons o σ ih =>
    rw [launches, sum_add_distrib]
    erw [ih]
    rw [launches, launches, add_add_add_comm]

theorem launches_const (hr : Schedule.run (Machine params A) c σ = some tr) (y : ℝ) :
    launches params (fun _ => y) c σ = 2 * (σ.map czCount).sum * y := by
  induction σ generalizing c tr with
  | nil => simp [launches]
  | cons o σ ih =>
    obtain ⟨hv, tr', hr', _⟩ := Schedule.run_cons_eq_some hr
    rw [launches, ih hr', sum_const, nsmul_eq_mul, card_coupled hv, List.map_cons, List.sum_cons]
    push_cast
    ring

theorem launches_nonneg (params : Params) {a : Point → ℝ} (ha : ∀ p, 0 ≤ a p)
    (c : Conf A) (σ : List (Op A)) :
    0 ≤ launches params a c σ := by
  induction σ generalizing c with
  | nil => exact le_rfl
  | cons o σ ih => rw [launches]; exact add_nonneg (sum_nonneg fun _ _ => ha _) (ih _)

/-- Each occupied site occurs at most once per pulse. -/
theorem launches_local (hr : Schedule.run (Machine params A) c σ = some tr)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    {a : Point → ℝ} {b : ℝ} (hb : 0 ≤ b) (ha : ∀ U : Finset Point, ∑ p ∈ U, a p ≤ b) :
    launches params a c σ ≤ (σ.map pulsing).sum * b := by
  induction σ generalizing c tr with
  | nil => simp [launches]
  | cons o σ ih =>
    obtain ⟨hv, tr', hr', _⟩ := Schedule.run_cons_eq_some hr
    rw [launches, List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    refine add_le_add ?_ (ih hr' (next_injective hp hsep hv))
    by_cases ho : pulsing o = 0
    · simp [ho, coupled_free hv ho]
    rw [← sum_image hp.injOn]
    exact (ha _).trans (le_mul_of_one_le_left hb
      (by exact_mod_cast (show 1 ≤ pulsing o by omega)))

/-- Summing the charges of every potential center costs only linearly
in the outer scale and the number of gates. -/
theorem launches_centers (hr : Schedule.run (Machine params A) c σ = some tr)
    (U : Finset Point) (t : ℕ) :
    ∑ x ∈ U, launches params (radial t x) c σ ≤
      16 * (σ.map czCount).sum * ((2 : ℝ) ^ t - 1) := by
  induction σ generalizing c tr with
  | nil => simp [launches]
  | cons o σ ih =>
    obtain ⟨hv, tr', hr', _⟩ := Schedule.run_cons_eq_some hr
    simp only [launches, sum_add_distrib, List.map_cons, List.sum_cons, Nat.cast_add]
    rw [sum_comm]
    have hx (i : A) : ∑ x ∈ U, radial t x (c.pos i) ≤ 8 * ((2 : ℝ) ^ t - 1) := by
      simpa only [radial_comm t (c.pos i)] using sum_radial U (c.pos i) t
    refine (add_le_add (sum_le_sum fun i _ => hx i) (ih hr')).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, card_coupled hv]
    push_cast
    ring

end AtomArray.Transport.PhaseNoise.Feedback
