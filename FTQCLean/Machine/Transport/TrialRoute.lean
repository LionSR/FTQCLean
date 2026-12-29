/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.TrialPulse
import FTQCLean.Machine.Transport.WireRoute

/-!
# A joint price for motion and elapsed time

A history can be reweighted by any function bounded by an exponential
of the geometric mean of its parallel and total displacement costs.
The bound holds for normalized weighted scores at arbitrary stopping
times. The controller can use dephasing flags, even if there is no
lower bound on any dephasing rate.
-/

open Real

namespace AtomArray.Transport.PhaseNoise

variable {A Ω δ : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {κ : SiteLaw A} {ν : Conf A → PhaseNoise A} {K : κ.Split ν params}
  {u d : ℕ} {H : ℕ → ℕ} {c : Conf A} {σ : List (Op A)} {R : List (MaskedLayer A)}

theorem Feedback.Path.moves {prog : Feedback A Ω} {ω : Ω} {s : List F2}
    (hp : Path K c prog ω σ R s) (hl : Legal K u H c prog) : MovesWithin params c σ u H := by
  induction hp with
  | stop => intro i; exact Fin.elim0 i
  | @act c o next ω σ R s j a _ ih =>
    cases hl with
    | act _ hm ht =>
      intro i
      cases i using Fin.cases with
      | zero => exact hm
      | succ i => exact ih (ht j a) i

/-- The atom-array clock ignores the configuration. Thus logging
the instructions alone suffices to measure the physical duration. -/
theorem trace_duration {tr : Trace (Machine params A)}
    (hr : Schedule.run (Machine params A) c σ = some tr) :
    tr.totalDur = (σ.map ((Machine params A).dur c)).sum := by
  rw [Schedule.run_totalDur_eq_sum _ _ _ hr]
  clear hr
  induction σ generalizing c with
  | nil => rfl
  | cons o σ ih =>
    change ((Machine params A).dur c o ::
      Schedule.stepDurs (Machine params A) ((Machine params A).next c o) σ).sum =
      ((Machine params A).dur c o :: σ.map ((Machine params A).dur c)).sum
    rw [List.sum_cons, List.sum_cons]
    exact congrArg ((Machine params A).dur c o + ·) (ih (c := (Machine params A).next c o))

open Feedback

/-- **Adaptive exponential test for the realized transport work.**
The price condition only needs checking for physically valid histories.
Both the total link length and the sum of maximum step lengths enter
the condition. The experiment may have an arbitrary number of atoms. -/
theorem Trial.route {V W : Ω → ℝ} {P : LeafRule A Ω} {v X y m b : ℝ} {f : Ω → δ ↪ A}
    (h : Trial K u H (fun ω => W ω * V ω) c P v)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep) (hd : 2 ≤ d)
    (hb : 0 < b) (hmax : ∀ ω, V ω ≤ b)
    (hc : Demands params c P V f d X b m) (hw : ∀ ω, 0 ≤ W ω)
    (hcap : ∀ ω σ R, P ω σ R → MovesWithin params c σ u H →
      ∀ tr, Schedule.run (Machine params A) c σ = some tr → ∀ k : ℕ,
        k ^ 2 * d ≤ 108 * Fintype.card δ * budget params c σ * work (links params c σ) →
          W ω ≤ exp ((y - min X k) / m * log 2)) :
    exp ((X - y) / m * log 2) * v ≤ b := by
  obtain ⟨prog, hl, ha, he⟩ := h.control
  refine (mul_le_mul_of_nonneg_left (he 0) (exp_pos _).le).trans ?_
  rw [← smul_eq_mul, ← map_smul]
  apply mean_le_const
  intro ω σ R s ht
  change exp _ * (W ω * V ω) ≤ b
  by_cases hv : 0 < V ω
  · obtain ⟨tr, hr⟩ := ht.run hl
    have hω := ha _ _ _ _ ht
    obtain ⟨k, hk, hV⟩ := hc ω σ R hω hv ht.aligned tr hr
    obtain ⟨hj, hc', _⟩ := run_spec hp hsep hr
    have hcost := (hk.route ht.aligned).work_bound hd (hj.comp (f ω).injective)
      hc'.boundaryBound
    have hw' := hcap _ _ _ hω (ht.moves hl) tr hr k (hcost.trans_eq (by ring))
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw' (exp_pos _).le) hv.le).trans ?_
    rw [← exp_add, show (X - y) / m * log 2 + (y - min X k) / m * log 2 =
      (X - min X k) / m * log 2 by ring]
    rcases le_total (k : ℝ) X with hle | hle
    · rw [min_eq_right hle]
      exact hV
    rw [min_eq_left hle, sub_self, zero_div, zero_mul, exp_zero, one_mul]
    exact hmax ω
  exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    (mul_nonpos_of_nonneg_of_nonpos (hw ω) (not_lt.mp hv))).trans hb.le

end AtomArray.Transport.PhaseNoise
