/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Adaptive.Instrument
import FTQCLean.Quantum.DecoherenceFree

/-!
# Time lower bounds for Rydberg schedules

The machine checks the minimum move duration but does not impose a speed or acceleration
limit. The motion law below is therefore a separate hypothesis on each executed move.
The scale factor `u` permits rational units without rounding. Choosing a linear or quadratic
law gives the speed or acceleration regime. Compare Xu et al., arXiv:2308.08648, Fig. 2 and
Methods, and arXiv:2612.07454v1, Eq. (1), for the square-root travel-time model.
-/

open Finset

namespace AtomArray.Transport

variable {A δ : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {u v R e d : ℕ} {F : ℕ → ℕ}

/-- At time cost `t` each atom may travel at most `F t / (2u)` in either coordinate.
Only actual moves are constrained. -/
def MoveLimit (u : ℕ) (F : ℕ → ℕ) (c : Conf A) : Op A → Prop
  | .move q t => ∀ i, 2 * u * span (c.pos i, q i) ≤ F t
  | _ => True

/-- The move limit holds at every step along the trajectory. -/
def MovesWithin (params : Params) (c : Conf A) (σ : List (Op A)) (u : ℕ)
    (F : ℕ → ℕ) : Prop :=
  ∀ i : Fin σ.length, MoveLimit u F (Schedule.confAt (Machine params A) c σ i.val) σ[i.val]

/-- Time spent moving in this operation. -/
def moving : Op A → ℕ
  | .move _ t => t
  | _ => 0

/-- One global pulse executes a nonempty matching in parallel.
Exclude empty pulses, which may otherwise be inserted for free. -/
def pulsing : Op A → ℕ
  | .rydberg (_ :: _) => 1
  | _ => 0

/-- Charge only operations capable of carrying entanglement between sites. -/
def transportCharge (u R : ℕ) (F : ℕ → ℕ) : Op A → ℕ
  | .move _ t => F t
  | .rydberg (_ :: _) => u * R
  | _ => 0

private theorem stepBudget_le {op : Op A}
    (hv : (Machine params A).valid c op = true) (hm : MoveLimit u F c op)
    (hR : params.rGate2 ≤ (R : ℤ) ^ 2) :
    u * stepBudget c op ≤ transportCharge u R F op := by
  cases op with
  | move q t =>
    change u * (2 * reach (moveLinks c.pos q)) ≤ F t
    rw [← mul_assoc, mul_comm u, reach]
    by_cases hn : (moveLinks c.pos q).toFinset.Nonempty
    · obtain ⟨a, ha, hmax⟩ := exists_mem_eq_sup _ hn span
      rw [hmax]
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact hm i
    · simp [not_nonempty_iff_eq_empty.mp hn]
  | rydberg ps =>
    rcases ps with _ | ⟨p, ps⟩
    · simp [stepBudget, pulseLinks, reach, transportCharge]
    refine Nat.mul_le_mul_left u (show reach (pulseLinks c.pos (p :: ps)) ≤ R from ?_)
    simp only [Machine, validRydbergB, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hv
    refine reach_le.mpr fun a ha ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact span_le_of_distSq_le ((hv.1.2 p hp).2.trans hR)
  | _ => simp [stepBudget, transportCharge]

/-- The movement law need not constrain the gate radius or vice versa. -/
theorem budget_le_charge (hr : Schedule.run (Machine params A) c σ = some tr)
    (hm : MovesWithin params c σ u F) (hR : params.rGate2 ≤ (R : ℤ) ^ 2) :
    u * budget params c σ ≤ (σ.map (transportCharge u R F)).sum := by
  induction σ generalizing c tr with
  | nil => simp [budget]
  | cons op ops ih =>
    obtain ⟨hv, tr', hr', -⟩ := Schedule.run_cons_eq_some hr
    have hh : MoveLimit u F c op := hm ⟨0, by simp⟩
    have ht : MovesWithin params ((Machine params A).next c op) ops u F := fun i ↦ hm i.succ
    rw [budget, mul_add]
    exact Nat.add_le_add (stepBudget_le hv hh hR) (ih hr' ht)

/-- Separate the two possible sources of transport. Other operations
cost no parallel displacement, regardless of their durations. -/
theorem budget_le_active (hr : Schedule.run (Machine params A) c σ = some tr)
    (hm : MovesWithin params c σ u (fun t => v * t ^ 1))
    (hR : params.rGate2 ≤ (R : ℤ) ^ 2) :
    u * budget params c σ ≤ v * (σ.map moving).sum + u * R * (σ.map pulsing).sum := by
  refine (budget_le_charge hr hm hR).trans ?_
  clear hr hm
  induction σ with
  | nil => simp
  | cons op os ih =>
    cases op
    case' rydberg ps => cases ps
    all_goals simp only [List.map_cons, List.sum_cons, moving, pulsing, transportCharge,
      pow_one, mul_add, mul_zero, mul_one] at ih ⊢
    all_goals omega

/-- **Per-step time law.** This retains the full duration profile. For instance, a constant
`F` gives a parallel depth bound and a quadratic `F` charges the sum of squared durations. -/
theorem budget_le_sum (hr : Schedule.run (Machine params A) c σ = some tr)
    (hm : MovesWithin params c σ u F)
    (hR : params.rGate2 ≤ (R : ℤ) ^ 2) (hg : u * R ≤ F params.tRydberg) :
    u * budget params c σ ≤ ((Schedule.stepDurs (Machine params A) c σ).map F).sum := by
  refine (budget_le_charge hr hm hR).trans ?_
  clear hr hm
  induction σ generalizing c with
  | nil => exact le_rfl
  | cons op os ih =>
    refine Nat.add_le_add ?_ (ih (c := (Machine params A).next c op))
    cases op with
    | move => exact le_rfl
    | rydberg ps => cases ps with
      | nil => exact Nat.zero_le _
      | cons => exact hg
    | _ => exact Nat.zero_le _

private theorem sum_pow_le (l : List ℕ) (he : 0 < e) :
    (l.map fun t ↦ t ^ e).sum ≤ l.sum ^ e := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.sum_cons]
    exact (Nat.add_le_add_left ih _).trans (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) he.ne')

/-- **Elapsed-time law.** For `e = 1` the speed cap is `v / (2u)` lattice spacings per ns.
For `e = 2`, the cubic-spline model `6 ℓ ≤ a t²` suffices with `u = 3`, `v ≥ a`.
The same budget must cover the gate radius over the duration of a pulse. -/
theorem budget_le_time (hr : Schedule.run (Machine params A) c σ = some tr) (he : 0 < e)
    (hm : MovesWithin params c σ u (fun t ↦ v * t ^ e))
    (hR : params.rGate2 ≤ (R : ℤ) ^ 2) (hg : u * R ≤ v * params.tRydberg ^ e) :
    u * budget params c σ ≤ v * tr.totalDur ^ e := by
  refine (budget_le_sum hr hm hR hg).trans ?_
  rw [List.sum_map_mul_left, Schedule.run_totalDur_eq_sum _ _ _ hr]
  exact Nat.mul_le_mul_left _ (sum_pow_le _ he)

/-- Convert any parallel displacement bound to an elapsed-time bound. -/
theorem cost_time {k n N H T : ℕ} (h : k ^ 2 * d ≤ 108 * n * N * H ^ 2)
    (hcost : u * H ≤ v * T ^ e) :
    u ^ 2 * k ^ 2 * d ≤ 108 * n * N * v ^ 2 * T ^ (2 * e) := by
  rw [mul_assoc (u ^ 2)]
  refine (Nat.mul_le_mul_left _ h).trans ?_
  have ht := Nat.pow_le_pow_left hcost 2
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm e] at ht
  rw [mul_left_comm (u ^ 2), mul_assoc _ (v ^ 2)]
  exact Nat.mul_le_mul_left _ ht

/-- **Space and elapsed time for syndrome extraction.** The accepted map only needs to
agree with the ideal zero-syndrome map on `1`. For a constant-rate, linear-distance
stabilizer family on `N = O(n)` atoms and fixed positive physical scales, time is
`Ω(√n)` with bounded speed, or `Ω(n^(1/4))` under the quadratic displacement law. -/
theorem syndrome_time_bound (hp : Function.Injective c.pos) (hs : 0 < params.minSep)
    (hr : Schedule.run (Machine params A) c σ = some tr) (g f : δ ↪ A) (a : A → F2)
    (S : Finset (Fin tr.moments.flatten.numMeas → F2)) (C : StabCode δ)
    (hzero : (dataFamily tr.moments.flatten g f a S).map 1 = C.projector)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (he : 0 < e)
    (hm : MovesWithin params c σ u (fun t ↦ v * t ^ e))
    (hR : params.rGate2 ≤ (R : ℤ) ^ 2) (hg : u * R ≤ v * params.tRydberg ^ e) :
    u ^ 2 * C.numLogical ^ 2 * d ≤
      108 * Fintype.card δ * Fintype.card A * v ^ 2 * tr.totalDur ^ (2 * e) := by
  rw [C.projector_eq_projMatrix] at hzero
  have h := accepted_bound hp hs hr g f a S (Q := C.codeSpace)
    (by rw [hzero, Submodule.projMatrix_mul_self])
    (hzero.symm ▸ QCode.projMatrix_ne_zero C.codeSpace_ne_bot)
    C.finrank_codeSpace.ge (StabCode.distGE_codeSpace_iff.mpr hd) hd'
  exact cost_time h (budget_le_time hr he hm hR hg)

end AtomArray.Transport
