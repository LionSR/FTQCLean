/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.Execution
import FTQCLean.Machine.Transport.Timing.Cones

/-!
# Finite propagation along a successful array schedule

One optical translation contributes its largest actual coordinate displacement.
A pulse contributes its largest interaction span, independently of matching size.
The result uses the disjointness and Hermiticity theorems of the machine checker.
-/

open Finset

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params} {c : Conf A}
  {σ : List (Op A)} {tr : Trace (Machine params A)}

/-- A bound on propagation, counting each layer's maximum displacement only once. -/
noncomputable def radius (params : Params) (c : Conf A) : List (Op A) → ℕ
  | [] => 0
  | op :: ops => reach (stepLinks c op) + radius params ((Machine params A).next c op) ops

theorem radius_le_budget : radius params c σ ≤ budget params c σ := by
  induction σ generalizing c with
  | nil => exact le_rfl
  | cons o σ ih =>
    rw [radius, budget]
    apply Nat.add_le_add _ ih
    cases o <;> simp [stepLinks, stepBudget, reach, two_mul]

private theorem pulse_span (p : A → Point) (ps : List (A × A)) :
    ∀ g ∈ emitRydberg ps, ∀ i ∈ g.support, ∀ j ∈ g.support,
      span (p i, p j) ≤ reach (pulseLinks p ps) := by
  intro g hg i hi j hj
  simp only [emitRydberg, List.mem_filterMap] at hg
  obtain ⟨a, ha, he⟩ := hg
  have h : span (p a.1, p a.2) ≤ reach (pulseLinks p ps) :=
    reach_le.mp le_rfl _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  split_ifs at he with hne
  · obtain rfl := Option.some.inj he
    simp only [CircuitInstr.support_gate, CliffordGate.support_CZ, mem_insert,
      mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp [span_refl]
    · exact h
    · rwa [span_comm]
    · simp [span_refl]

theorem causal_step {o : Op A} (hv : (Machine params A).valid c o = true) :
    Causal ((Machine params A).emit c o) c.pos (Conf.pos ((Machine params A).next c o))
      (reach (stepLinks c o)) := by
  refine Causal.layer (A := A) (Machine.emit_isDisjoint hv)
    (Machine.emit_measHermitian c o) ?_ ?_
  · intro i
    cases o with
    | move q t =>
      change span (c.pos i, q i) ≤ reach (moveLinks c.pos q)
      exact reach_le.mp le_rfl _ (List.mem_map.mpr ⟨i, by simp, rfl⟩)
    | _ => exact (span_refl _).le.trans (Nat.zero_le _)
  · cases o with
    | move q t => exact fun _ hg => nomatch hg
    | wait t => exact fun _ hg => nomatch hg
    | rydberg ps => exact pulse_span c.pos ps
    | raman gs =>
      intro g hg i hi j hj
      obtain rfl := card_le_one.mp (raman_support hv g hg) i hi j hj
      exact (span_refl _).le.trans (Nat.zero_le _)
    | measure qs =>
      intro g hg i hi j hj
      change g ∈ qs.map (fun q => CircuitInstr.mpp (Pauli.Z q)) at hg
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
      simp only [CircuitInstr.support_mpp, GenPauli.support_Z, mem_singleton] at hi hj
      subst i j
      exact (span_refl _).le.trans (Nat.zero_le _)

/-- Propagation for every successful execution. This part is independent of the
speed law and does not require a lower bound on the minimum separation. -/
theorem run_causal (hr : Schedule.run (Machine params A) c σ = some tr) :
    Causal tr.moments.flatten c.pos (Conf.pos tr.finalConf) (radius params c σ) := by
  induction σ generalizing c tr with
  | nil =>
    simp only [Schedule.run, Option.some.injEq] at hr
    subst tr
    exact Causal.layer Moment.isDisjoint_nil (by trivial) (fun _ => (span_refl _).le)
      (fun _ h => nomatch h)
  | cons op ops ih =>
    obtain ⟨hv, tr', hr', rfl⟩ := Schedule.run_cons_eq_some hr
    simp only [flatten_step, radius]
    exact (causal_step hv).append (ih hr')

end AtomArray.Transport
