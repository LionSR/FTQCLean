/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.RecordedKraus

/-!
# Quantum outputs conditioned on classical records

A record is a function on the Kraus index. Keeping one recorded value sums
only mutually exclusive alternatives. The remaining output basis, including
any live reference, stays quantum. Discarding work is a separate operation,
not a change of the record or a measurement of the surviving basis.
-/

open Finset Matrix
open scoped Matrix ComplexOrder

namespace FTQCLean.RecordedKraus

variable {A B C E F : Type} [Fintype A] [Fintype B]

section Outcome

variable [DecidableEq F] (K : KrausFamily A B)

/-- Sum the unnormalized branches with a specified reported value. -/
noncomputable def outcome (report : K.Index → F) (ρ : Matrix A A ℂ) (f : F) :
    Matrix B B ℂ :=
  ∑ k with report k = f, branch K ρ k

omit [Fintype B] in
theorem outcome_posSemidef [Finite B] (report : K.Index → F) {ρ : Matrix A A ℂ}
    (hρ : ρ.PosSemidef) (f : F) : (outcome K report ρ f).PosSemidef := by
  classical
  unfold outcome
  apply Matrix.posSemidef_sum
  exact fun k _ => branch_posSemidef K hρ k

omit [Fintype B] in
theorem outcome_entry (report : K.Index → F) (ρ : Matrix A A ℂ) (f : F) (b b' : B) :
    outcome K report ρ f b b' = ∑ k with report k = f, branch K ρ k b b' := by
  rw [outcome, Matrix.sum_apply]

omit [Fintype B] in
theorem sum_outcome [Fintype F] (report : K.Index → F) (ρ : Matrix A A ℂ) :
    (∑ f, outcome K report ρ f) = K.map ρ := by
  classical
  unfold outcome
  rw [sum_fiberwise_eq_sum_filter]
  simp only [mem_univ, filter_true, KrausFamily.map_apply, branch]

theorem sum_trace_outcome [Fintype F] [DecidableEq A] (report : K.Index → F)
    (hK : K.IsTP) (ρ : Matrix A A ℂ) :
    ∑ f, (outcome K report ρ f).trace = ρ.trace := by
  rw [← Matrix.trace_sum, sum_outcome]
  exact KrausFamily.trace_map hK ρ

end Outcome

section Discard

variable [DecidableEq B] [Fintype E] [DecidableEq E]

/-- The hidden basis index in this family belongs to the discarded work,
not to the quantum output. The physical Kraus outcome still precedes it. -/
abbrev discardWork (K : KrausFamily A (B × E)) : KrausFamily A B :=
  bind K (fun _ => KrausFamily.traceRight B E)

omit [Fintype A] in
theorem discardWork_effect (K : KrausFamily A (B × E)) :
    (discardWork K).effect = K.effect :=
  bind_effect _ _ (fun _ => KrausFamily.isTP_traceRight)

omit [Fintype A] in
theorem discardWork_isTP [DecidableEq A] (K : KrausFamily A (B × E)) (hK : K.IsTP) :
    (discardWork K).IsTP :=
  bind_isTP _ _ hK (fun _ => KrausFamily.isTP_traceRight)

/-- In particular both retained row and column may carry different
reference coordinates. No additional diagonal restriction is imposed. -/
theorem discardWork_entry (K : KrausFamily A (B × E)) (ρ : Matrix A A ℂ)
    (k : K.Index) (e : E) (b b' : B) :
    branch (discardWork K) ρ ⟨k, e⟩ b b' = branch K ρ k (b, e) (b', e) := by
  unfold discardWork
  rw [bind_branch]
  exact traceRight_branch (branch K ρ k) e b b'

variable [DecidableEq F]

/-- Computational-basis expansion of an instrument that discards work
while retaining its original recorded outcomes. -/
theorem discardWork_outcome_entry (K : KrausFamily A (B × E)) (report : K.Index → F)
    (ρ : Matrix A A ℂ) (f : F) (b b' : B) :
    outcome (discardWork K) (fun ke => report ke.1) ρ f b b' =
      ∑ k with report k = f, ∑ e : E, branch K ρ k (b, e) (b', e) := by
  rw [outcome_entry]
  simp only [sum_filter]
  change (∑ ke : Σ _ : K.Index, E,
    if report ke.1 = f then branch (discardWork K) ρ ke b b' else 0) = _
  rw [Fintype.sum_sigma]
  classical
  apply sum_congr rfl
  intro k _
  by_cases h : report k = f
  · simp only [h, ite_true, discardWork_entry]
  · simp [h]

end Discard

section FeedForward

variable [Fintype C] [DecidableEq F]

/-- Execute a recorded operation before forgetting any of its Kraus labels.
The next operation sees the actual earlier report. -/
abbrev onOutcome (K : KrausFamily A B) (report : K.Index → F) (next : F → KrausFamily B C) :
    KrausFamily A C :=
  bind K (fun k => next (report k))

omit [Fintype A] [DecidableEq F] in
theorem onOutcome_isTP [DecidableEq A] [DecidableEq B] (K : KrausFamily A B)
    (report : K.Index → F) (next : F → KrausFamily B C) (hK : K.IsTP)
    (hn : ∀ f, (next f).IsTP) : (onOutcome K report next).IsTP :=
  bind_isTP _ _ hK (fun k => hn (report k))

omit [Fintype C] in
/-- Grouping the physical alternatives by their earlier report commutes
with a subsequent quantum channel determined by that report. -/
theorem onOutcome_eq (K : KrausFamily A B) (report : K.Index → F)
    (next : F → KrausFamily B C) (ρ : Matrix A A ℂ) (f : F) :
    outcome (onOutcome K report next) (fun ks => report ks.1) ρ f =
      (next f).map (outcome K report ρ f) := by
  classical
  unfold outcome
  rw [map_sum]
  simp only [sum_filter]
  change (∑ ks : Σ k : K.Index, (next (report k)).Index,
    if report ks.1 = f then branch (onOutcome K report next) ρ ks else 0) = _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro k _
  by_cases h : report k = f
  · simp only [h, ite_true, KrausFamily.map_apply]
    subst f
    exact sum_congr rfl fun s _ => bind_branch K (fun k => next (report k)) ρ k s
  · simp [h]

end FeedForward
end FTQCLean.RecordedKraus
