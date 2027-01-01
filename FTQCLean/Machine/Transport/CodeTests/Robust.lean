/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Spatial.Packing
import FTQCLean.Machine.Transport.Network.Transfer
import FTQCLean.Machine.Transport.Timing.Time

/-!
# Approximate syndrome extraction without a space allowance

The score is an operational test on a single maximally entangled input. A score
above one half forces the two geometric constraints below for every successful
nonadaptive array run. The classical report may even use the final discarded bits.
There is no assumption on matching the input and output atoms or their positions.

Compare Chu and Jiang, arXiv:2609.39705v3, Appendix E.7, Theorem 38 for exact
syndrome extraction on a fixed nearest-neighbor array without feedforward.
-/

open Finset

namespace AtomArray.Transport

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {m : FlatCircuit A} {p q : A → Point} {L d : ℕ} {g f : δ ↪ A} {a : A → F2}
  {M : B → Pauli δ} {C : StabCode δ}

/-- A report can process all recorded and discarded bits together. -/
abbrev Reporter (B : Type) (m : FlatCircuit A) (f : δ ↪ A) :=
  (Fin m.numMeas → F2) → Outside f → B → F2

/-- Pass probability for the reported syndrome projector on the joint system with
the input reference. All outcomes are retained in the denominator. -/
noncomputable def syndromeScore (M : B → Pauli δ) (m : FlatCircuit A) (g f : δ ↪ A)
    (a : A → F2) (report : Reporter B m f) : ℝ :=
  (dataFamily m g f a univ).instrumentScore fun i =>
    (Pauli.syndromeSpace M (report i.1.val i.2)).projMatrix

/-- A quantitative separation bound. Even nonlocal placement of the data at
initialization is allowed. Only distinct output data sites are required. -/
theorem Causal.score_bound (h : Causal m p q L) (hp : Function.Injective (q ∘ f))
    (hM : C.IsGeneratedBy M) {report : Reporter B m f}
    (hscore : 1 / 2 < syndromeScore M m g f a report)
    (hd : C.DistGE d) (hk : 0 < C.numLogical) (hd' : 2 ≤ d) :
    d ^ 2 ≤ 32 * Fintype.card δ * L ^ 2 ∧
      C.numLogical * d ^ 2 ≤ 512 * Fintype.card δ * L ^ 4 := by
  have hs := hM.splits_of_score (dataFamily_isTP h.hermitian g f a) (spacing_self _)
    (Nat.succ_pos _) (h.factors g f a) (fun i => report i.1.val i.2) hscore
  obtain ⟨h₁, h₂⟩ := split_bound hp hs hd hk hd'
  exact ⟨h₁.trans_eq (by ring), h₂.trans_eq (by ring)⟩

variable {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {u v R e : ℕ}

theorem scale_radius {n D k : ℕ} (ht : u * radius params c σ ≤ v * tr.totalDur ^ e)
    (h : n ≤ D * radius params c σ ^ k) :
    u ^ k * n ≤ D * v ^ k * tr.totalDur ^ (k * e) := by
  refine (Nat.mul_le_mul_left (u ^ k) h).trans ?_
  rw [mul_left_comm, ← mul_pow, mul_assoc, mul_comm k e, pow_mul, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)

/-- **Ancilla-independent time converse.** The score need only exceed one half.
For linear distance this forces propagation time of order at least `n^(1/(2e))`
for fixed positive physical scales, with any number of ancillary atoms. -/
theorem robust_time_bound (hp : Function.Injective c.pos) (hs : 0 < params.minSep)
    (hr : Schedule.run (Machine params A) c σ = some tr) (hM : C.IsGeneratedBy M)
    {report : Reporter B tr.moments.flatten f}
    (hscore : 1 / 2 < syndromeScore M tr.moments.flatten g f a report)
    (hd : C.DistGE d) (hk : 0 < C.numLogical) (hd' : 2 ≤ d) (he : 0 < e)
    (hm : MovesWithin params c σ u (fun t => v * t ^ e))
    (hR : params.rGate2 ≤ (R : ℤ) ^ 2) (hg : u * R ≤ v * params.tRydberg ^ e) :
    u ^ 2 * d ^ 2 ≤ 32 * Fintype.card δ * v ^ 2 * tr.totalDur ^ (2 * e) ∧
      u ^ 4 * (C.numLogical * d ^ 2) ≤
        512 * Fintype.card δ * v ^ 4 * tr.totalDur ^ (4 * e) := by
  have hf := (run_spec hp hs hr).1.comp f.injective
  obtain ⟨h₁, h₂⟩ := (run_causal hr).score_bound hf hM hscore hd hk hd'
  have ht := (Nat.mul_le_mul_left u radius_le_budget).trans (budget_le_time hr he hm hR hg)
  exact ⟨scale_radius ht h₁, scale_radius ht h₂⟩

end AtomArray.Transport
