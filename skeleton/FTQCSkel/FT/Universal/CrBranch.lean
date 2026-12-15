/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.GateSet

/-!
# The branches of the classical records

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (item 5:
measurements at any time, with free and flawless classical computation on their outcomes
controlling later gates) and Theorem 10.4 (L8775).

An ideal circuit with intermediate measurements whose gates are chosen by the classical records
is run on the branches of the records: `Ψ ρ` is the unnormalised state of the register on the
branch in which the records are `ρ`. A step is either a unitary chosen by the records or the
`Z` measurement of a qubit written into a record slot. Two runs whose unitaries are close step
by step, up to a global phase per step, have close outcome laws.

## Main definitions

* `CRec.BStep`, `CRec.bStep`, `CRec.brRun`, `CRec.brLaw`: steps, runs and outcome laws.
* `CRec.BClose`: two steps within `δ` of each other.

## Main statements

* `CRec.statDist_brLaw_le`: close runs have close outcome laws.
* `CRec.brRun_append_units`: consecutive unitaries are one step.
* `CRec.isProbDist_brLaw`: the outcome law is a probability distribution.
-/

open Finset Matrix

namespace CRec

variable {ι R : Type}

/-- **A step of a run on the branches of the records**: a unitary chosen by the records, or the
`Z` measurement of the qubit `q` written into the record slot `s`. -/
inductive BStep (ι R : Type) : Type
  /-- The matrix `U ρ` on the branch with the records `ρ`. -/
  | unit (U : (R → F2) → Matrix (ι → F2) (ι → F2) ℂ)
  /-- The `Z` measurement of `q`, its outcome written into the slot `s`. -/
  | meas (q : ι) (s : R)

/-- The record slot a step writes. -/
def BStep.slot : BStep ι R → Option R
  | .unit _ => none
  | .meas _ s => some s

variable [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]

/-- **The unitary steps**: every matrix chosen by the records is unitary. -/
def BUnitary (c : List (BStep ι R)) : Prop :=
  ∀ U, BStep.unit U ∈ c → ∀ ρ, U ρ ∈ Matrix.unitaryGroup (ι → F2) ℂ

/-- **One step on the branches**: a unitary acts on every branch as the matrix chosen by its
records; the measurement of `q` into the slot `s` sends the branch with `ρ s = 0` to the two
branches of its outcome, leaving `q` in the measured basis state. -/
noncomputable def bStep : BStep ι R → ((R → F2) → (ι → F2) → ℂ) → (R → F2) → (ι → F2) → ℂ
  | .unit U, Ψ => fun ρ => U ρ *ᵥ Ψ ρ
  | .meas q s, Ψ => fun ρ x => if x q = ρ s then Ψ (Function.update ρ s 0) x else 0

/-- **The branches after a list of steps**, from `|0…0⟩` with every record `0`. -/
noncomputable def brRun (c : List (BStep ι R)) : (R → F2) → (ι → F2) → ℂ :=
  c.foldl (fun Ψ a => bStep a Ψ) fun ρ x => if ρ = 0 ∧ x = 0 then 1 else 0

/-- **The outcome law of a run**: the final `Z` measurement `x` of every qubit and the records
`ρ`, read out classically by `rd`. -/
noncomputable def brLaw {Out : Type} [DecidableEq Out] (rd : (ι → F2) → (R → F2) → Out)
    (c : List (BStep ι R)) (o : Out) : ℝ :=
  ∑ ρ, ∑ x, if rd x ρ = o then ‖brRun c ρ x‖ ^ 2 else 0

open scoped Matrix.Norms.L2Operator in
/-- **Two steps within `δ`**: the same measurement, or two unitaries whose matrices on every
branch are within `δ` in operator norm up to one global phase `μ`. -/
def BClose (δ : ℝ) (a b : BStep ι R) : Prop :=
  (∃ q s, a = .meas q s ∧ b = .meas q s) ∨
    ∃ (U U' : (R → F2) → Matrix (ι → F2) (ι → F2) ℂ) (μ : ℂ), a = .unit U ∧ b = .unit U' ∧
      ‖μ‖ = 1 ∧ ∀ ρ, ‖U ρ - μ • U' ρ‖ ≤ δ

/-- The run of a list followed by one more step. -/
theorem brRun_append_singleton (c : List (BStep ι R)) (a : BStep ι R) :
    brRun (c ++ [a]) = bStep a (brRun c) := by
  simp [brRun, List.foldl_append]

/-- The run of a concatenation: the second list run from the branches of the first. -/
theorem brRun_append (c c' : List (BStep ι R)) :
    brRun (c ++ c') = c'.foldl (fun Ψ a => bStep a Ψ) (brRun c) := by
  simp [brRun, List.foldl_append]

-- SKEL unit=g10.cr_branch size=S route=induction on l (reverse induction), bStep of unit is
--   mulVec, Matrix.mulVec_mulVec, List.prod of reverse map
/-- **Consecutive unitaries are one step**: the unitaries `l` (the first acting first) followed
by `c'` act as the one unitary `U_n ρ ⋯ U_1 ρ`. -/
theorem brRun_append_units (c : List (BStep ι R))
    (l : List ((R → F2) → Matrix (ι → F2) (ι → F2) ℂ)) (c' : List (BStep ι R)) :
    brRun (c ++ l.map BStep.unit ++ c') =
      brRun (c ++ [BStep.unit fun ρ => (l.reverse.map fun U => U ρ).prod] ++ c') := by
  sorry

-- SKEL unit=g10.cr_branch size=M route=the total weight ∑ ρ ∑ x ‖Ψ ρ x‖ ^ 2 does not grow: a
--   unitary keeps the weight of every branch; a measurement maps the branches with ρ s = 0 onto
--   the branches of both outcomes, projecting, and drops the others; then contraction, the
--   telescoping sum ‖Φ_n - Φ'_n‖ ≤ ∑ δ with the phases μ multiplied out (a global phase per step
--   commutes with every later step), the Born bound of CompilingBudget.statDist_born_le for
--   vectors of norm at most one on (R → F2) × (ι → F2), and statDist_map_le for the readout
open scoped Matrix.Norms.L2Operator in
/-- **Close runs have close outcome laws**: if the steps of two runs of unitaries and
measurements are pairwise within `δ`, the outcome laws are within `n δ` in statistical
distance, `n` the number of steps, for every classical readout. -/
theorem statDist_brLaw_le {Out : Type} [Fintype Out] [DecidableEq Out]
    (rd : (ι → F2) → (R → F2) → Out) {δ : ℝ} (hδ : 0 ≤ δ) {c₁ c₂ : List (BStep ι R)}
    (h₁ : BUnitary c₁) (h₂ : BUnitary c₂) (h : List.Forall₂ (BClose δ) c₁ c₂) :
    statDist (brLaw rd c₁) (brLaw rd c₂) ≤ c₁.length * δ := by
  sorry

-- SKEL unit=g10.cr_branch size=M route=induction on the list with the invariant that the
--   branches vanish unless ρ s = 0 at every slot s not yet written and the total weight is 1;
--   a unitary keeps the weight of each branch, a measurement into an unwritten slot splits the
--   weight of each branch between its two outcomes; then sum over the readout fibres
/-- **The outcome law of a run is a probability distribution** when the matrices are unitary
and every record slot is written at most once. -/
theorem isProbDist_brLaw {Out : Type} [Fintype Out] [DecidableEq Out]
    (rd : (ι → F2) → (R → F2) → Out) {c : List (BStep ι R)} (hu : BUnitary c)
    (hs : (c.filterMap BStep.slot).Nodup) : IsProbDist (brLaw rd c) := by
  sorry

end CRec
