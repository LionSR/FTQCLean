/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Scheduling.LayersInterleave
import FTQCLean.FT.ConstantOverhead.HGP.TowerLaw.TimeSteps

/-!
# The branch operators of a tower as products of step operators

In Gottesman's basic model every location takes one time step, and the gates of one time step
act in parallel on disjoint qubits (`arXiv:1310.2984v3`, `References/arXiv/1310.2984/src/main.tex`,
l.95 and l.111). The operator of a branch of a tower is a last operator times a product over the
time steps of its schedule (`FTQCLean.Tower.OutCirc.Branches.op_ofCirc_eq_prod_layerOp`,
`FTQCLean.Tower.op_slotBranches_ofCirc_eq_prod_layerOp`). This file moves the last operator into
the product, at a chosen time step `d` at or after the last time step of the schedule
(`FTQCLean.Tower.finalAt`), so that the operator of a branch is one product over the time steps
of the clock of step operators that are `1` after `d`.

* For a tower with the branches of its noisy circuit (a Steane tower), the step operator at `u`
  is the ideal operator of the time step `u` of its schedule (`FTQCLean.Tower.Frag.Sched.layerOp`)
  at the record of the branch corrected by the flip of the faults, followed at `d` by the Pauli
  operator of the final error (`FTQCLean.Tower.OutCirc.Branches.ofCircStep`).
* For the slot tower (`FTQCLean.Tower.slotRawBranches`), the step operator at `u` is the ideal
  operator of the time step `u` of its Steane head, placed on the qubits of the slot tower,
  followed at `d` by the slot measurement operator (the projector of the slot outcomes and the
  Pauli operator of the faults at the slot measurements, `FTQCLean.Tower.slotOp`) times the Pauli
  operator of the final error of the head (`FTQCLean.Tower.slotRawStep`).

The faults of a tower enter through the flip of its record and its final error, not as operators
of its time steps.

## Main definitions

* `FTQCLean.Tower.OutCirc.Branches.ofCircStep`: the step operators of a branch of a noisy circuit.
* `FTQCLean.Tower.slotStep`, `FTQCLean.Tower.slotRawStep`: the step operators of a branch of the
  slot construction and of the slot tower.

## Main statements

* `FTQCLean.Tower.OutCirc.Branches.op_ofCirc_eq_prod_ofCircStep`
* `FTQCLean.Tower.op_slotRawBranches_eq_prod_slotRawStep`

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, l.95 (every location takes one
time step), l.111 (gates in parallel) and l.573 (the measured ancilla).
-/

open Finset Matrix

namespace FTQCLean.Tower

namespace Frag.Sched

variable {Q : Type} [Fintype Q] [DecidableEq Q] {P : Frag Q} (σ : P.Sched)

/-- **A time step after the schedule is empty**: from the time step `k + σ.depth` of the clock
on, the branch operator of a time step of the schedule `σ` started at `k` is `1`. -/
theorem layerOp_eq_one (k : ℕ) (s : P.Loc → F2) {u : ℕ} (hu : k + σ.depth ≤ u) :
    σ.layerOp k s u = 1 :=
  layerProd_eq_one fun l _ => by
    have := σ.time_lt_depth l
    omega

end Frag.Sched

namespace OutCirc.Branches

variable {Out O : Type} [Fintype O] [DecidableEq O] (X : OutCirc Out O)

/-- **The step operators of a branch of a noisy circuit** (Gottesman `arXiv:1310.2984v3`, l.95
and l.111): for faults `F` and the branch `r` of the faulted circuit, with the schedule `σ`
started at the time step `k` of a clock, the step operator at the time step `u` is the ideal
operator of the time step `u` of `σ` at the record of `r` plus the flip of the faults, followed,
at the time step `d`, by the Pauli operator of the final error. -/
noncomputable def ofCircStep (σ : X.circ.frag.Sched) (k d : ℕ)
    (F : X.circ.Loc → Symp X.circ.Q F2) (r : (ofCirc X).J) :
    ℕ → Matrix (X.circ.Q → F2) (X.circ.Q → F2) ℂ :=
  finalAt d (Pauli.toMatrix (X.circ.frag.flat.cumErr (X.circ.frag.stepFault F) (Fin.last _)))
    (σ.layerOp k ((ofCirc X).record F r + X.circ.frag.flip F))

omit [Fintype O] [DecidableEq O] in
/-- After the time step `d`, past the end `k + σ.depth` of the schedule, the step operator of a
branch of a noisy circuit is `1`. -/
theorem ofCircStep_eq_one (σ : X.circ.frag.Sched) {k d : ℕ} (hkd : k + σ.depth ≤ d + 1)
    (F : X.circ.Loc → Symp X.circ.Q F2) (r : (ofCirc X).J) {u : ℕ} (hu : d < u) :
    ofCircStep X σ k d F r u = 1 := by
  rw [ofCircStep, finalAt_of_lt _ _ hu]
  exact σ.layerOp_eq_one k _ (by omega)

omit [Fintype O] [DecidableEq O] in
/-- **The operator of a branch of a noisy circuit is one product of step operators** (Gottesman
`arXiv:1310.2984v3`, l.95 and l.111): for a schedule `σ` started at the time step `k` of a clock,
a time step `d` with `k + σ.depth ≤ d + 1` and `d < n`, the operator of the branch `r` of the
faulted circuit is the product of the step operators `ofCircStep` of the time steps
`0, 1, …, n - 1`, the first rightmost: the final error acts at the time step `d`. -/
theorem op_ofCirc_eq_prod_ofCircStep (σ : X.circ.frag.Sched) {k d n : ℕ}
    (hkd : k + σ.depth ≤ d + 1) (hd : d < n) (F : X.circ.Loc → Symp X.circ.Q F2)
    (r : (ofCirc X).J) :
    (ofCirc X).op F r = ((List.range n).map (ofCircStep X σ k d F r)).reverse.prod := by
  rw [op_ofCirc_eq_prod_layerOp X F r σ k (n := n) (by omega)]
  exact mul_prod_range_eq_prod_finalAt _ _ (fun u hu => σ.layerOp_eq_one k _ (by omega)) hd

end OutCirc.Branches

section Slot

variable {Out O S : Type} [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S]
  (X' : OutCirc Out (O ⊕ S)) (fr : (X'.circ.Loc → F2) → Symp (O ⊕ S) F2) (A : SlotCode S)

/-- **The step operators of a branch of the slot construction on a noisy head** (Gottesman
`arXiv:1310.2984v3`, l.95, l.111 and l.573): for faults `F` of the slot construction and the
branch `(p, τ)`, with the schedule `σ` of the head `X'` started at the time step `k` of a clock,
the step operator at the time step `u` is the ideal operator of the time step `u` of `σ` at the
record of `p` plus the flip of the head faults, placed on the qubits of the construction, followed
at the time step `d` by the slot measurement operator (`slotOp`: the Pauli operator of the faults
at the slot measurements, then the projector of the outcomes `τ`) times the Pauli operator of the
final error of the head. -/
noncomputable def slotStep (σ : X'.circ.frag.Sched) (k d : ℕ)
    (F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2)
    (p : Fin X'.circ.frag.flat.numMeas → F2) (τ : S → F2) :
    ℕ → Matrix ((slotTail X').circ.Q → F2) ((slotTail X').circ.Q → F2) ℂ :=
  finalAt d
    (ManyBody.placeAlong (X := fun _ => F2) Function.Embedding.inl
      (slotOp X' fr A F (X'.circ.frag.locRecord p) τ *
        Pauli.toMatrix (X'.circ.frag.flat.cumErr (X'.circ.frag.stepFault (headFaults X' F))
          (Fin.last _))))
    fun u => ManyBody.placeAlong (X := fun _ => F2) Function.Embedding.inl
      (σ.layerOp k (X'.circ.frag.locRecord p + X'.circ.frag.flip (headFaults X' F)) u)

omit [Fintype O] [DecidableEq O] in
/-- After the time step `d`, past the end `k + σ.depth` of the schedule of the head, the step
operator of a branch of the slot construction is `1`. -/
theorem slotStep_eq_one (σ : X'.circ.frag.Sched) {k d : ℕ} (hkd : k + σ.depth ≤ d + 1)
    (F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2)
    (p : Fin X'.circ.frag.flat.numMeas → F2) (τ : S → F2) {u : ℕ} (hu : d < u) :
    slotStep X' fr A σ k d F p τ u = 1 := by
  rw [slotStep, finalAt_of_lt _ _ hu, σ.layerOp_eq_one k _ (by omega)]
  exact ManyBody.placeAlong_one _

omit [Fintype O] [DecidableEq O] in
/-- **The operator of a branch of the slot construction is one product of step operators**
(Gottesman `arXiv:1310.2984v3`, l.95, l.111 and l.573): for a schedule `σ` of the head started at
the time step `k` of a clock, a time step `d` with `k + σ.depth ≤ d + 1` and `d < n`, the operator
of the branch `(p, τ)` of `slotBranches` on the branches of the noisy head is the product of the
step operators `slotStep` of the time steps `0, 1, …, n - 1`, the first rightmost: the slot
measurement and the final error of the head act at the time step `d`. -/
theorem op_slotBranches_ofCirc_eq_prod_slotStep (σ : X'.circ.frag.Sched) {k d n : ℕ}
    (hkd : k + σ.depth ≤ d + 1) (hd : d < n)
    (F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2)
    (p : Fin X'.circ.frag.flat.numMeas → F2) (τ : S → F2) :
    (slotBranches X' fr A (OutCirc.Branches.ofCirc X')).op F (p, τ) =
      ((List.range n).map (slotStep X' fr A σ k d F p τ)).reverse.prod := by
  rw [op_slotBranches_ofCirc_eq_prod_layerOp X' fr A F p τ σ k (n := n) (by omega),
    ← Matrix.mul_assoc, ManyBody.placeAlong_mul, CSSInput.placeAlong_prod_range]
  refine mul_prod_range_eq_prod_finalAt _ _ (fun u hu => ?_) hd
  rw [σ.layerOp_eq_one k _ (by omega)]
  exact ManyBody.placeAlong_one _

end Slot

section Tower

open Steane

variable {Q S : Type} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
  (C : CSSCode Q) (q : cssLogPiv C) (A : SlotCode S) (n : ℕ)

/-- **The step operators of a branch of the slot tower** (Gottesman `arXiv:1310.2984v3`, l.95,
l.111 and l.573): for faults `F'` of the slot tower and a branch `j` of `slotRawBranches`, the
step operators `slotStep` of the branch of the slot construction at the faults absorbed into
their owners, for the schedule `towerSched` of the Steane head started at the time step `k` of a
clock, with the slot measurement at the time step `d`. -/
noncomputable def slotRawStep (k d : ℕ)
    (F' : (slotMagicPT C q A n).out.circ.Loc → Symp (slotMagicPT C q A n).out.circ.Q F2)
    (j : (slotRawBranches C q A n).J) :
    ℕ → Matrix ((slotMagicPT C q A n).out.circ.Q → F2)
      ((slotMagicPT C q A n).out.circ.Q → F2) ℂ :=
  slotStep _ (towerFr (slotPrep C q A) n) A (towerSched (slotPrep C q A) n) k d
    ((slotCorePT C q A n).out.circ.frag.absorb (slotWait C q A n) (slotSched C q A n).own F')
    j.1 j.2

/-- After the time step `d`, past the end of the Steane head started at `k`, the step operator of
a branch of the slot tower is `1`. -/
theorem slotRawStep_eq_one {k d : ℕ} (hkd : k + (towerSched (slotPrep C q A) n).depth ≤ d + 1)
    (F' : (slotMagicPT C q A n).out.circ.Loc → Symp (slotMagicPT C q A n).out.circ.Q F2)
    (j : (slotRawBranches C q A n).J) {u : ℕ} (hu : d < u) :
    slotRawStep C q A n k d F' j u = 1 :=
  slotStep_eq_one _ _ A _ hkd _ _ _ hu

/-- **The operator of a branch of the slot tower is one product of step operators** (Gottesman
`arXiv:1310.2984v3`, l.95, l.111 and l.573): with the Steane head on its schedule `towerSched`
started at the time step `k` of a clock, a time step `d` with `k + depth ≤ d + 1` for the depth
of the head and `d < N`, the operator of every branch of the slot tower is the product of the
step operators `slotRawStep` of the time steps `0, 1, …, N - 1`, the first rightmost. -/
theorem op_slotRawBranches_eq_prod_slotRawStep {k d N : ℕ}
    (hkd : k + (towerSched (slotPrep C q A) n).depth ≤ d + 1) (hd : d < N)
    (F' : (slotMagicPT C q A n).out.circ.Loc → Symp (slotMagicPT C q A n).out.circ.Q F2)
    (j : (slotRawBranches C q A n).J) :
    (slotRawBranches C q A n).op F' j =
      ((List.range N).map (slotRawStep C q A n k d F' j)).reverse.prod :=
  op_slotBranches_ofCirc_eq_prod_slotStep _ _ A _ hkd hd _ j.1 j.2

end Tower

end FTQCLean.Tower
