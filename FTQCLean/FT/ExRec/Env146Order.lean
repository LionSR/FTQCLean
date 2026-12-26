/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Lemma 14.5 with one shared environment: the order of two block-local faults

Gottesman's Definition 14.1 lets the faulty locations of a circuit interact with one persistent
environment, and Lemma 14.5 replaces every bad extended rectangle of `FT(C)` by a noisy location
of `C` acting on the decoded block, its syndrome and that environment (Section 14.4.3). The
replacement is made location by location in the order of `C`. In `FT(C)` the pieces assigned to
the locations by Procedure 14.1 are not ordered in time like the locations of `C`: in the layer
of error corrections between the time steps `s` and `s + 1`, the error correction of a block
`c` belongs to the piece of the location of step `s` (when the next location on `c` is good),
while the error correction of a block `b` belongs to the piece of the location of step `s + 1`
(when that location is bad). If both error corrections have faults coupled to the shared
environment, the first can run after the second, and the two do not commute.

This file proves that the reordering is impossible in general. Three logical qubits `b`, `c`,
`d` start in the state `(|00⟩ + |11⟩)/√2` on `b`, `d` and `|0⟩` on `c`; an environment is
attached.

* `Env146.cdMarg_actB`, `Env146.BellLike.actC`, `Env146.cdMarg_local`: after any operations on
  `c` and the environment followed by any trace-preserving operations on `b` and the environment
  (the order of `C`, the location on `c` being earlier), the readouts of `c` and `d` are
  independent.
* `Env146.readout_ftState`: three block-local operations in the order of `FT(C)` (first `b`
  with the environment, then `c` with the environment) give the readout `b = c = d`.
* `Env146.readout_local_ne_ftState` (**the counterexample**): no block-local noisy locations in
  the order of `C`, with any environment, reproduce the outcome distribution; in particular not
  the noisy locations of Section 14.4.3 (`Env146.readout_bookState_ne_ftState`).

## The run of `FT(C)` behind the three operations

`C` has the blocks `b`, `c`, `d`, wait locations `u` (on `b`) and `w` (on `c`) at step `s`, and
`v` (on `b`) and `x` (on `c`) at step `s + 1`; the code corrects `t = 1` error (distance 3).
Decoded, a block is a logical bit and a syndrome; the environment of the three operations is a
*damage* bit of `c` (part of its syndrome: one physical error is present) and one bit of the
adversary. The faults:

* one fault in the gadget of `w`: a physical error on `c` (`Env146.damage`);
* three faults on the support of a logical `Z` in the first time step of the error correction
  of `b` between the steps: the logical bit of `b` is copied to the adversary
  (`Env146.leak`);
* one fault at the beginning of the error correction of `c` between the steps, after the
  previous ones: a second physical error on `c` if the adversary's bit is set. Two errors are
  decoded to a logical flip (`Env146.trigger`); on an undamaged block the fault does nothing to
  the logical bit (`Env146.trigger_undamaged`), as a single fault must.

Procedure 14.1 (`Env146.Proc`, `Env146.Proc.bad_iff`): `v` is bad (three faults in its leading
error correction), `x` is good (one fault), so `w` is not truncated and is bad (two faults),
and `u` is truncated and good. Every good extended rectangle is correct. Lemma 14.5 asserts
that the output is that of `C` with noisy locations at `w` (step `s`, on `c`) and `v` (step
`s + 1`, on `b`), which `Env146.readout_local_ne_ftState` excludes.

## What the argument of the book needs

The error corrections of different blocks in one layer must commute: their faults must not
communicate through the environment. This holds when the faults of an error correction act on
its block and on an environment private to the block, the faults of the gadgets being free to
share one environment (`HilbertMB.BlockCode.mbSimEnv_simReal_out`, `HilbertMB.MBSim` on the
layout `HilbertMB.Layout.withEnv`), and with one environment per block
(`HilbertMB.MBSim.Realization.simReal_out`). The same run is reproduced by faults of `C` at
`x` and `v`, which act at the same time step, so it does not refute the rates of
Theorem 14.6, only its proof: with one shared environment the faulty locations of `C` cannot be
the bad extended rectangles of Procedure 14.1.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 14.1, Sections 14.4.2 and 14.4.3, Procedure 14.1, Lemma 14.5,
Theorem 14.6.
-/

open Finset Matrix

namespace Env146

variable {R : Type} [Fintype R]

/-- The basis of the three logical qubits `b`, `c`, `d` and the environment `R`. -/
abbrev Reg (R : Type) : Type := Fin 2 × Fin 2 × Fin 2 × R

/-- The operation with Kraus operators `W i` on the qubit `c` and the environment, acting on a
state of the whole register (conjugation by `W i ⊗ 1`, written entrywise). -/
def actC {ι : Type} [Fintype ι] (W : ι → Matrix (Fin 2 × R) (Fin 2 × R) ℂ)
    (σ : Matrix (Reg R) (Reg R) ℂ) : Matrix (Reg R) (Reg R) ℂ :=
  fun x y => ∑ i, ∑ p, ∑ q, W i (x.2.1, x.2.2.2) p *
    σ (x.1, p.1, x.2.2.1, p.2) (y.1, q.1, y.2.2.1, q.2) * star (W i (y.2.1, y.2.2.2) q)

/-- The operation with Kraus operators `V i` on the qubit `b` and the environment, acting on a
state of the whole register (conjugation by `V i ⊗ 1`, written entrywise). -/
def actB {ι : Type} [Fintype ι] (V : ι → Matrix (Fin 2 × R) (Fin 2 × R) ℂ)
    (σ : Matrix (Reg R) (Reg R) ℂ) : Matrix (Reg R) (Reg R) ℂ :=
  fun x y => ∑ i, ∑ p, ∑ q, V i (x.1, x.2.2.2) p *
    σ (p.1, x.2.1, x.2.2.1, p.2) (q.1, y.2.1, y.2.2.1, q.2) * star (V i (y.1, y.2.2.2) q)

/-- The joint weight of the values `c`, `d` of the qubits `c` and `d` (the other registers are
traced out). -/
def cdMarg (σ : Matrix (Reg R) (Reg R) ℂ) (c d : Fin 2) : ℂ :=
  ∑ b, ∑ e, σ (b, c, d, e) (b, c, d, e)

/-- The outcome distribution of the readout of the three qubits in the computational basis. -/
def readout (σ : Matrix (Reg R) (Reg R) ℂ) (o : Fin 2 × Fin 2 × Fin 2) : ℝ :=
  ∑ e, (σ (o.1, o.2.1, o.2.2, e) (o.1, o.2.1, o.2.2, e)).re

/-- The joint weight of `c`, `d` is the sum of the outcome probabilities over `b`. -/
theorem re_cdMarg (σ : Matrix (Reg R) (Reg R) ℂ) (c d : Fin 2) :
    (cdMarg σ c d).re = ∑ b, readout σ (b, c, d) := by
  simp [cdMarg, readout]

/-- The initial state: `(|00⟩ + |11⟩)/√2` on `b`, `d`, the state `|0⟩` on `c` and the state `ε`
of the environment. -/
noncomputable def init (ε : Matrix R R ℂ) : Matrix (Reg R) (Reg R) ℂ :=
  fun x y => (if x.1 = x.2.2.1 ∧ y.1 = y.2.2.1 then (1 / 2 : ℂ) else 0) *
    (if x.2.1 = 0 ∧ y.2.1 = 0 then 1 else 0) * ε x.2.2.2 y.2.2.2

/-- The part of a state seen by the qubit `c` and the environment does not depend on the value
of `d`. -/
def BellLike (σ : Matrix (Reg R) (Reg R) ℂ) : Prop :=
  ∀ c c' e e', ∑ b, σ (b, c, 0, e) (b, c', 0, e') = ∑ b, σ (b, c, 1, e) (b, c', 1, e')

omit [Fintype R] in
/-- The initial state is independent of `d` as seen by `c` and the environment. -/
theorem bellLike_init (ε : Matrix R R ℂ) : BellLike (init ε) := by
  intro c c' e e'
  simp [init]

/-- An operation on `c` and the environment acts on the part of the state seen by them. -/
theorem sum_actC {ι : Type} [Fintype ι] (W : ι → Matrix (Fin 2 × R) (Fin 2 × R) ℂ)
    (σ : Matrix (Reg R) (Reg R) ℂ) (c c' d : Fin 2) (e e' : R) :
    ∑ b, actC W σ (b, c, d, e) (b, c', d, e') = ∑ i, ∑ p, ∑ q, W i (c, e) p *
      (∑ b, σ (b, p.1, d, p.2) (b, q.1, d, q.2)) * star (W i (c', e') q) := by
  simp only [actC, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]

/-- Operations on `c` and the environment keep the state independent of `d`. -/
theorem BellLike.actC {ι : Type} [Fintype ι] {σ : Matrix (Reg R) (Reg R) ℂ} (h : BellLike σ)
    (W : ι → Matrix (Fin 2 × R) (Fin 2 × R) ℂ) : BellLike (actC W σ) := by
  intro c c' e e'
  rw [sum_actC, sum_actC]
  simp only [h _ _ _ _]

/-- In a state independent of `d` the joint weight of `c`, `d` does not depend on `d`. -/
theorem BellLike.cdMarg {σ : Matrix (Reg R) (Reg R) ℂ} (h : BellLike σ) (c : Fin 2) :
    cdMarg σ c 0 = cdMarg σ c 1 := by
  simp only [Env146.cdMarg]
  rw [sum_comm, sum_comm (f := fun b e => σ (b, c, 1, e) (b, c, 1, e))]
  exact sum_congr rfl fun e _ => h c c e e

/-- **A trace-preserving operation on `b` and the environment does not change the joint weights
of `c` and `d`.** -/
theorem cdMarg_actB [DecidableEq R] {ι : Type} [Fintype ι]
    (V : ι → Matrix (Fin 2 × R) (Fin 2 × R) ℂ) (hV : ∑ i, (V i)ᴴ * V i = 1)
    (σ : Matrix (Reg R) (Reg R) ℂ) (c d : Fin 2) : cdMarg (actB V σ) c d = cdMarg σ c d := by
  have key : ∀ p q, ∑ a, ∑ i, star (V i a q) * V i a p = if q = p then 1 else 0 := by
    intro p q
    have h := congrFun (congrFun hV q) p
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h
    rw [sum_comm]
    exact h
  have e1 : cdMarg (actB V σ) c d = ∑ a : Fin 2 × R, ∑ i, ∑ p, ∑ q,
      V i a p * σ (p.1, c, d, p.2) (q.1, c, d, q.2) * star (V i a q) :=
    (Fintype.sum_prod_type' (fun b e => actB V σ (b, c, d, e) (b, c, d, e))).symm
  have e2 : cdMarg σ c d = ∑ p : Fin 2 × R, σ (p.1, c, d, p.2) (p.1, c, d, p.2) :=
    (Fintype.sum_prod_type' (fun b e => σ (b, c, d, e) (b, c, d, e))).symm
  rw [e1, e2]
  calc ∑ a : Fin 2 × R, ∑ i, ∑ p, ∑ q,
        V i a p * σ (p.1, c, d, p.2) (q.1, c, d, q.2) * star (V i a q)
      = ∑ p : Fin 2 × R, ∑ q : Fin 2 × R, σ (p.1, c, d, p.2) (q.1, c, d, q.2) *
          ∑ a, ∑ i, star (V i a q) * V i a p := by
        simp only [mul_sum]
        rw [sum_comm]
        simp_rw [sum_comm (s := (univ : Finset ι))]
        rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun q _ => ?_
        refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
        ring
    _ = ∑ p : Fin 2 × R, σ (p.1, c, d, p.2) (p.1, c, d, p.2) := by
        simp_rw [key]
        simp

/-- **Block-local faults in the order of `C` leave `c` and `d` independent.** After any
operation on `c` and the environment followed by a trace-preserving operation on `b` and the
environment, the joint weight of `c`, `d` does not depend on `d`. -/
theorem cdMarg_local [DecidableEq R] {ι κ : Type} [Fintype ι] [Fintype κ]
    {σ : Matrix (Reg R) (Reg R) ℂ} (h : BellLike σ)
    (W : ι → Matrix (Fin 2 × R) (Fin 2 × R) ℂ) (V : κ → Matrix (Fin 2 × R) (Fin 2 × R) ℂ)
    (hV : ∑ i, (V i)ᴴ * V i = 1) (c : Fin 2) :
    cdMarg (actB V (actC W σ)) c 0 = cdMarg (actB V (actC W σ)) c 1 := by
  rw [cdMarg_actB V hV, cdMarg_actB V hV]
  exact (h.actC W).cdMarg c

/-- **No block-local faults in the order of `C` give perfectly correlated `c` and `d`**: the
total weights of the outcomes with `c = 0`, `d = 0` and with `c = 0`, `d = 1` agree. -/
theorem sum_readout_local [DecidableEq R] {ι κ : Type} [Fintype ι] [Fintype κ]
    {σ : Matrix (Reg R) (Reg R) ℂ} (h : BellLike σ)
    (W : ι → Matrix (Fin 2 × R) (Fin 2 × R) ℂ) (V : κ → Matrix (Fin 2 × R) (Fin 2 × R) ℂ)
    (hV : ∑ i, (V i)ᴴ * V i = 1) (c : Fin 2) :
    ∑ b, readout (actB V (actC W σ)) (b, c, 0) = ∑ b, readout (actB V (actC W σ)) (b, c, 1) := by
  rw [← re_cdMarg, ← re_cdMarg, cdMarg_local h W V hV]

/-! ### Operations permuting the basis -/

/-- The operation with the single Kraus operator permuting the basis by `f`. -/
def permOp {α : Type} [DecidableEq α] (f : α → α) : Unit → Matrix α α ℂ :=
  fun _ a p => if a = f p then 1 else 0

/-- The operation permuting the basis by an involution is trace preserving. -/
theorem permOp_isTP {α : Type} [Fintype α] [DecidableEq α] {f : α → α}
    (hf : Function.Involutive f) : ∑ i, (permOp f i)ᴴ * permOp f i = 1 := by
  ext q p
  simp [permOp, Matrix.mul_apply, Matrix.one_apply, hf.injective.eq_iff,
    eq_comm (a := p) (b := q)]

/-- A permutation of the basis of `c` and the environment permutes the entries of the state. -/
theorem actC_permOp [DecidableEq R] {f : Fin 2 × R → Fin 2 × R} (hf : Function.Involutive f)
    (σ : Matrix (Reg R) (Reg R) ℂ) (x y : Reg R) :
    actC (permOp f) σ x y =
      σ (x.1, (f (x.2.1, x.2.2.2)).1, x.2.2.1, (f (x.2.1, x.2.2.2)).2)
        (y.1, (f (y.2.1, y.2.2.2)).1, y.2.2.1, (f (y.2.1, y.2.2.2)).2) := by
  have h : ∀ a p, a = f p ↔ p = f a := fun a p => by rw [eq_comm, hf.eq_iff]
  simp [actC, permOp, h, apply_ite]

/-- A permutation of the basis of `b` and the environment permutes the entries of the state. -/
theorem actB_permOp [DecidableEq R] {f : Fin 2 × R → Fin 2 × R} (hf : Function.Involutive f)
    (σ : Matrix (Reg R) (Reg R) ℂ) (x y : Reg R) :
    actB (permOp f) σ x y =
      σ ((f (x.1, x.2.2.2)).1, x.2.1, x.2.2.1, (f (x.1, x.2.2.2)).2)
        ((f (y.1, y.2.2.2)).1, y.2.1, y.2.2.1, (f (y.1, y.2.2.2)).2) := by
  have h : ∀ a p, a = f p ↔ p = f a := fun a p => by rw [eq_comm, hf.eq_iff]
  simp [actB, permOp, h, apply_ite]

/-! ### The run of `FT(C)` -/

/-- The faults in the error correction of `b`: the logical bit of `b` is added to the bit of the
adversary. The environment is the damage bit of `c` and the bit of the adversary. -/
def leak (a : Fin 2 × Fin 2 × Fin 2) : Fin 2 × Fin 2 × Fin 2 :=
  (a.1, a.2.1, a.2.2 + a.1)

/-- The fault in the gadget on `c`: one physical error, recorded in the damage bit. -/
def damage (a : Fin 2 × Fin 2 × Fin 2) : Fin 2 × Fin 2 × Fin 2 :=
  (a.1, a.2.1 + 1, a.2.2)

/-- The fault in the error correction of `c`: a second physical error if the bit of the
adversary is set; on a damaged block the logical bit is flipped. -/
def trigger (a : Fin 2 × Fin 2 × Fin 2) : Fin 2 × Fin 2 × Fin 2 :=
  (a.1 + a.2.1 * a.2.2, a.2.1, a.2.2)

/-- `leak` is an involution. -/
theorem leak_involutive : Function.Involutive leak := by
  intro a
  revert a
  decide

/-- `damage` is an involution. -/
theorem damage_involutive : Function.Involutive damage := by
  intro a
  revert a
  decide

/-- `trigger` is an involution. -/
theorem trigger_involutive : Function.Involutive trigger := by
  intro a
  revert a
  decide

/-- On an undamaged block the single fault of the error correction of `c` does not change the
logical bit, whatever the adversary holds. -/
theorem trigger_undamaged (c e : Fin 2) : trigger (c, 0, e) = (c, 0, e) := by
  revert c e
  decide

/-- The initial state of the environment: no damage, the bit of the adversary `0`. -/
def env0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun x y => if x = 0 ∧ y = 0 then 1 else 0

/-- **The state of the run of `FT(C)`**, in the order of time: the fault of the gadget on `c`,
the faults of the error correction of `b`, the fault of the error correction of `c`. -/
noncomputable def ftState : Matrix (Reg (Fin 2 × Fin 2)) (Reg (Fin 2 × Fin 2)) ℂ :=
  actC (permOp trigger) (actB (permOp leak) (actC (permOp damage) (init env0)))

/-- **The state asserted by Lemma 14.5**, in the order of `C`: the noisy location on `c` (the
piece of Procedure 14.1 with the gadget and the error correction of `c`), then the noisy
location on `b`. -/
noncomputable def bookState : Matrix (Reg (Fin 2 × Fin 2)) (Reg (Fin 2 × Fin 2)) ℂ :=
  actB (permOp leak) (actC (permOp trigger) (actC (permOp damage) (init env0)))

/-- **The run of `FT(C)` reads out `b = c = d`**, each value with probability `1 / 2`. -/
theorem readout_ftState (o : Fin 2 × Fin 2 × Fin 2) :
    readout ftState o = if o.1 = o.2.1 ∧ o.2.1 = o.2.2 then 1 / 2 else 0 := by
  obtain ⟨b, c, d⟩ := o
  simp only [readout, ftState, actC_permOp trigger_involutive, actB_permOp leak_involutive,
    actC_permOp damage_involutive, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [init, env0, trigger, leak, damage]

/-- **Lemma 14.5 fails with one shared environment** (Gottesman, Definition 14.1, Lemma 14.5).
The outcome distribution of the run `ftState` of `FT(C)` is not that of any circuit in the order
of `C`: operations on `c` and an environment `R` (the earlier noisy location and the actions of
the good locations on the environment), then trace-preserving operations on `b` and the
environment (the later noisy location), for any environment `R` and any state `σ` independent of
`d`, for instance `init ε`. Longer sequences of operations compose by `BellLike.actC` and
`cdMarg_actB`. -/
theorem readout_local_ne_ftState [DecidableEq R] {ι κ : Type} [Fintype ι] [Fintype κ]
    {σ : Matrix (Reg R) (Reg R) ℂ} (h : BellLike σ)
    (W : ι → Matrix (Fin 2 × R) (Fin 2 × R) ℂ) (V : κ → Matrix (Fin 2 × R) (Fin 2 × R) ℂ)
    (hV : ∑ i, (V i)ᴴ * V i = 1) : readout (actB V (actC W σ)) ≠ readout ftState := by
  intro hr
  have h0 := sum_readout_local h W V hV 0
  rw [hr] at h0
  norm_num [readout_ftState, Fin.sum_univ_two] at h0

/-- The noisy locations of Section 14.4.3 in the order of `C` do not reproduce the run. -/
theorem readout_bookState_ne_ftState : readout bookState ≠ readout ftState :=
  readout_local_ne_ftState ((bellLike_init env0).actC _) _ _ (permOp_isTP leak_involutive)

/-! ### Procedure 14.1 on the run -/

namespace Proc

/-- The blocks of the circuit. -/
inductive Blk
  | b | c | d
  deriving DecidableEq

/-- The number of faults in the gadget of the location of step `s` on each block. -/
def gadFaults : Blk → ℕ
  | .c => 1
  | _ => 0

/-- The number of faults in the error correction of each block between the steps `s` and
`s + 1`. The other gadgets of the circuit have no fault. -/
def ecFaults : Blk → ℕ
  | .b => 3
  | .c => 1
  | .d => 0

/-- The extended rectangle of step `s + 1` on a block is bad for `t = 1`: its faults are those
of its leading error correction. -/
def Bad₂ (β : Blk) : Prop :=
  1 < ecFaults β

instance : DecidablePred Bad₂ := fun _ => Nat.decLt _ _

/-- The extended rectangle of step `s` on a block is bad for `t = 1`: it is truncated when the
next one is bad (Procedure 14.1), and its trailing error correction counts otherwise. -/
def Bad₁ (β : Blk) : Prop :=
  1 < gadFaults β + if Bad₂ β then 0 else ecFaults β

instance : DecidablePred Bad₁ := fun _ => Nat.decLt _ _

/-- **Procedure 14.1 on the run**: the bad extended rectangles are that of `v` (step `s + 1`,
block `b`) and that of `w` (step `s`, block `c`). -/
theorem bad_iff (β : Blk) : (Bad₂ β ↔ β = .b) ∧ (Bad₁ β ↔ β = .c) := by
  cases β <;> decide

end Proc

end Env146
