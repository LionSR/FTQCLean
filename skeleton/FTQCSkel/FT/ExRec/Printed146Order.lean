/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Theorem 14.6 as printed, with one environment shared by every location: a counterexample

Gottesman's Theorem 14.6 (Level Reduction, eq. (14.42)) asserts that adversarial stochastic
noise on `FT(C)` with rates `p_M` is equivalent to adversarial stochastic noise on `C` whose
rate at a location `L` is at most the sum, over the minimal malignant sets `S` of the
(untruncated) extended rectangle of `L`, of the products of the `p_M`, `M ∈ S`. Definition 14.1
lets all faulty locations, those of error corrections included, interact with one persistent
environment.

**Book erratum:** with one environment shared by every location the statement is false. Two
consecutive extended rectangles share an error correction. Faults in that error correction alone
can make *both* locations of `C` necessarily faulty, at a probability that is the product of the
rates of one malignant set, while (14.42) bounds the probability that both are faulty by the
product of two such sums. The proof of the book pays for the two locations with disjoint sets of
faults by truncating the earlier extended rectangle (Procedure 14.1) and then replaces the later
one alone; with a shared environment the faults of the shared error correction cannot be moved
to the later time step (`Env146.readout_local_ne_ftState`), so the earlier location is faulty as
well.

## The circuit and the run (`t = 1`)

`C` has four logical qubits `b`, `c`, `d`, `a`: the state `(|00⟩ + |11⟩)/√2` on `b`, `d`, the
state `|0⟩` on `c` and on `a`; at step `s` waits `u` (on `b`), `w` (on `c`) and waits on `a`,
`d`; at step `s + 1` the gate `v = CNOT (b → a)` and a wait `x` on `c`; then all four are read
out. Fault path of `FT(C)` (a distance-3 code): with probability `p ^ 2` the five faults

* `β₁`, `β₂` in the error correction of `b` between the steps (rate `p` each): the first leaves
  one physical error on `b`, the two together copy the logical bit of `b` to the environment;
* `ω` in the gadget of `w` and `γ` in the error correction of `c` between the steps, after `β₂`
  (rate `1` each): the logical bit of `c` is flipped if the bit held by the environment is set;
* `β'` in the error correction of `a` between the steps (rate `1`): one physical error on `a`;
  the transversal gate of `v` adds the error of `b`, and the next error correction of `a`
  decodes the two errors to a logical flip;

and no fault otherwise. The rates of (14.42): `p ^ 2` at `u` (its faults are `β₁`, `β₂`), at
most `p ^ 2 + 2 * p` at `v` (`β₁`, `β₂`, `β'`), at most `1` at `w`, and `0` at every other
location (at most one fault; a single fault is benign). The outcome distribution of the run is
`Printed146.ftDist p`: with probability `p ^ 2` the readout is `b = c = d`, `a ≠ b`
(`Printed146.readout_ftState` is the decoded run).

## The theorem

`Printed146.not_reduced_noise`: no adversarial stochastic noise on `C` with these rates has the
outcome distribution `ftDist p` when `p ^ 2 + 2 * p < 1 / 2`. A realization in which `u` is not
faulty leaves `c` and `d` independent (`IsRun.sum_readout_d`); one in which `v` is not faulty
reads `a = b` (`IsRun.readout_eq_zero`); and both are faulty with probability at most
`p ^ 2 * (p ^ 2 + 2 * p) < p ^ 2 / 2`.

## What is and is not derived

The model is the decoded shadow of the run, as in `Env146Order`; the facts on the code and the
gadgets are stated here and in the design note, not derived from a stabilizer code. They need
an error correction in which two faults read a logical operator into the environment while
every single fault is corrected. A distance-3 code has no such faults in its usual error
corrections (two faulty locations see no logical operator), so the error correction of the run
is one made for the purpose: after its syndrome measurement and correction, if the syndrome was
not trivial, it copies a logical `Z` and then a logical `X` to ancillas and back (qubit by
qubit to three ancillas, their parity to one of them, and the reverse). A single fault leaves at
most one physical error and no logical one when the syndrome was trivial before it, so the
properties of a fault-tolerant error correction for `t = 1` hold; `β₁` is a faulty syndrome
measurement (a wrong correction, which stays on `b`), `β₂` and `γ` are faults on the parity
ancilla. The gate of `v` is the transversal gate. With transversal gates and the usual error
corrections of a distance-3 code no counterexample is known.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 14.1, Procedure 14.1, Lemma 14.5, Theorem 14.6, eq. (14.42).
-/

open Finset Matrix
open scoped ComplexOrder

namespace Printed146

variable {R : Type} [Fintype R] [DecidableEq R]

/-- The basis of the logical qubits `b`, `c`, `d`, `a` and the environment `R`. -/
abbrev Reg (R : Type) : Type := Fin 2 × Fin 2 × Fin 2 × Fin 2 × R

/-- The state after the operation with Kraus operators `K`. -/
def evolve {ι n : Type} [Fintype ι] [Fintype n] (K : ι → Matrix n n ℂ) (σ : Matrix n n ℂ) :
    Matrix n n ℂ :=
  ∑ i, K i * σ * (K i)ᴴ

/-- The operation with Kraus operators `K` is trace preserving. -/
def IsTP {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n] (K : ι → Matrix n n ℂ) : Prop :=
  ∑ i, (K i)ᴴ * K i = 1

/-- An operator on `b`, `c` and the environment, acting on the whole register. -/
def onBCE (M : Matrix (Fin 2 × Fin 2 × R) (Fin 2 × Fin 2 × R) ℂ) : Matrix (Reg R) (Reg R) ℂ :=
  fun x y => if x.2.2.1 = y.2.2.1 ∧ x.2.2.2.1 = y.2.2.2.1 then
    M (x.1, x.2.1, x.2.2.2.2) (y.1, y.2.1, y.2.2.2.2) else 0

/-- An operator on `b`, `a` and the environment, acting on the whole register. -/
def onBAE (M : Matrix (Fin 2 × Fin 2 × R) (Fin 2 × Fin 2 × R) ℂ) : Matrix (Reg R) (Reg R) ℂ :=
  fun x y => if x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1 then
    M (x.1, x.2.2.2.1, x.2.2.2.2) (y.1, y.2.2.2.1, y.2.2.2.2) else 0

/-- An operator on `c` and the environment as an operator on `b`, `c` and the environment: the
location on `b` is not faulty (it is a wait). -/
def offB (W : Matrix (Fin 2 × R) (Fin 2 × R) ℂ) :
    Matrix (Fin 2 × Fin 2 × R) (Fin 2 × Fin 2 × R) ℂ :=
  fun x y => if x.1 = y.1 then W x.2 y.2 else 0

/-- The ideal gate of `v` on `b`, `a` and the environment: `a` receives `a + b`. -/
def cnot : Matrix (Fin 2 × Fin 2 × R) (Fin 2 × Fin 2 × R) ℂ :=
  fun x y => if x = (y.1, y.2.1 + y.1, y.2.2) then 1 else 0

/-- The initial state: `(|00⟩ + |11⟩)/√2` on `b`, `d`, the state `|0⟩` on `c` and on `a`, the
state `ε` of the environment. -/
noncomputable def init (ε : Matrix R R ℂ) : Matrix (Reg R) (Reg R) ℂ :=
  fun x y => (if x.1 = x.2.2.1 ∧ y.1 = y.2.2.1 then (1 / 2 : ℂ) else 0) *
    (if x.2.1 = 0 ∧ y.2.1 = 0 then 1 else 0) *
    (if x.2.2.2.1 = 0 ∧ y.2.2.2.1 = 0 then 1 else 0) * ε x.2.2.2.2 y.2.2.2.2

/-- The outcome distribution of the readout of `b`, `c`, `d`, `a` in the computational basis. -/
def readout (σ : Matrix (Reg R) (Reg R) ℂ) (o : Fin 2 × Fin 2 × Fin 2 × Fin 2) : ℝ :=
  ∑ e, (σ (o.1, o.2.1, o.2.2.1, o.2.2.2, e) (o.1, o.2.1, o.2.2.1, o.2.2.2, e)).re

/-- The state of `C` before the readout: the operation `S` at step `s` on `b`, `c` and the
environment (the locations `u`, `w`), then the operation `V` at step `s + 1` on `b`, `a` and
the environment (the location `v`). -/
noncomputable def run {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : ι → Matrix (Fin 2 × Fin 2 × R) (Fin 2 × Fin 2 × R) ℂ)
    (V : κ → Matrix (Fin 2 × Fin 2 × R) (Fin 2 × Fin 2 × R) ℂ) (ε : Matrix R R ℂ) :
    Matrix (Reg R) (Reg R) ℂ :=
  evolve (fun k => onBAE (V k)) (evolve (fun i => onBCE (S i)) (init ε))

/-- **The realizations of `C` in the sense of Definition 14.1** whose faulty locations are among
`u` (if `uf`), `w` and `v` (if `vf`): the state `ρ` is reached from some state of the
environment by a trace-preserving operation on `b`, `c` and the environment at step `s`, which
does not act on `b` when `u` is not faulty, and a trace-preserving operation on `b`, `a` and
the environment at step `s + 1`, which is the gate when `v` is not faulty. The faulty locations
of one time step act jointly; a mixture of such realizations with the same faulty locations is
one of them (the environment holds the choice). -/
def IsRun (uf vf : Bool) (ρ : Matrix (Reg R) (Reg R) ℂ) : Prop :=
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ)
    (S : ι → Matrix (Fin 2 × Fin 2 × R) (Fin 2 × Fin 2 × R) ℂ)
    (V : κ → Matrix (Fin 2 × Fin 2 × R) (Fin 2 × Fin 2 × R) ℂ) (ε : Matrix R R ℂ),
    ε.PosSemidef ∧ ε.trace = 1 ∧ IsTP S ∧ IsTP V ∧
      (uf = false → ∃ W : ι → Matrix (Fin 2 × R) (Fin 2 × R) ℂ, ∀ i, S i = offB (W i)) ∧
      (vf = false → ∀ k, V k = cnot) ∧ ρ = run S V ε

/-- **The outcome distribution of the run of `FT(C)`**: with probability `1 - p ^ 2` that of
`C` (`b = d` uniform, `c = 0`, `a = b`), with probability `p ^ 2` the readout `b = c = d`,
`a ≠ b`. -/
noncomputable def ftDist (p : ℝ) (o : Fin 2 × Fin 2 × Fin 2 × Fin 2) : ℝ :=
  (1 - p ^ 2) * (if o.1 = o.2.2.1 ∧ o.2.1 = 0 ∧ o.2.2.2 = o.1 then 1 / 2 else 0) +
    p ^ 2 * (if o.1 = o.2.1 ∧ o.2.1 = o.2.2.1 ∧ o.2.2.2 = o.1 + 1 then 1 / 2 else 0)

-- SKEL unit=g14.p6_order size=M route=(c, d) marginal independent of d; TP on b, a, e keeps it
/-- **If `u` is not faulty, `c` and `d` are independent**: the total weights of the outcomes
with a given `c` and `d = 0`, and with the same `c` and `d = 1`, agree. -/
theorem IsRun.sum_readout_d {vf : Bool} {ρ : Matrix (Reg R) (Reg R) ℂ} (h : IsRun false vf ρ)
    (c : Fin 2) :
    ∑ b, ∑ a, readout ρ (b, c, 0, a) = ∑ b, ∑ a, readout ρ (b, c, 1, a) := by
  sorry

-- SKEL unit=g14.p6_order size=M route=a-indices are 0 after step s; the gate sends a to a + b
/-- **If `v` is not faulty, the readout has `a = b`.** -/
theorem IsRun.readout_eq_zero {uf : Bool} {ρ : Matrix (Reg R) (Reg R) ℂ} (h : IsRun uf false ρ)
    {b a : Fin 2} (hab : a ≠ b) (c d : Fin 2) : readout ρ (b, c, d, a) = 0 := by
  sorry

-- SKEL unit=g14.p6_order size=M route=init PSD, evolve keeps PSD, PSD diagonal is nonnegative
/-- The outcome weights of a realization are nonnegative. -/
theorem IsRun.readout_nonneg {uf vf : Bool} {ρ : Matrix (Reg R) (Reg R) ℂ} (h : IsRun uf vf ρ)
    (o : Fin 2 × Fin 2 × Fin 2 × Fin 2) : 0 ≤ readout ρ o := by
  sorry

-- SKEL unit=g14.p6_order size=M route=sum = re (trace ρ); lifted families TP; trace init = trace ε
/-- The outcome weights of a realization sum to `1`. -/
theorem IsRun.sum_readout {uf vf : Bool} {ρ : Matrix (Reg R) (Reg R) ℂ} (h : IsRun uf vf ρ) :
    ∑ o, readout ρ o = 1 := by
  sorry

/-- An outcome weight of a realization is at most `1`. -/
theorem IsRun.readout_le_one {uf vf : Bool} {ρ : Matrix (Reg R) (Reg R) ℂ} (h : IsRun uf vf ρ)
    (o : Fin 2 × Fin 2 × Fin 2 × Fin 2) : readout ρ o ≤ 1 := by
  rw [← h.sum_readout]
  exact single_le_sum (fun i _ => h.readout_nonneg i) (mem_univ o)

/-- **Theorem 14.6 as printed fails with one environment shared by every location**
(Gottesman, Definition 14.1, Theorem 14.6, eq. (14.42)). No adversarial stochastic noise on `C`
with the rates of (14.42) for the run of the module docstring has its outcome distribution
`ftDist p`: for weights `q` of the fault paths of `C` (whether `u`, whether `v` is faulty; `w`
has rate at most `1` and every other location rate `0`), with both `u` and `v` faulty with
probability at most `p ^ 2 * (p ^ 2 + 2 * p)`, and any realizations `ρ` with these faulty
locations, each with its own environment, the mixture is not `ftDist p`. -/
theorem not_reduced_noise {R : Bool × Bool → Type} [∀ Ψ, Fintype (R Ψ)]
    [∀ Ψ, DecidableEq (R Ψ)] {p : ℝ} (hp0 : 0 < p) (hp : p ^ 2 + 2 * p < 1 / 2)
    (q : Bool × Bool → ℝ) (hq : ∀ Ψ, 0 ≤ q Ψ) (hq2 : q (true, true) ≤ p ^ 2 * (p ^ 2 + 2 * p))
    (ρ : ∀ Ψ, Matrix (Reg (R Ψ)) (Reg (R Ψ)) ℂ) (hρ : ∀ Ψ, IsRun Ψ.1 Ψ.2 (ρ Ψ)) :
    (fun o => ∑ Ψ, q Ψ * readout (ρ Ψ) o) ≠ ftDist p := by
  intro h
  have hnn : ∀ Ψ o, 0 ≤ q Ψ * readout (ρ Ψ) o := fun Ψ o =>
    mul_nonneg (hq Ψ) ((hρ Ψ).readout_nonneg o)
  have key : ∀ vf b a, q (false, vf) * readout (ρ (false, vf)) (b, 1, 1, a) = 0 := by
    intro vf b a
    have h0 : ∀ b a, q (false, vf) * readout (ρ (false, vf)) (b, 1, 0, a) = 0 := by
      intro b a
      have h1 := congrFun h (b, 1, 0, a)
      have h2 : ftDist p (b, 1, 0, a) = 0 := by simp [ftDist]
      rw [h2] at h1
      exact (sum_eq_zero_iff_of_nonneg fun Ψ _ => hnn Ψ _).1 h1 _ (mem_univ _)
    have hs : ∑ b, ∑ a, q (false, vf) * readout (ρ (false, vf)) (b, 1, 1, a) = 0 := by
      simp_rw [← mul_sum]
      rw [← (hρ (false, vf)).sum_readout_d 1]
      simp_rw [mul_sum]
      exact sum_eq_zero fun b _ => sum_eq_zero fun a _ => h0 b a
    have hs' := (sum_eq_zero_iff_of_nonneg fun b _ => sum_nonneg fun a _ => hnn _ _).1 hs b
      (mem_univ _)
    exact (sum_eq_zero_iff_of_nonneg fun a _ => hnn _ _).1 hs' a (mem_univ _)
  have h1 := congrFun h (1, 1, 1, 0)
  have h2 : ftDist p (1, 1, 1, 0) = p ^ 2 / 2 := by simp [ftDist]; ring
  have h3 : readout (ρ (true, false)) (1, 1, 1, 0) = 0 :=
    (hρ (true, false)).readout_eq_zero (by decide) 1 1
  have h4 := (hρ (true, true)).readout_le_one (1, 1, 1, 0)
  have h5 := (hρ (true, true)).readout_nonneg (1, 1, 1, 0)
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, key, h3, h2] at h1
  nlinarith [hq (true, true), mul_pos hp0 hp0]

/-! ### The decoded run of `FT(C)` -/

/-- The state after the operation permuting the basis by the involution `f`. -/
def relabel (f : Reg (Fin 2) → Reg (Fin 2)) (σ : Matrix (Reg (Fin 2)) (Reg (Fin 2)) ℂ) :
    Matrix (Reg (Fin 2)) (Reg (Fin 2)) ℂ :=
  fun x y => σ (f x) (f y)

/-- The faults `β₁`, `β₂` in the error correction of `b`: the logical bit of `b` is added to
the bit of the adversary. -/
def leak (x : Reg (Fin 2)) : Reg (Fin 2) :=
  (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2 + x.1)

/-- The faults `ω`, `γ` on `c`: the logical bit of `c` is flipped if the bit of the adversary is
set. -/
def trigger (x : Reg (Fin 2)) : Reg (Fin 2) :=
  (x.1, x.2.1 + x.2.2.2.2, x.2.2.1, x.2.2.2.1, x.2.2.2.2)

/-- The gate of `v`: `a` receives `a + b`. -/
def gate (x : Reg (Fin 2)) : Reg (Fin 2) :=
  (x.1, x.2.1, x.2.2.1, x.2.2.2.1 + x.1, x.2.2.2.2)

/-- The error left on `b` by `β₁` and the fault `β'` on `a`, decoded after the gate: the logical
bit of `a` is flipped. -/
def flipA (x : Reg (Fin 2)) : Reg (Fin 2) :=
  (x.1, x.2.1, x.2.2.1, x.2.2.2.1 + 1, x.2.2.2.2)

/-- The initial state of the bit of the adversary. -/
def env0 : Matrix (Fin 2) (Fin 2) ℂ :=
  fun x y => if x = 0 ∧ y = 0 then 1 else 0

/-- **The decoded state of the faulty run of `FT(C)`**, in the order of time: the leak in the
error correction of `b`, the flip of `c` in its error correction, the gate, the flip of `a`. -/
noncomputable def ftState : Matrix (Reg (Fin 2)) (Reg (Fin 2)) ℂ :=
  relabel flipA (relabel gate (relabel trigger (relabel leak (init env0))))

/-- The state of the fault-free run. -/
noncomputable def idealState : Matrix (Reg (Fin 2)) (Reg (Fin 2)) ℂ :=
  relabel gate (init env0)

/-- **The faulty run of `FT(C)` reads out `b = c = d` and `a ≠ b`**, each value of `b` with
probability `1 / 2`. -/
theorem readout_ftState (o : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    readout ftState o =
      if o.1 = o.2.1 ∧ o.2.1 = o.2.2.1 ∧ o.2.2.2 = o.1 + 1 then 1 / 2 else 0 := by
  obtain ⟨b, c, d, a⟩ := o
  simp only [readout, ftState, relabel, Fin.sum_univ_two]
  fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases a <;>
    simp [init, env0, flipA, gate, trigger, leak]

/-- The fault-free run reads out `b = d`, `c = 0` and `a = b`. -/
theorem readout_idealState (o : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    readout idealState o = if o.1 = o.2.2.1 ∧ o.2.1 = 0 ∧ o.2.2.2 = o.1 then 1 / 2 else 0 := by
  obtain ⟨b, c, d, a⟩ := o
  simp only [readout, idealState, relabel, Fin.sum_univ_two]
  fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases a <;>
    simp [init, env0, gate]

/-- The outcome distribution of the noise on `FT(C)`: the faulty run with probability `p ^ 2`,
the fault-free run otherwise. -/
theorem ftDist_eq (p : ℝ) (o : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    ftDist p o = (1 - p ^ 2) * readout idealState o + p ^ 2 * readout ftState o := by
  rw [readout_idealState, readout_ftState, ftDist]

end Printed146
