/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Kronecker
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
ancilla. The gate of `v` is the transversal gate. For transversal gates and the usual Steane error
correction a counterexample is in `FTQCLean.FT.ExRec.SharedEnvironment.Usual146Order`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 14.1, Procedure 14.1, Lemma 14.5, Theorem 14.6, eq. (14.42).
-/

open Finset Matrix
open scoped ComplexOrder Kronecker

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

/-! ### The operations of a realization -/

/-- The reordering `(b, c, d, a, e) ↦ ((d, a), (b, c, e))` of the basis of the register. -/
def bceEquiv : Reg R ≃ (Fin 2 × Fin 2) × (Fin 2 × Fin 2 × R) where
  toFun x := ((x.2.2.1, x.2.2.2.1), (x.1, x.2.1, x.2.2.2.2))
  invFun y := (y.2.1, y.2.2.1, y.1.1, y.1.2, y.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The reordering `(b, c, d, a, e) ↦ ((c, d), (b, a, e))` of the basis of the register. -/
def baeEquiv : Reg R ≃ (Fin 2 × Fin 2) × (Fin 2 × Fin 2 × R) where
  toFun x := ((x.2.1, x.2.2.1), (x.1, x.2.2.2.1, x.2.2.2.2))
  invFun y := (y.2.1, y.1.1, y.1.2, y.2.2.1, y.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype R] [DecidableEq R] in
/-- An operator on `b`, `c` and the environment is the identity of `d`, `a` tensored with it. -/
theorem onBCE_eq (M : Matrix (Fin 2 × Fin 2 × R) (Fin 2 × Fin 2 × R) ℂ) :
    onBCE M =
      ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ⊗ₖ M).submatrix bceEquiv bceEquiv := by
  ext x y
  simp [onBCE, bceEquiv, Matrix.one_apply, Prod.ext_iff]

omit [Fintype R] [DecidableEq R] in
/-- An operator on `b`, `a` and the environment is the identity of `c`, `d` tensored with it. -/
theorem onBAE_eq (M : Matrix (Fin 2 × Fin 2 × R) (Fin 2 × Fin 2 × R) ℂ) :
    onBAE M =
      ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ⊗ₖ M).submatrix baeEquiv baeEquiv := by
  ext x y
  simp [onBAE, baeEquiv, Matrix.one_apply, Prod.ext_iff]

/-- A trace-preserving operation tensored with the identity of a finite factor, in any order of
the basis, is trace preserving. -/
theorem IsTP.kronecker_submatrix {ι m p n : Type} [Fintype ι] [Finite m] [Fintype p]
    [Fintype n] [DecidableEq m] [DecidableEq p] [DecidableEq n] {K : ι → Matrix p p ℂ}
    (hK : IsTP K) (e : n ≃ m × p) :
    IsTP (fun i => ((1 : Matrix m m ℂ) ⊗ₖ K i).submatrix e e) := by
  have := Fintype.ofFinite m
  have h : ∀ i, (((1 : Matrix m m ℂ) ⊗ₖ K i).submatrix e e)ᴴ *
      ((1 : Matrix m m ℂ) ⊗ₖ K i).submatrix e e =
      ((1 : Matrix m m ℂ) ⊗ₖ ((K i)ᴴ * K i)).submatrix e e := fun i => by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul]
  unfold IsTP
  simp_rw [h]
  calc ∑ i, ((1 : Matrix m m ℂ) ⊗ₖ ((K i)ᴴ * K i)).submatrix e e
      = ((1 : Matrix m m ℂ) ⊗ₖ ∑ i, (K i)ᴴ * K i).submatrix e e := by
        ext x y
        simp [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]
    _ = 1 := by rw [hK, one_kronecker_one, submatrix_one_equiv]

/-- A trace-preserving operation on `b`, `c` and the environment is trace preserving on the
register. -/
theorem IsTP.onBCE {ι : Type} [Fintype ι]
    {S : ι → Matrix (Fin 2 × Fin 2 × R) (Fin 2 × Fin 2 × R) ℂ} (hS : IsTP S) :
    IsTP (fun i => onBCE (S i)) := by
  simp_rw [onBCE_eq]
  exact hS.kronecker_submatrix bceEquiv

/-- A trace-preserving operation on `b`, `a` and the environment is trace preserving on the
register. -/
theorem IsTP.onBAE {ι : Type} [Fintype ι]
    {S : ι → Matrix (Fin 2 × Fin 2 × R) (Fin 2 × Fin 2 × R) ℂ} (hS : IsTP S) :
    IsTP (fun i => onBAE (S i)) := by
  simp_rw [onBAE_eq]
  exact hS.kronecker_submatrix baeEquiv

/-- A trace-preserving operation whose Kraus operators commute with `P` keeps the trace of the
product of the state with `P`. -/
theorem IsTP.trace_mul_evolve {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
    {K : ι → Matrix n n ℂ} (hK : IsTP K) {P : Matrix n n ℂ} (hP : ∀ i, Commute P (K i))
    (σ : Matrix n n ℂ) : (P * evolve K σ).trace = (P * σ).trace := by
  unfold evolve
  rw [Finset.mul_sum, trace_sum]
  calc ∑ i, (P * (K i * σ * (K i)ᴴ)).trace = ∑ i, ((K i)ᴴ * K i * (P * σ)).trace := by
        refine sum_congr rfl fun i _ => ?_
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (hP i).eq, trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = (P * σ).trace := by rw [← trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

/-- A trace-preserving operation keeps the trace. -/
theorem IsTP.trace_evolve {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
    {K : ι → Matrix n n ℂ} (hK : IsTP K) (σ : Matrix n n ℂ) :
    (evolve K σ).trace = σ.trace := by
  simpa using hK.trace_mul_evolve (fun i => Commute.one_left (K i)) σ

/-- An operation sends positive semidefinite matrices to positive semidefinite matrices. -/
theorem posSemidef_evolve {ι n : Type} [Fintype ι] [Fintype n] {σ : Matrix n n ℂ}
    (hσ : σ.PosSemidef) (K : ι → Matrix n n ℂ) : (evolve K σ).PosSemidef :=
  posSemidef_sum _ fun i _ => hσ.mul_mul_conjTranspose_same (K i)

/-- An operation whose Kraus operators are invariant under a relabelling `f` of the basis keeps
the states invariant under `f` invariant. -/
theorem evolve_submatrix {ι n : Type} [Fintype ι] [Fintype n] (f : n ≃ n)
    {K : ι → Matrix n n ℂ} (hK : ∀ i, (K i).submatrix f f = K i) {σ : Matrix n n ℂ}
    (hσ : σ.submatrix f f = σ) : (evolve K σ).submatrix f f = evolve K σ := by
  have h : ∀ i, (K i * σ * (K i)ᴴ).submatrix f f = K i * σ * (K i)ᴴ := fun i => by
    rw [← submatrix_mul_equiv _ _ _ f, ← submatrix_mul_equiv _ _ _ f, ← conjTranspose_submatrix,
      hK, hσ]
  ext x y
  simp only [evolve, submatrix_apply, Matrix.sum_apply]
  exact sum_congr rfl fun i _ => congrFun (congrFun (h i) x) y

/-! ### The initial state -/

/-- The map `|e⟩ ↦ |b = d = 0, c = 0, a = 0, e⟩ + |b = d = 1, c = 0, a = 0, e⟩` from the
environment to the register; the initial state is half of its conjugation of `ε`. -/
def initMap : Matrix (Reg R) R ℂ :=
  fun x e => if x.1 = x.2.2.1 ∧ x.2.1 = 0 ∧ x.2.2.2.1 = 0 then (1 : Matrix R R ℂ) x.2.2.2.2 e
    else 0

omit [Fintype R] [DecidableEq R] in
/-- The entries of the initial state: half the entry of `ε` between two basis states with
`b = d`, `c = 0`, `a = 0`, and `0` otherwise. -/
theorem init_apply (ε : Matrix R R ℂ) (x y : Reg R) :
    init ε x y = if (x.1 = x.2.2.1 ∧ x.2.1 = 0 ∧ x.2.2.2.1 = 0) ∧
      (y.1 = y.2.2.1 ∧ y.2.1 = 0 ∧ y.2.2.2.1 = 0) then (1 / 2 : ℂ) * ε x.2.2.2.2 y.2.2.2.2
      else 0 := by
  simp only [init]
  split_ifs <;> simp_all

/-- The initial state is half the conjugation of the state of the environment by `initMap`. -/
theorem init_eq (ε : Matrix R R ℂ) : init ε = (1 / 2 : ℂ) • (initMap * ε * initMapᴴ) := by
  ext x y
  rw [init_apply]
  by_cases hx : x.1 = x.2.2.1 ∧ x.2.1 = 0 ∧ x.2.2.2.1 = 0 <;>
    by_cases hy : y.1 = y.2.2.1 ∧ y.2.1 = 0 ∧ y.2.2.2.1 = 0 <;>
    simp [initMap, Matrix.mul_apply, hx, hy, Matrix.one_apply]

omit [Fintype R] [DecidableEq R] in
/-- The initial state is positive semidefinite when the state of the environment is. -/
theorem posSemidef_init [Finite R] {ε : Matrix R R ℂ} (hε : ε.PosSemidef) :
    (init ε).PosSemidef := by
  classical
  have := Fintype.ofFinite R
  rw [init_eq]
  exact (hε.mul_mul_conjTranspose_same _).smul (by rw [Complex.nonneg_iff]; norm_num)

omit [DecidableEq R] in
/-- The initial state has the trace of the state of the environment. -/
theorem trace_init (ε : Matrix R R ℂ) : (init ε).trace = ε.trace := by
  simp [Matrix.trace, init, Fintype.sum_prod_type, ← Finset.mul_sum]

omit [DecidableEq R] in
/-- After an operation on `b`, `c` and the environment the state is supported on `a = 0`: its
rows with `a = 1` vanish. -/
theorem evolve_onBCE_init_apply {ι : Type} [Fintype ι]
    (S : ι → Matrix (Fin 2 × Fin 2 × R) (Fin 2 × Fin 2 × R) ℂ) (ε : Matrix R R ℂ)
    {x : Reg R} (hx : x.2.2.2.1 ≠ 0) (y : Reg R) :
    evolve (fun i => onBCE (S i)) (init ε) x y = 0 := by
  simp only [evolve, Matrix.sum_apply, Matrix.mul_apply]
  refine sum_eq_zero fun i _ => sum_eq_zero fun q _ => ?_
  rw [sum_eq_zero fun p _ => ?_, zero_mul]
  by_cases h : x.2.2.2.1 = p.2.2.2.1
  · simp [init, ← h, hx]
  · simp [onBCE, h]

/-! ### The symmetry exchanging the values of `b` and `d` -/

/-- The relabelling of the basis adding `1` to both `b` and `d`. -/
def flipBD : Reg R ≃ Reg R where
  toFun x := (x.1 + 1, x.2.1, x.2.2.1 + 1, x.2.2.2)
  invFun x := (x.1 + 1, x.2.1, x.2.2.1 + 1, x.2.2.2)
  left_inv x := by simp [add_assoc]
  right_inv x := by simp [add_assoc]

omit [Fintype R] [DecidableEq R] in
/-- The initial state is invariant under flipping both `b` and `d`. -/
theorem init_submatrix_flipBD (ε : Matrix R R ℂ) : (init ε).submatrix flipBD flipBD = init ε := by
  ext x y
  simp [init, flipBD]

omit [Fintype R] [DecidableEq R] in
/-- An operator on `c` and the environment is invariant under flipping both `b` and `d`. -/
theorem onBCE_offB_submatrix_flipBD (W : Matrix (Fin 2 × R) (Fin 2 × R) ℂ) :
    (onBCE (offB W)).submatrix flipBD flipBD = onBCE (offB W) := by
  ext x y
  simp [onBCE, offB, flipBD]

omit [DecidableEq R] in
/-- In a state invariant under flipping both `b` and `d`, the weight of `(b, c, 0, a)` is that
of `(b + 1, c, 1, a)`. -/
theorem readout_flipBD {σ : Matrix (Reg R) (Reg R) ℂ} (hσ : σ.submatrix flipBD flipBD = σ)
    (b c a : Fin 2) : readout σ (b, c, 0, a) = readout σ (b + 1, c, 1, a) :=
  sum_congr rfl fun e _ =>
    congrArg Complex.re (congrFun (congrFun hσ (b, c, 0, a, e)) (b, c, 0, a, e)).symm

/-! ### Readout -/

omit [DecidableEq R] in
/-- The outcome weights sum to the real part of the trace. -/
theorem sum_readout_eq (σ : Matrix (Reg R) (Reg R) ℂ) : ∑ o, readout σ o = σ.trace.re := by
  simp [readout, Matrix.trace, Fintype.sum_prod_type, Complex.re_sum]

/-- The projection onto the values `c`, `d` of the qubits `c` and `d`. -/
def projCD (c d : Fin 2) : Matrix (Reg R) (Reg R) ℂ :=
  diagonal fun x => if x.2.1 = c ∧ x.2.2.1 = d then 1 else 0

/-- The projection onto values of `c`, `d` commutes with the operators on `b`, `a` and the
environment. -/
theorem commute_projCD_onBAE (c d : Fin 2)
    (M : Matrix (Fin 2 × Fin 2 × R) (Fin 2 × Fin 2 × R) ℂ) :
    Commute (projCD c d) (onBAE M) := by
  change projCD c d * onBAE M = onBAE M * projCD c d
  ext x y
  simp only [projCD, diagonal_mul, mul_diagonal, onBAE]
  split_ifs <;> simp_all

/-- The total weight of the outcomes with given `c`, `d` is the real part of the trace of the
state projected onto these values. -/
theorem sum_readout_eq_trace_projCD (σ : Matrix (Reg R) (Reg R) ℂ) (c d : Fin 2) :
    ∑ b, ∑ a, readout σ (b, c, d, a) = (projCD c d * σ).trace.re := by
  fin_cases c <;> fin_cases d <;>
    simp [projCD, readout, Matrix.trace, diagonal_mul, Fintype.sum_prod_type, Complex.re_sum]

/-- **If `u` is not faulty, `c` and `d` are independent**: the total weights of the outcomes
with a given `c` and `d = 0`, and with the same `c` and `d = 1`, agree. -/
theorem IsRun.sum_readout_d {vf : Bool} {ρ : Matrix (Reg R) (Reg R) ℂ} (h : IsRun false vf ρ)
    (c : Fin 2) :
    ∑ b, ∑ a, readout ρ (b, c, 0, a) = ∑ b, ∑ a, readout ρ (b, c, 1, a) := by
  obtain ⟨ι, κ, _, _, S, V, ε, -, -, -, hV, hS, -, rfl⟩ := h
  obtain ⟨W, hW⟩ := hS rfl
  have h1 : ∀ d, ∑ b, ∑ a, readout (run S V ε) (b, c, d, a) =
      ∑ b, ∑ a, readout (evolve (fun i => onBCE (S i)) (init ε)) (b, c, d, a) := fun d => by
    rw [sum_readout_eq_trace_projCD, sum_readout_eq_trace_projCD, run,
      hV.onBAE.trace_mul_evolve fun k => commute_projCD_onBAE c d (V k)]
  have hinv := evolve_submatrix flipBD (K := fun i => onBCE (S i))
    (fun i => by simp only [hW, onBCE_offB_submatrix_flipBD]) (init_submatrix_flipBD ε)
  rw [h1, h1]
  generalize evolve (fun i => onBCE (S i)) (init ε) = σ₁ at hinv
  simp only [readout_flipBD hinv]
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun b => rfl

/-- **If `v` is not faulty, the readout has `a = b`.** -/
theorem IsRun.readout_eq_zero {uf : Bool} {ρ : Matrix (Reg R) (Reg R) ℂ} (h : IsRun uf false ρ)
    {b a : Fin 2} (hab : a ≠ b) (c d : Fin 2) : readout ρ (b, c, d, a) = 0 := by
  obtain ⟨ι, κ, _, _, S, V, ε, -, -, -, -, -, hV, rfl⟩ := h
  have hσ : ∀ p q : Reg R, p.2.2.2.1 ≠ 0 → evolve (fun i => onBCE (S i)) (init ε) p q = 0 :=
    fun p q hp => evolve_onBCE_init_apply S ε hp q
  refine sum_eq_zero fun e _ => ?_
  rw [run]
  generalize evolve (fun i => onBCE (S i)) (init ε) = σ₁ at hσ
  suffices H : evolve (fun k => onBAE (V k)) σ₁ (b, c, d, a, e) (b, c, d, a, e) = 0 by
    rw [H, Complex.zero_re]
  simp only [evolve, Matrix.sum_apply, Matrix.mul_apply, hV rfl]
  refine sum_eq_zero fun k _ => sum_eq_zero fun q _ => ?_
  rw [sum_eq_zero fun p _ => ?_, zero_mul]
  by_cases hp : p.2.2.2.1 = 0
  · simp only [onBAE, cnot, hp, zero_add, Prod.ext_iff]
    split_ifs with h1 h2
    · exact absurd (h2.2.1.trans h2.1.symm) hab
    · rw [zero_mul]
    · rw [zero_mul]
  · rw [hσ p q hp, mul_zero]

/-- The outcome weights of a realization are nonnegative. -/
theorem IsRun.readout_nonneg {uf vf : Bool} {ρ : Matrix (Reg R) (Reg R) ℂ} (h : IsRun uf vf ρ)
    (o : Fin 2 × Fin 2 × Fin 2 × Fin 2) : 0 ≤ readout ρ o := by
  obtain ⟨ι, κ, _, _, S, V, ε, hε, -, -, -, -, -, rfl⟩ := h
  have hρ := posSemidef_evolve (posSemidef_evolve (posSemidef_init hε) fun i => onBCE (S i))
    fun k => onBAE (V k)
  exact sum_nonneg fun e _ => (Complex.nonneg_iff.1 hρ.diag_nonneg).1

/-- The outcome weights of a realization sum to `1`. -/
theorem IsRun.sum_readout {uf vf : Bool} {ρ : Matrix (Reg R) (Reg R) ℂ} (h : IsRun uf vf ρ) :
    ∑ o, readout ρ o = 1 := by
  obtain ⟨ι, κ, _, _, S, V, ε, -, hε1, hS, hV, -, -, rfl⟩ := h
  rw [sum_readout_eq, run, hV.onBAE.trace_evolve, hS.onBCE.trace_evolve, trace_init, hε1,
    Complex.one_re]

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
