/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Correct
import FTQCLean.FT.ExRec.BadRectangles
import FTQCLean.FT.Gadget.GenericThreshold
import Mathlib.Analysis.Matrix.Order
import QICLean.Channel.KrausMap.KrausFamily

/-!
# Level reduction in Hilbert space, for circuits with arbitrary gates (Clifford and `T`)

The level reductions of `FTQCLean.FT.ExRec.Simulation`, `FTQCLean.FT.ExRec.MultiBlockSimulation`
and `FTQCLean.FT.Tower` are proved in the Pauli-frame model, which cannot represent a `T` gate
acting on a frame. This file proves Gottesman's Lemma 14.5, Theorem 14.2 and Theorem 14.6 in
Hilbert space, for one-block circuits whose locations are arbitrary isometries (in particular
Clifford and `T` gates), with completely positive faults and a persistent environment, and the
corresponding one-level threshold statement and Theorem 10.4 with the higher levels assumed. The
hypothesis is the conclusion of Theorem 14.1 in Hilbert space: good exRecs are correct for the
\*-decoder (Definitions 14.5, 14.6, 14.8).

## The model

* **The circuit `C`** (`HilbertStrip.StripCircuit`): locations `0` (preparation), `1, …, n`
  (gates), `n + 1` (measurement), in time order, on a logical register with basis `L`. The
  location `j` has an ideal action `gate j`, an arbitrary isometry; the preparation acts on the
  input state, and the measurement is followed by the readout in the computational basis and a
  classical function `read`. For one code block carrying the logical qubits `lam`, `L = lam → F2`
  and every gate of a universal circuit on `lam` is allowed.
* **The noisy `C`** (`StripCircuit.Realization`, `StripCircuit.noisy`): a realization confined to
  the fault path `F` is a persistent environment `R` with an initial state and a
  trace-preserving completely positive map (`HilbertStrip.KFam`, a finite family of Kraus
  operators) at each location; outside `F` each Kraus operator is the ideal action times an
  operator on the environment, on `F` the map is arbitrary.
* **`FT(C)`** (`HilbertStrip.StripSim`): a physical system `X` (with the environment of the noise),
  a unitary \*-decoder `dec : X → L × R` (`R`: the syndrome and the environment), a physical initial
  state decoding to the input of `C`, and for the gadget of every location and the EC gadget of
  every link the completely positive maps they can be for a given set of faulty locations. The
  locations of `FT(C)` and the exRecs are those of `StripExRec` (Definitions 14.2, 14.3), and the
  bad locations those of Procedure 14.1 for any criterion `Bad` (`StripExRec.badBy`). The output
  of `FT(C)` is the readout of the decoded final state (for a CSS code with a readout in the
  computational basis: the transversal measurement followed by classical decoding).
* **Correctness of good exRecs** (`StripSim.Correct`, the hypothesis): for every realization and
  every location `j` whose exRec (truncated or not) is good, there is a filter `Pf` on `R` such
  that the leading EC gadget outputs syndromes in the range of `Pf` and the rectangle, in decoded
  coordinates, acts on the inputs filtered by `Pf` as `gate j` times an operator on `R`
  (`HilbertStrip.CorrectOn`, with `CorrectOn D 1 P G K ↔ D K D† ∈ starCorrect P G`). For the
  preparation the input filter also projects the register on the input state.

## Main statements

* `HilbertStrip.StripSim.Realization.simReal`, `StripSim.Realization.simReal_out`
  (**Lemma 14.5**): every realization of `FT(C)` confined to `Φ` has the outcome distribution of
  a realization of `C` confined to the bad locations of `Φ`, whose bad locations are the pieces of
  `FT(C)` assigned to them by Procedure 14.1 in decoded coordinates (Section 14.4.3) and whose
  good locations are ideal (`HilbertStrip.goodFam_spec`: the syndrome operators of a correct
  rectangle, completed by `1 - Pf`, form a trace-preserving map, Corollary 14.4).
* `HilbertStrip.StripSim.Realization.out_eq_ideal` (**Theorem 14.2**): with no bad exRec the output
  is the ideal outcome distribution of `C`.
* `HilbertStrip.StripSim.ftNoisy`, `HilbertStrip.StripSim.levelReduction`: the noisy `FT(C)` and
  the `LevelReduction` to the noisy `C`.
* `HilbertStrip.StripSim.exists_reduced_noise` (**Theorem 14.6**, eq. (14.42)) and
  `HilbertStrip.StripSim.levelReduces_count` (eq. (14.49)): noise of rate `q` on `FT(C)` is
  simulated by noise of rate `A.choose (t + 1) * q ^ (t + 1)` on `C`.
* `HilbertStrip.StripSim.statDist_out_le`: one level of the threshold theorem for circuits with
  arbitrary gates, `statDist ≤ (n + 2) * A.choose (t + 1) * q ^ (t + 1)` (eq. (14.59)).
* `HilbertStrip.StripSim.toleratesRate_tower` (**Theorem 10.4**, with Theorem 14.7): a tower whose
  level `1` is `FT(C)` of a universal circuit `C` and whose higher levels are assumed level
  reductions of the usual shape tolerates every rate below `A.choose (t + 1) ^ (-1 / t)`.
* `HilbertStrip.BareSim.bareSim_correct`, `HilbertStrip.tCircuit_levelReduces`: the hypotheses
  are met by the bare simulation (`t = 0`) of every circuit, in particular of `|0⟩ → T → measure`.

## Restrictions (explicit)

* **One block.** Every location of `C` acts on the whole logical register, so a bad exRec becomes
  a noisy location acting on the whole register, as in the one-block frame model
  (`PauliFrame.LocatedProtocol`). With several blocks and a persistent environment shared by all
  blocks, the decoded actions of different exRecs on the environment happen in the time order of
  `FT(C)`, which need not be the time order of `C` (a cut EC gadget belongs to the next location of
  its block, and runs before unrelated locations of other blocks); the replacement of exRecs by
  locations of `C` then requires commuting environment actions. Lemma 14.5 as stated in the book
  does not address this ordering.
* **Correctness of good exRecs is a hypothesis.** Theorem 14.1 in Hilbert space is proved in
  `FTQCLean.FT.ExRec.Hilbert.Correct` for gadgets realizing frame gadgets (Clifford gates), without
  a persistent environment; the `T` exRec of `FTQCLean.FT.ExRec.Magic` (`tExRec_correct`) is
  correct in the frame model only. A Hilbert-space `T` gadget satisfying `StripSim.Correct` with
  `t ≥ 1` is not constructed here; the non-vacuity witness has `t = 0`.
* **Concatenation.** `FT(C)` is not itself a one-block circuit, so the higher levels of the tower
  are hypotheses (`toleratesRate_tower`), as in `FTQCLean.FT.Gadget.GenericThreshold`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 14.2–14.8, Theorem 14.1, Theorem 14.2 (p. 253), Corollary 14.4,
Section 14.4.3, Procedure 14.1, Lemma 14.5 (p. 266), Theorem 14.6 (p. 267, eq. (14.42)),
eqs. (14.49), (14.50), (14.59), Theorem 14.7 (p. 273) and Theorem 10.4 (p. 173).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

/-! ### Completely positive maps as finite families of Kraus operators -/

/-- A completely positive map on the space with basis `X`, given by a finite family of Kraus
operators — the square case `KrausFamily X X` of `QICLean`'s canonical `KrausFamily`. -/
abbrev KFam (X : Type) := KrausFamily X X

namespace KFam

variable {X Y : Type}

/-- Constructor alias for `KrausFamily.mk`. -/
abbrev mk (Index : Type) [Fintype Index] (op : Index → Matrix X X ℂ) : KFam X :=
  KrausFamily.mk Index op

/-- The index type of a square Kraus family (`KrausFamily.Index`). -/
abbrev idx (F : KFam X) : Type := F.Index

/-- The map is trace preserving: `∑ K† K = 1`. -/
def IsTP [Fintype X] [DecidableEq X] (F : KFam X) : Prop :=
  ∑ k, (F.op k)ᴴ * F.op k = 1

/-- The action of the map on an operator: `ρ ↦ ∑ K ρ K†`. -/
def app [Fintype X] (F : KFam X) (ρ : Matrix X X ℂ) : Matrix X X ℂ :=
  ∑ k, F.op k * ρ * (F.op k)ᴴ

/-- The identity map, with the single Kraus operator `1`. -/
def one [DecidableEq X] : KFam X :=
  ⟨Unit, fun _ => 1⟩

/-- The composition: first `G`, then `F`. -/
def comp [Fintype X] (F G : KFam X) : KFam X :=
  ⟨G.idx × F.idx, fun p => F.op p.2 * G.op p.1⟩

/-- The map conjugated by `D`: Kraus operators `D K D†`. For a unitary `D` (a \*-decoder) this
is the map in decoded coordinates. -/
def conj [Fintype X] (D : Matrix Y X ℂ) (F : KFam X) : KFam Y :=
  ⟨F.idx, fun k => D * F.op k * Dᴴ⟩

@[simp]
theorem one_op [DecidableEq X] (k : Unit) : (one : KFam X).op k = 1 := rfl

@[simp]
theorem comp_op [Fintype X] (F G : KFam X) (p : G.idx × F.idx) :
    (F.comp G).op p = F.op p.2 * G.op p.1 :=
  rfl

@[simp]
theorem conj_op [Fintype X] (D : Matrix Y X ℂ) (F : KFam X) (k : F.idx) :
    (F.conj D).op k = D * F.op k * Dᴴ :=
  rfl

theorem sum_one_idx [DecidableEq X] {M : Type*} [AddCommMonoid M]
    (f : (one : KFam X).idx → M) : ∑ k, f k = f () :=
  Fintype.sum_unique (ι := Unit) f

theorem sum_comp_idx [Fintype X] (F G : KFam X) {M : Type*} [AddCommMonoid M]
    (f : (F.comp G).idx → M) : ∑ p, f p = ∑ g : G.idx, ∑ k : F.idx, f (g, k) :=
  Fintype.sum_prod_type f

section Fin

variable [Fintype X] [DecidableEq X]

theorem app_one (ρ : Matrix X X ℂ) : (one : KFam X).app ρ = ρ := by
  rw [app, sum_one_idx]
  simp

omit [DecidableEq X] in
theorem app_comp (F G : KFam X) (ρ : Matrix X X ℂ) : (F.comp G).app ρ = F.app (G.app ρ) := by
  rw [app, sum_comp_idx]
  simp only [comp_op, app]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [conjTranspose_mul, Matrix.mul_assoc]

omit [DecidableEq X] in
theorem app_add (F : KFam X) (ρ σ : Matrix X X ℂ) : F.app (ρ + σ) = F.app ρ + F.app σ := by
  simp only [app, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem isTP_one : (one : KFam X).IsTP := by
  rw [IsTP, sum_one_idx]
  simp

theorem IsTP.comp {F G : KFam X} (hF : F.IsTP) (hG : G.IsTP) : (F.comp G).IsTP := by
  unfold IsTP at *
  rw [sum_comp_idx]
  simp only [comp_op, conjTranspose_mul]
  calc ∑ x, ∑ y, (G.op x)ᴴ * (F.op y)ᴴ * (F.op y * G.op x)
      = ∑ x, (G.op x)ᴴ * (∑ y, (F.op y)ᴴ * F.op y) * G.op x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Matrix.mul_assoc]
    _ = 1 := by simp only [hF, Matrix.mul_one, hG]

omit [DecidableEq X] in
/-- Conjugating by an isometry `D` (`D† D = 1`) commutes with applying the map. -/
theorem app_conj [Fintype Y] [DecidableEq X] {D : Matrix Y X ℂ} (hD : Dᴴ * D = 1) (F : KFam X)
    (ρ : Matrix X X ℂ) : (F.conj D).app (D * ρ * Dᴴ) = D * F.app ρ * Dᴴ := by
  simp only [app, conj, Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul,
    conjTranspose_conjTranspose]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Dᴴ D, hD, Matrix.one_mul, ← Matrix.mul_assoc Dᴴ D, hD,
    Matrix.one_mul]

/-- The map conjugated by a unitary is trace preserving when the map is. -/
theorem IsTP.conj [Fintype Y] [DecidableEq Y] {D : Matrix Y X ℂ} (hD : Dᴴ * D = 1)
    (hD' : D * Dᴴ = 1) {F : KFam X} (hF : F.IsTP) : (F.conj D).IsTP := by
  unfold IsTP at *
  have h1 : ∀ k, (D * F.op k * Dᴴ)ᴴ * (D * F.op k * Dᴴ) = D * ((F.op k)ᴴ * F.op k) * Dᴴ := by
    intro k
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Dᴴ D, hD, Matrix.one_mul]
  change ∑ k : F.idx, (D * F.op k * Dᴴ)ᴴ * (D * F.op k * Dᴴ) = 1
  simp only [h1]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hF, Matrix.mul_one, hD']

omit [DecidableEq X] in
/-- The map sends positive semidefinite operators to positive semidefinite operators. -/
theorem posSemidef_app (F : KFam X) {ρ : Matrix X X ℂ} (hρ : ρ.PosSemidef) :
    (F.app ρ).PosSemidef :=
  posSemidef_sum _ fun k _ => hρ.mul_mul_conjTranspose_same (F.op k)

/-- A trace-preserving map preserves the trace. -/
theorem trace_app {F : KFam X} (hF : F.IsTP) (ρ : Matrix X X ℂ) :
    (F.app ρ).trace = ρ.trace := by
  unfold app
  rw [trace_sum]
  calc ∑ k, (F.op k * ρ * (F.op k)ᴴ).trace = ∑ k, ((F.op k)ᴴ * F.op k * ρ).trace := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    _ = ((∑ k, (F.op k)ᴴ * F.op k) * ρ).trace := by rw [Matrix.sum_mul, trace_sum]
    _ = ρ.trace := by rw [hF, Matrix.one_mul]

end Fin

/-! #### Chains of maps -/

variable [Fintype X] [DecidableEq X]

/-- The composition of the maps `f a, f (a + 1), …, f (a + m - 1)`, applied in this order. -/
def chain (f : ℕ → KFam X) (a : ℕ) : ℕ → KFam X
  | 0 => one
  | m + 1 => (f (a + m)).comp (chain f a m)

theorem chain_succ (f : ℕ → KFam X) (a m : ℕ) :
    chain f a (m + 1) = (f (a + m)).comp (chain f a m) :=
  rfl

theorem isTP_chain {f : ℕ → KFam X} (hf : ∀ p, (f p).IsTP) (a : ℕ) :
    ∀ m, (chain f a m).IsTP
  | 0 => isTP_one
  | m + 1 => (hf (a + m)).comp (isTP_chain hf a m)

/-- Splitting a chain: the chain of length `m + m'` is the chain of length `m'` starting at
`a + m` after the chain of length `m` starting at `a`. -/
theorem app_chain_add (f : ℕ → KFam X) (a m : ℕ) (ρ : Matrix X X ℂ) :
    ∀ m', (chain f a (m + m')).app ρ = (chain f (a + m) m').app ((chain f a m).app ρ)
  | 0 => by simp [chain, app_one]
  | m' + 1 => by
    rw [← Nat.add_assoc, chain_succ, app_comp, app_chain_add f a m ρ m', chain_succ, app_comp,
      Nat.add_assoc]

end KFam

/-! ### The circuit `C` and its noisy realizations -/

/-- **A one-block circuit with arbitrary gates.** The locations are `0` (the preparation),
`1, …, n` (the gates) and `n + 1` (the measurement), in time order, all acting on the logical
register with basis `L` (for instance `lam → F2` for the logical qubits `lam` of one code block).
Every location `j` has an ideal action `gate j`, an arbitrary isometry: a Clifford gate, the
non-Clifford `T` gate, or any other gate; the preparation acts on the fixed input state `input`,
and the measurement is followed by the readout of the register in the computational basis and
the classical post-processing `read`. -/
structure StripCircuit (n : ℕ) (L Out : Type) [Fintype L] [DecidableEq L] where
  /-- The ideal action of each location. -/
  gate : Fin (n + 2) → Matrix L L ℂ
  /-- Ideal actions are isometries. -/
  gate_isometry : ∀ j, (gate j)ᴴ * gate j = 1
  /-- The input state of the preparation. -/
  input : L → ℂ
  /-- The input state is normalized. -/
  input_norm : star input ⬝ᵥ input = 1
  /-- The classical post-processing of the final readout. -/
  read : L → Out

namespace StripCircuit

variable {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L] (C : StripCircuit n L Out)

/-- The gate of the location `m`, extended by the identity after the last location. -/
def gateN (m : ℕ) : Matrix L L ℂ :=
  if h : m < n + 2 then C.gate ⟨m, h⟩ else 1

/-- The ideal state after the first `m` locations. -/
def idealVec : ℕ → L → ℂ
  | 0 => C.input
  | m + 1 => C.gateN m *ᵥ idealVec m

/-- The outcome distribution of the state `ρ` of the logical register and an environment `R`:
readout of the register in the computational basis, then `read`; the environment is discarded. -/
def readout [DecidableEq Out] {R : Type} [Fintype R] (ρ : Matrix (L × R) (L × R) ℂ) (o : Out) : ℝ :=
  ∑ x with C.read x = o, ∑ e, (ρ (x, e) (x, e)).re

/-- **The ideal outcome distribution** of `C`. -/
def ideal [DecidableEq Out] (o : Out) : ℝ :=
  ∑ x with C.read x = o, Complex.normSq (C.idealVec (n + 2) x)

theorem readout_nonneg [DecidableEq Out] {R : Type} [Fintype R] {ρ : Matrix (L × R) (L × R) ℂ}
    (hρ : ρ.PosSemidef) (o : Out) : 0 ≤ C.readout ρ o :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => (Complex.le_def.mp hρ.diag_nonneg).1

theorem sum_readout [Fintype Out] [DecidableEq Out] {R : Type} [Fintype R]
    (ρ : Matrix (L × R) (L × R) ℂ) :
    ∑ o, C.readout ρ o = ρ.trace.re := by
  unfold readout
  rw [Finset.sum_fiberwise_of_maps_to (g := C.read) (fun _ _ => mem_univ _), trace,
    Complex.re_sum, Fintype.sum_prod_type]
  rfl

include C in
theorem nonempty_of_input : Nonempty L := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := C.input_norm
  simp [dotProduct] at this

/-- **A realization of the noisy circuit `C` confined to the fault path `F`**, with environment
`R` (Definitions 10.2 and 14.1, with a persistent environment). The environment starts in the
state `env`; the location `j` applies the trace-preserving completely positive map `loc j` to the
register and the environment. A location outside `F` is ideal: each of its Kraus operators is the
ideal action on the register times an arbitrary operator on the environment, so that the
environment evolves on its own and does not act on the register. A location of `F` applies an
arbitrary trace-preserving map to the register and the environment. -/
structure Realization (R : Type) [Fintype R] [DecidableEq R] (F : Finset (Fin (n + 2))) where
  /-- The initial state of the environment. -/
  env : Matrix R R ℂ
  env_psd : env.PosSemidef
  env_trace : env.trace = 1
  /-- The map applied at each location. -/
  loc : Fin (n + 2) → KFam (L × R)
  loc_tp : ∀ j, (loc j).IsTP
  /-- Locations outside the fault path act ideally on the register. -/
  loc_ideal : ∀ j ∉ F, ∀ k, ∃ A : Matrix R R ℂ, (loc j).op k = C.gate j ⊗ₖ A

namespace Realization

variable {C} {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}
  (r : C.Realization R F)

/-- The map at the location `m`, extended by the identity after the last location. -/
def locN (m : ℕ) : KFam (L × R) :=
  if h : m < n + 2 then r.loc ⟨m, h⟩ else KFam.one

theorem isTP_locN (m : ℕ) : (r.locN m).IsTP := by
  unfold locN
  split_ifs
  · exact r.loc_tp _
  · exact KFam.isTP_one

/-- The initial state: the input state of the register and the initial state of the
environment. -/
def initState : Matrix (L × R) (L × R) ℂ :=
  vecMulVec C.input (star C.input) ⊗ₖ r.env

/-- The state after the first `m` locations. -/
def state (m : ℕ) : Matrix (L × R) (L × R) ℂ :=
  (KFam.chain r.locN 0 m).app r.initState

/-- **The outcome distribution of the realization.** -/
def out [DecidableEq Out] (o : Out) : ℝ :=
  C.readout (r.state (n + 2)) o

theorem state_succ (m : ℕ) : r.state (m + 1) = (r.locN m).app (r.state m) := by
  rw [state, KFam.chain_succ, KFam.app_comp, zero_add]
  rfl

theorem posSemidef_initState : r.initState.PosSemidef :=
  (posSemidef_vecMulVec_self_star C.input).kronecker r.env_psd

theorem trace_initState : r.initState.trace = 1 := by
  rw [initState, trace_kronecker, r.env_trace, mul_one]
  have h := C.input_norm
  simp only [dotProduct, Pi.star_apply] at h
  simp only [trace, diag_apply, vecMulVec_apply, Pi.star_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

theorem posSemidef_state (m : ℕ) : (r.state m).PosSemidef :=
  KFam.posSemidef_app _ r.posSemidef_initState

theorem trace_state (m : ℕ) : (r.state m).trace = 1 := by
  rw [state, KFam.trace_app (KFam.isTP_chain r.isTP_locN 0 m), r.trace_initState]

theorem isProbDist_out [Fintype Out] [DecidableEq Out] : IsProbDist r.out where
  nonneg o := C.readout_nonneg (r.posSemidef_state _) o
  sum_eq_one := by
    unfold out
    rw [C.sum_readout, r.trace_state, Complex.one_re]

/-- Without faults, the state after `m` locations is the ideal state of the register times a
state of the environment of trace one. -/
theorem state_eq_of_empty (r : C.Realization R ∅) (m : ℕ) :
    ∃ τ : Matrix R R ℂ, τ.trace = 1 ∧
      r.state m = vecMulVec (C.idealVec m) (star (C.idealVec m)) ⊗ₖ τ := by
  have := C.nonempty_of_input
  induction m with
  | zero =>
    refine ⟨r.env, r.env_trace, ?_⟩
    rw [state, KFam.chain, KFam.app_one]
    rfl
  | succ m ih =>
    obtain ⟨τ, hτ, hs⟩ := ih
    rw [r.state_succ, hs]
    by_cases hm : m < n + 2
    · have hloc : r.locN m = r.loc ⟨m, hm⟩ := by simp [locN, hm]
      have hgate : C.gateN m = C.gate ⟨m, hm⟩ := by simp [gateN, hm]
      choose A hA using r.loc_ideal ⟨m, hm⟩ (Finset.notMem_empty _)
      have hTP := r.loc_tp ⟨m, hm⟩
      unfold KFam.IsTP at hTP
      simp only [hA, conjTranspose_kronecker, ← mul_kronecker_mul, C.gate_isometry] at hTP
      rw [← HilbertExRec.kronecker_sum] at hTP
      have hA1 : ∑ k, (A k)ᴴ * A k = 1 :=
        HilbertExRec.eq_of_one_kronecker_eq (L := L) (hTP.trans (one_kronecker_one).symm)
      refine ⟨∑ k, A k * τ * (A k)ᴴ, ?_, ?_⟩
      · rw [trace_sum]
        calc ∑ k, (A k * τ * (A k)ᴴ).trace = ∑ k, ((A k)ᴴ * A k * τ).trace := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
          _ = τ.trace := by rw [← trace_sum, ← Matrix.sum_mul, hA1, Matrix.one_mul]
          _ = 1 := hτ
      · rw [hloc, KFam.app]
        simp only [hA, conjTranspose_kronecker, ← mul_kronecker_mul]
        rw [← HilbertExRec.kronecker_sum, idealVec, hgate, mul_vecMulVec, vecMulVec_mul,
          star_mulVec]
    · have hloc : r.locN m = KFam.one := by simp [locN, hm]
      have hgate : C.gateN m = 1 := by simp [gateN, hm]
      refine ⟨τ, hτ, ?_⟩
      rw [hloc, KFam.app_one, idealVec, hgate, one_mulVec]

/-- **Without faults the realization has the ideal outcome distribution.** -/
theorem out_eq_ideal_of_empty [DecidableEq Out] (r : C.Realization R ∅) : r.out = C.ideal := by
  funext o
  obtain ⟨τ, hτ, hs⟩ := r.state_eq_of_empty (n + 2)
  unfold out readout ideal
  rw [hs]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [kroneckerMap_apply, vecMulVec_apply, Pi.star_apply, Complex.star_def,
    Complex.mul_conj]
  simp only [Complex.re_ofReal_mul]
  rw [← Finset.mul_sum, ← Complex.re_sum]
  have : ∑ e, τ e e = τ.trace := rfl
  rw [this, hτ, Complex.one_re, mul_one]

theorem out_eq_ideal_of_eq_empty [DecidableEq Out] {F : Finset (Fin (n + 2))}
    (r : C.Realization R F) (h : F = ∅) : r.out = C.ideal := by
  subst h
  exact r.out_eq_ideal_of_empty

end Realization

/-- A fault-free realization, with the environment in a pure state and untouched. -/
def trivialRealization (R : Type) [Fintype R] [DecidableEq R] (e₀ : R) :
    C.Realization R ∅ where
  env := vecMulVec (Pi.single e₀ 1) (star (Pi.single e₀ 1))
  env_psd := posSemidef_vecMulVec_self_star _
  env_trace := by
    simp [trace, vecMulVec_apply, Pi.single_apply]
  loc j := ⟨Unit, fun _ => C.gate j ⊗ₖ (1 : Matrix R R ℂ)⟩
  loc_tp j := by
    change ∑ _k : Unit, (C.gate j ⊗ₖ (1 : Matrix R R ℂ))ᴴ * (C.gate j ⊗ₖ 1) = 1
    rw [Fintype.sum_unique, conjTranspose_kronecker, ← mul_kronecker_mul, C.gate_isometry,
      conjTranspose_one, Matrix.one_mul, one_kronecker_one]
  loc_ideal j _ _ := ⟨1, rfl⟩

theorem isProbDist_ideal [Fintype Out] [DecidableEq Out] : IsProbDist C.ideal := by
  have := C.nonempty_of_input
  have h := (C.trivialRealization Unit ()).isProbDist_out
  rwa [Realization.out_eq_ideal_of_empty] at h

/-- **The noisy circuit `C`** with environment `R`, as a `NoisyCircuit`: realizations confined to
a fault path are those of `StripCircuit.Realization`. -/
noncomputable def noisy [Fintype Out] [DecidableEq Out] (R : Type) [Fintype R] [DecidableEq R] :
    NoisyCircuit (Fin (n + 2)) Out where
  Real F := C.Realization R F
  out r := r.out
  ideal := C.ideal
  isProbDist_out r := r.isProbDist_out
  isProbDist_ideal := C.isProbDist_ideal
  out_empty r := r.out_eq_ideal_of_empty

end StripCircuit

/-! ### Linear algebra of filters and correct rectangles -/

section Algebra

variable {L R X : Type}

/-- `Q ⊗ S = Q ⊗ T` forces `S = T` when `Q ≠ 0`. -/
theorem eq_of_kronecker_eq_left {Q : Matrix L L ℂ} (hQ : Q ≠ 0) {S T : Matrix R R ℂ}
    (h : Q ⊗ₖ S = Q ⊗ₖ T) : S = T := by
  obtain ⟨a, b, hab⟩ : ∃ a b, Q a b ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hQ (Matrix.ext hc)
  ext r r'
  have := congrFun (congrFun h (a, r)) (b, r')
  simp only [kroneckerMap_apply] at this
  exact mul_left_cancel₀ hab this

variable [Fintype L] [Fintype R]

omit [Fintype L] in
/-- The map applied at a good location of `C` in the simulation: the ideal gate `G` times the
Kraus operators `A k P` on the syndrome and the environment, completed by `G ⊗ (1 - P)` to a
trace-preserving map. -/
def goodFam [DecidableEq R] (G : Matrix L L ℂ) (P : Matrix R R ℂ) {ι : Type} [Fintype ι]
    (A : ι → Matrix R R ℂ) : KFam (L × R) :=
  ⟨Option ι, fun o => o.elim (G ⊗ₖ (1 - P)) fun k => G ⊗ₖ (A k * P)⟩

omit [Fintype L] in
theorem goodFam_op_ideal [DecidableEq R] (G : Matrix L L ℂ) (P : Matrix R R ℂ) {ι : Type}
    [Fintype ι] (A : ι → Matrix R R ℂ) (o : (goodFam G P A).idx) :
    ∃ B : Matrix R R ℂ, (goodFam G P A).op o = G ⊗ₖ B := by
  rcases o with _ | k
  · exact ⟨1 - P, rfl⟩
  · exact ⟨A k * P, rfl⟩

/-- If `σ` is filtered by the Hermitian `𝒬` on both sides, `Z σ Z† = (Z 𝒬) σ (Z 𝒬)†`. -/
theorem mul_mul_conjTranspose_eq_of_filter {𝒬 σ : Matrix (L × R) (L × R) ℂ}
    (h𝒬 : 𝒬.IsHermitian) (h1 : 𝒬 * σ = σ) (h2 : σ * 𝒬 = σ) (Z : Matrix (L × R) (L × R) ℂ) :
    Z * σ * Zᴴ = (Z * 𝒬) * σ * (Z * 𝒬)ᴴ := by
  calc Z * σ * Zᴴ = Z * (𝒬 * σ * 𝒬) * Zᴴ := by rw [h1, h2]
    _ = (Z * 𝒬) * σ * (Z * 𝒬)ᴴ := by
      rw [conjTranspose_mul, h𝒬.eq]
      simp only [Matrix.mul_assoc]

/-- A map whose Kraus operators all land in the range of the Hermitian `𝒬` produces states
filtered by `𝒬` on both sides. -/
theorem app_filter {𝒬 : Matrix (L × R) (L × R) ℂ} (h𝒬 : 𝒬.IsHermitian)
    {K : KFam (L × R)} (hK : ∀ k, 𝒬 * K.op k = K.op k) (σ : Matrix (L × R) (L × R) ℂ) :
    𝒬 * K.app σ = K.app σ ∧ K.app σ * 𝒬 = K.app σ := by
  constructor
  · simp only [KFam.app, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hK k]
  · simp only [KFam.app, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := congrArg conjTranspose (hK k)
    rw [conjTranspose_mul, h𝒬.eq] at h
    rw [Matrix.mul_assoc, h]

variable [Fintype X]

/-- The Kraus operators of a decoded map pass the filter `1 ⊗ P` (the outputs of a good EC
gadget have a syndrome in the range of `P`). -/
def Passes [DecidableEq L] (D : Matrix (L × R) X ℂ) (P : Matrix R R ℂ) (K : KFam X) : Prop :=
  ∀ k, ((1 : Matrix L L ℂ) ⊗ₖ P) * (D * K.op k) = D * K.op k

/-- **Correctness of a rectangle for \*-decoding on filtered inputs** (Gottesman,
Definitions 14.5, 14.6 and 14.8, operator form, `FTQCLean.FT.Threshold.Reduction.StarCorrect`):
every Kraus operator `K` of the rectangle, in decoded coordinates, acts on the inputs filtered by
`Q ⊗ P` as the ideal gate `G` on the logical register times an operator on the syndrome and the
environment. With `Q = 1` this is `D K D† ∈ starCorrect P G` (`correctOn_one_iff`); the logical
filter `Q` is used for the preparation, whose input is the fixed input state. -/
def CorrectOn (D : Matrix (L × R) X ℂ) (Q : Matrix L L ℂ) (P : Matrix R R ℂ) (G : Matrix L L ℂ)
    (K : KFam X) : Prop :=
  ∀ k, ∃ A : Matrix R R ℂ, D * K.op k * Dᴴ * (Q ⊗ₖ P) = (G * Q) ⊗ₖ A

theorem correctOn_one_iff [DecidableEq L] {D : Matrix (L × R) X ℂ} {P : Matrix R R ℂ}
    {G : Matrix L L ℂ} {K : KFam X} :
    CorrectOn D 1 P G K ↔ ∀ k, D * K.op k * Dᴴ ∈ starCorrect P G := by
  simp only [CorrectOn, mem_starCorrect, Matrix.mul_one]

/-- **The step at a good location** (Gottesman, Theorem 14.2 and Lemma 14.5, the replacement of
a good exRec by the ideal location). Let the rectangle `K` be correct on inputs filtered by
`Q ⊗ P`, with syndrome operators `A k`. Then on every input filtered by `Q ⊗ P` the decoded
rectangle has the same action as `goodFam G P A`, and `goodFam G P A` is trace preserving. -/
theorem goodFam_spec [DecidableEq L] [DecidableEq R] [DecidableEq X] {D : Matrix (L × R) X ℂ}
    (hD : Dᴴ * D = 1) (hD' : D * Dᴴ = 1) {G : Matrix L L ℂ} (hG : Gᴴ * G = 1)
    {Q : Matrix L L ℂ} (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (hQ0 : Q ≠ 0) {P : Matrix R R ℂ}
    (hP : P.IsHermitian) (hPP : P * P = P) {K : KFam X} (hK : K.IsTP)
    {A : K.idx → Matrix R R ℂ} (hA : ∀ k, D * K.op k * Dᴴ * (Q ⊗ₖ P) = (G * Q) ⊗ₖ A k) :
    (goodFam G P A).IsTP ∧ ∀ σ : Matrix (L × R) (L × R) ℂ, (Q ⊗ₖ P) * σ = σ →
      σ * (Q ⊗ₖ P) = σ → (goodFam G P A).app σ = (K.conj D).app σ := by
  have h𝒬 : (Q ⊗ₖ P).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, hQ.eq, hP.eq]
  have h𝒬𝒬 : (Q ⊗ₖ P) * (Q ⊗ₖ P) = Q ⊗ₖ P := by rw [← mul_kronecker_mul, hQQ, hPP]
  -- the decoded rectangle, restricted to the filter, is `G Q ⊗ A k P`
  have hW : ∀ k, D * K.op k * Dᴴ * (Q ⊗ₖ P) = (G * Q) ⊗ₖ (A k * P) := by
    intro k
    rw [← h𝒬𝒬, ← Matrix.mul_assoc, hA k, ← mul_kronecker_mul, Matrix.mul_assoc, hQQ]
  have hS : ∑ k, (A k)ᴴ * A k = P := by
    have hTP : ∑ k, (D * K.op k * Dᴴ)ᴴ * (D * K.op k * Dᴴ) = 1 := KFam.IsTP.conj hD hD' hK
    have h1 : (Q ⊗ₖ P) * (∑ k, (D * K.op k * Dᴴ)ᴴ * (D * K.op k * Dᴴ)) * (Q ⊗ₖ P) =
        Q ⊗ₖ P := by
      rw [hTP, Matrix.mul_one, h𝒬𝒬]
    rw [Matrix.mul_sum, Matrix.sum_mul] at h1
    have h2 : ∀ k, (Q ⊗ₖ P) * ((D * K.op k * Dᴴ)ᴴ * (D * K.op k * Dᴴ)) * (Q ⊗ₖ P) =
        Q ⊗ₖ ((A k)ᴴ * A k) := by
      intro k
      have e : (Q ⊗ₖ P) * ((D * K.op k * Dᴴ)ᴴ * (D * K.op k * Dᴴ)) * (Q ⊗ₖ P) =
          (D * K.op k * Dᴴ * (Q ⊗ₖ P))ᴴ * (D * K.op k * Dᴴ * (Q ⊗ₖ P)) := by
        rw [conjTranspose_mul (D * K.op k * Dᴴ), h𝒬.eq]
        simp only [Matrix.mul_assoc]
      rw [e, hA k, conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_mul, hQ.eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc Gᴴ, hG, Matrix.one_mul, hQQ]
    simp only [h2] at h1
    rw [← HilbertExRec.kronecker_sum] at h1
    exact eq_of_kronecker_eq_left hQ0 h1
  refine ⟨?_, fun σ h1 h2 => ?_⟩
  · unfold KFam.IsTP
    change ∑ o : Option K.idx, (o.elim (G ⊗ₖ (1 - P)) fun k => G ⊗ₖ (A k * P))ᴴ *
        (o.elim (G ⊗ₖ (1 - P)) fun k => G ⊗ₖ (A k * P)) = 1
    rw [Fintype.sum_option]
    simp only [Option.elim, conjTranspose_kronecker, ← mul_kronecker_mul, hG]
    rw [← HilbertExRec.kronecker_sum, ← kronecker_add]
    have hP1 : (1 - P)ᴴ * (1 - P) = 1 - P := by
      rw [conjTranspose_sub, conjTranspose_one, hP.eq, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]
    have hP2 : ∑ k, (A k * P)ᴴ * (A k * P) = P := by
      calc ∑ k, (A k * P)ᴴ * (A k * P) = P * (∑ k, (A k)ᴴ * A k) * P := by
            rw [Matrix.mul_sum, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [conjTranspose_mul, hP.eq]
            simp only [Matrix.mul_assoc]
        _ = P := by rw [hS, hPP, hPP]
    rw [hP1, hP2, sub_add_cancel, one_kronecker_one]
  · have hfil := mul_mul_conjTranspose_eq_of_filter h𝒬 h1 h2
    change ∑ o : Option K.idx, (o.elim (G ⊗ₖ (1 - P)) fun k => G ⊗ₖ (A k * P)) * σ *
        (o.elim (G ⊗ₖ (1 - P)) fun k => G ⊗ₖ (A k * P))ᴴ =
      ∑ k, (D * K.op k * Dᴴ) * σ * (D * K.op k * Dᴴ)ᴴ
    rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [hfil, ← mul_kronecker_mul, Matrix.sub_mul, Matrix.one_mul, hPP, sub_self,
      kronecker_zero, Matrix.zero_mul, Matrix.zero_mul, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hfil, hfil (D * K.op k * Dᴴ), hW k, ← mul_kronecker_mul, Matrix.mul_assoc (A k) P P, hPP]

end Algebra

/-! ### The fault-tolerant simulation `FT(C)` -/

/-- The locations of `FT(C)` (`StripExRec.Site`): the locations `Le` of the EC gadget on each of
the `n + 1` links and the locations `Lg` of the gadget of each location of `C`. -/
abbrev Site (n : ℕ) (Le Lg : Type) : Type :=
  StripExRec.Site n Le Lg Lg fun _ : Fin n => Lg

instance {n : ℕ} {Le Lg : Type} [DecidableEq Le] [DecidableEq Lg] :
    DecidableEq (Site n Le Lg) :=
  inferInstanceAs (DecidableEq ((Fin (n + 1) × Le) ⊕ (Lg ⊕ ((Σ _ : Fin n, Lg) ⊕ Lg))))

instance {n : ℕ} {Le Lg : Type} [Fintype Le] [Fintype Lg] : Fintype (Site n Le Lg) :=
  inferInstanceAs (Fintype ((Fin (n + 1) × Le) ⊕ (Lg ⊕ ((Σ _ : Fin n, Lg) ⊕ Lg))))

/-- The location `a` of the gadget of the location `j` of `C`. -/
def gadSite {n : ℕ} {Le Lg : Type} (j : Fin (n + 2)) (a : Lg) : Site n Le Lg :=
  if j.val = 0 then StripExRec.Site.prep a
  else if h : j.val - 1 < n then StripExRec.Site.gate ⟨j.val - 1, h⟩ a
  else StripExRec.Site.meas a

theorem inExRec_gadSite {n : ℕ} {Le Lg : Type} (j : Fin (n + 2)) (cut : Bool) (a : Lg) :
    StripExRec.inExRec j cut (gadSite (Le := Le) j a) = true := by
  unfold gadSite
  split_ifs with h0 h
  · simpa using h0
  · simp only [StripExRec.inExRec_gate]
    omega
  · simp only [StripExRec.inExRec_meas]
    omega

section Faults

variable {n : ℕ} {Le Lg : Type} [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]

/-- The faulty locations of the EC gadget on the link `k`, for the fault path `Φ`. -/
def ecFaults (Φ : Finset (Site n Le Lg)) (k : Fin (n + 1)) : Finset Le :=
  univ.filter fun a => StripExRec.Site.ec k a ∈ Φ

/-- The faulty locations of the gadget of the location `j`, for the fault path `Φ`. -/
def gadFaults (Φ : Finset (Site n Le Lg)) (j : Fin (n + 2)) : Finset Lg :=
  univ.filter fun a => gadSite j a ∈ Φ

end Faults

/-- **A one-block fault-tolerant simulation in Hilbert space** of the circuit `C`
(Definitions 10.5 and 10.6). The physical system, with the environment of the noise, has the
basis `X`; the \*-decoder `dec` (Section 14.4.2) is a unitary from it to the logical register
`L` times a register `R` holding the syndrome and the environment. The physical initial state
decodes to the input state of `C` times a state `initEnv` of `R`. The EC gadget of each link and
the gadget of each location of `C` are completely positive maps on `X`; which maps they can be
when a given set of their locations is faulty is the datum `admEC`, `admGad` (in a concrete
protocol: the compositions of the ideal maps of the fault-free locations and arbitrary maps at
the faulty ones). -/
structure StripSim {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L]
    (C : StripCircuit n L Out) (R X Le Lg : Type) [Fintype R] [DecidableEq R] [Fintype X]
    [DecidableEq X] where
  /-- The \*-decoder. -/
  dec : Matrix (L × R) X ℂ
  dec_isometry : decᴴ * dec = 1
  dec_unitary : dec * decᴴ = 1
  /-- The physical initial state, with the initial state of the environment. -/
  initState : Matrix X X ℂ
  /-- The decoded initial state of the syndrome and the environment. -/
  initEnv : Matrix R R ℂ
  initEnv_psd : initEnv.PosSemidef
  initEnv_trace : initEnv.trace = 1
  dec_initState : dec * initState * decᴴ = vecMulVec C.input (star C.input) ⊗ₖ initEnv
  /-- The maps the EC gadget on a link can be, given its faulty locations. -/
  admEC : Fin (n + 1) → Finset Le → KFam X → Prop
  /-- The maps the gadget of a location can be, given its faulty locations. -/
  admGad : Fin (n + 2) → Finset Lg → KFam X → Prop
  isTP_of_admEC : ∀ k F K, admEC k F K → K.IsTP
  isTP_of_admGad : ∀ j F K, admGad j F K → K.IsTP

namespace StripSim

variable {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L] {C : StripCircuit n L Out}
  {R X Le Lg : Type} [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X]
  [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg] (P : StripSim C R X Le Lg)

/-- **A realization of the noisy `FT(C)` confined to the fault path `Φ`**: a map for the EC gadget
of every link and for the gadget of every location, each admissible for its faulty locations. -/
structure Realization (Φ : Finset (Site n Le Lg)) where
  /-- The map of the EC gadget on each link. -/
  ec : Fin (n + 1) → KFam X
  /-- The map of the gadget of each location. -/
  gad : Fin (n + 2) → KFam X
  ec_adm : ∀ k, P.admEC k (ecFaults Φ k) (ec k)
  gad_adm : ∀ j, P.admGad j (gadFaults Φ j) (gad j)

variable {P}

namespace Realization

variable {Φ : Finset (Site n Le Lg)} (r : P.Realization Φ)

/-- The segments of `FT(C)` in time order: the gadget of the location `j` at the position `2 j`,
the EC gadget of the link `k` at the position `2 k + 1`, the identity elsewhere. -/
def seg (p : ℕ) : KFam X :=
  if p % 2 = 0 then (if h : p / 2 < n + 2 then r.gad ⟨p / 2, h⟩ else KFam.one)
  else (if h : p / 2 < n + 1 then r.ec ⟨p / 2, h⟩ else KFam.one)

theorem isTP_seg (p : ℕ) : (r.seg p).IsTP := by
  unfold seg
  split_ifs
  · exact P.isTP_of_admGad _ _ _ (r.gad_adm _)
  · exact KFam.isTP_one
  · exact P.isTP_of_admEC _ _ _ (r.ec_adm _)
  · exact KFam.isTP_one

theorem seg_gad (j : Fin (n + 2)) : r.seg (2 * j.val) = r.gad j := by
  have h1 : 2 * j.val % 2 = 0 := by omega
  have h2 : 2 * j.val / 2 = j.val := by omega
  simp only [seg, h1, h2, j.isLt, ↓reduceIte, ↓reduceDIte]

theorem seg_ec (k : Fin (n + 1)) : r.seg (2 * k.val + 1) = r.ec k := by
  have h1 : (2 * k.val + 1) % 2 = 1 := by omega
  have h2 : (2 * k.val + 1) / 2 = k.val := by omega
  simp only [seg, h1, h2, k.isLt, one_ne_zero, ↓reduceIte, ↓reduceDIte]

/-- The physical final state of `FT(C)`. -/
def finalState : Matrix X X ℂ :=
  (KFam.chain r.seg 0 (2 * (n + 2))).app P.initState

/-- **The outcome distribution of the noisy `FT(C)`**: the logical readout of the final state
after the \*-decoder (for a CSS code and a readout in the computational basis this is the
transversal measurement followed by classical decoding). -/
def out [DecidableEq Out] (o : Out) : ℝ :=
  C.readout (P.dec * r.finalState * P.decᴴ) o

end Realization

/-- The logical filter on the input of the location `j`: the projector on the input state for
the preparation, the identity for every other location. -/
def inProj (C : StripCircuit n L Out) (j : Fin (n + 2)) : Matrix L L ℂ :=
  if j.val = 0 then vecMulVec C.input (star C.input) else 1

variable (P)

/-- **Correctness of good exRecs** (Gottesman, Definitions 14.5, 14.6 and 14.8 in Hilbert space,
the conclusion of Theorem 14.1), for the badness criterion `Bad`: for every realization and every
location `j`, if the faults of its exRec (truncated or not) do not satisfy the criterion, there is
a filter `Pf` on the syndrome register such that

* the leading EC gadget produces syndromes in the range of `Pf` (for the preparation: the
  decoded initial state of the syndrome register is in the range of `Pf`);
* the rectangle (the gadget and, unless truncated, the trailing EC gadget), in decoded
  coordinates, acts on the inputs filtered by `inProj j ⊗ Pf` as the ideal action `C.gate j`
  times an operator on the syndrome register and the environment.

This is the property that Theorem 14.1 derives from the gadget properties; here it is the
hypothesis, for gates of every kind (Clifford, `T`, or any other). -/
def Correct (Bad : Fin (n + 2) → Bool → Finset (Site n Le Lg) → Prop) : Prop :=
  ∀ (Φ : Finset (Site n Le Lg)) (r : P.Realization Φ) (j : Fin (n + 2)) (cut : Bool),
    ¬ Bad j cut (StripExRec.faultsIn Φ j cut) →
    ∃ Pf : Matrix R R ℂ, Pf.IsHermitian ∧ Pf * Pf = Pf ∧
      (j.val = 0 → Pf * P.initEnv = P.initEnv) ∧
      (j.val ≠ 0 → Passes P.dec Pf (r.seg (2 * j.val - 1))) ∧
      CorrectOn P.dec (inProj C j) Pf (C.gate j)
        (KFam.chain r.seg (2 * j.val) (if cut then 1 else 2))

/-! ### Lemma 14.5: the simulation, location by location -/

/-- The boundary between the pieces of the locations `v - 1` and `v` in the sequence of segments
of `FT(C)`, for the flags `fl` of Procedure 14.1: the EC gadget on the link `v - 1` (position
`2 v - 1`) belongs to the location `v` when `v` is bad, and to `v - 1` otherwise. -/
def cutAt (fl : ℕ → Bool) (v : ℕ) : ℕ :=
  if 0 < v ∧ fl v = true then 2 * v - 1 else 2 * v

theorem cutAt_zero (fl : ℕ → Bool) : cutAt fl 0 = 0 := by
  simp [cutAt]

theorem cutAt_le (fl : ℕ → Bool) (v : ℕ) : cutAt fl v ≤ 2 * v := by
  unfold cutAt
  split_ifs <;> omega

theorem cutAt_of_false {fl : ℕ → Bool} {v : ℕ} (h : fl v = false) : cutAt fl v = 2 * v := by
  simp [cutAt, h]

theorem le_cutAt (fl : ℕ → Bool) (v : ℕ) : 2 * v - 1 ≤ cutAt fl v := by
  unfold cutAt
  split_ifs <;> omega

theorem cutAt_le_succ (fl : ℕ → Bool) (v : ℕ) : cutAt fl v ≤ cutAt fl (v + 1) :=
  (cutAt_le fl v).trans (by have := le_cutAt fl (v + 1); omega)

variable {P}

/-- The piece of `FT(C)` assigned to the location `v`: its gadget, the EC gadget of its input
link if `v` is bad, and the EC gadget of its output link if the next location is good
(Procedure 14.1 and the proof of Lemma 14.5). -/
def Realization.piece {Φ : Finset (Site n Le Lg)} (r : P.Realization Φ) (fl : ℕ → Bool)
    (v : ℕ) : KFam X :=
  KFam.chain r.seg (cutAt fl v) (cutAt fl (v + 1) - cutAt fl v)

/-- The decoded state of `FT(C)` before the piece of the location `v`. -/
def Realization.dstate {Φ : Finset (Site n Le Lg)} (r : P.Realization Φ) (fl : ℕ → Bool)
    (v : ℕ) : Matrix (L × R) (L × R) ℂ :=
  P.dec * (KFam.chain r.seg 0 (cutAt fl v)).app P.initState * P.decᴴ

theorem Realization.dstate_succ {Φ : Finset (Site n Le Lg)} (r : P.Realization Φ)
    (fl : ℕ → Bool) (v : ℕ) :
    r.dstate fl (v + 1) = ((r.piece fl v).conj P.dec).app (r.dstate fl v) := by
  have h := KFam.app_chain_add r.seg 0 (cutAt fl v) P.initState
    (cutAt fl (v + 1) - cutAt fl v)
  rw [Nat.add_sub_cancel' (cutAt_le_succ fl v), zero_add] at h
  rw [Realization.dstate, h, Realization.dstate, KFam.app_conj P.dec_isometry]
  rfl

theorem Realization.dstate_zero {Φ : Finset (Site n Le Lg)} (r : P.Realization Φ)
    (fl : ℕ → Bool) : r.dstate fl 0 = vecMulVec C.input (star C.input) ⊗ₖ P.initEnv := by
  rw [Realization.dstate, cutAt_zero, KFam.chain, KFam.app_one, P.dec_initState]

/-- The final decoded state is the decoded final state of `FT(C)`, for flags that vanish at
`n + 2`. -/
theorem Realization.dstate_last {Φ : Finset (Site n Le Lg)} (r : P.Realization Φ)
    {fl : ℕ → Bool} (h : fl (n + 2) = false) :
    r.dstate fl (n + 2) = P.dec * r.finalState * P.decᴴ := by
  rw [Realization.dstate, cutAt_of_false h]
  rfl

omit [Fintype R] [DecidableEq R] [DecidableEq X] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] in
/-- If the last segment of a map passes the filter, so do the Kraus operators of the decoded
map. -/
theorem passes_comp [Fintype R] {D : Matrix (L × R) X ℂ} {Pf : Matrix R R ℂ} {F : KFam X}
    (hF : Passes D Pf F) (G : KFam X) (k : G.idx × F.idx) :
    ((1 : Matrix L L ℂ) ⊗ₖ Pf) * ((F.comp G).conj D).op k = ((F.comp G).conj D).op k := by
  change ((1 : Matrix L L ℂ) ⊗ₖ Pf) * (D * (F.op k.2 * G.op k.1) * Dᴴ) =
    D * (F.op k.2 * G.op k.1) * Dᴴ
  rw [← Matrix.mul_assoc D, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hF]

omit [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X] [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg] in
theorem trace_vecMulVec_input : (vecMulVec C.input (star C.input)).trace = 1 := by
  have h := C.input_norm
  simp only [dotProduct, Pi.star_apply] at h
  simp only [trace, diag_apply, vecMulVec_apply, Pi.star_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

omit [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X] [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg] in
theorem inProj_isHermitian (j : Fin (n + 2)) : (inProj C j).IsHermitian := by
  unfold inProj
  split_ifs
  · exact (posSemidef_vecMulVec_self_star C.input).isHermitian
  · exact isHermitian_one

omit [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X] [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg] in
theorem inProj_mul_self (j : Fin (n + 2)) : inProj C j * inProj C j = inProj C j := by
  unfold inProj
  split_ifs
  · rw [vecMulVec_mul_vecMulVec, C.input_norm, one_smul]
  · exact Matrix.one_mul 1

omit [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X] [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg] in
theorem inProj_ne_zero (j : Fin (n + 2)) : inProj C j ≠ 0 := by
  unfold inProj
  split_ifs
  · intro h
    have := trace_vecMulVec_input (C := C)
    rw [h, trace_zero] at this
    exact zero_ne_one this
  · have := C.nonempty_of_input
    exact one_ne_zero

section Simulation

variable {Φ : Finset (Site n Le Lg)} (r : P.Realization Φ)
  {Bad : Fin (n + 2) → Bool → Finset (Site n Le Lg) → Prop} [∀ j cut S, Decidable (Bad j cut S)]

omit [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg] in
theorem not_bad_iff {j : Fin (n + 2)} :
    j ∉ StripExRec.badBy Bad Φ ↔ StripExRec.flagBy Bad Φ j.val = false := by
  rw [StripExRec.mem_badBy_iff_flagBy, Bool.not_eq_true]

/-- At a good location the piece is the (possibly truncated) rectangle of its exRec. -/
theorem Realization.piece_eq_of_not_bad {j : Fin (n + 2)} (hj : j ∉ StripExRec.badBy Bad Φ) :
    r.piece (StripExRec.flagBy Bad Φ) j.val =
      KFam.chain r.seg (2 * j.val) (if StripExRec.cutBy Bad Φ j then 1 else 2) := by
  have h0 := cutAt_of_false ((not_bad_iff (Bad := Bad)).mp hj)
  unfold Realization.piece
  rw [h0]
  congr 1
  have hc : StripExRec.cutBy Bad Φ j = StripExRec.flagBy Bad Φ (j.val + 1) := rfl
  rw [hc]
  unfold cutAt
  cases StripExRec.flagBy Bad Φ (j.val + 1) <;> simp <;> omega

/-- **The decoded state before a good location is filtered** by the filter of its leading EC
gadget (for the preparation, by the projector on the input state and the filter of the initial
syndrome). -/
theorem Realization.dstate_filter {j : Fin (n + 2)} (hj : j ∉ StripExRec.badBy Bad Φ)
    {Pf : Matrix R R ℂ}
    (hPf : Pf.IsHermitian) (h0 : j.val = 0 → Pf * P.initEnv = P.initEnv)
    (h1 : j.val ≠ 0 → Passes P.dec Pf (r.seg (2 * j.val - 1))) :
    (inProj C j ⊗ₖ Pf) * r.dstate (StripExRec.flagBy Bad Φ) j.val =
        r.dstate (StripExRec.flagBy Bad Φ) j.val ∧
      r.dstate (StripExRec.flagBy Bad Φ) j.val * (inProj C j ⊗ₖ Pf) =
        r.dstate (StripExRec.flagBy Bad Φ) j.val := by
  set fl := StripExRec.flagBy Bad Φ
  by_cases hj0 : j.val = 0
  · have hσ : P.initEnv * Pf = P.initEnv := by
      have := congrArg conjTranspose (h0 hj0)
      rwa [conjTranspose_mul, hPf.eq, P.initEnv_psd.isHermitian.eq] at this
    have hQ : inProj C j = vecMulVec C.input (star C.input) := by simp [inProj, hj0]
    have hPi := inProj_mul_self (C := C) j
    rw [hQ] at hPi
    rw [hj0, Realization.dstate_zero, hQ, ← mul_kronecker_mul, ← mul_kronecker_mul, hPi, h0 hj0,
      hσ]
    exact ⟨rfl, rfl⟩
  · obtain ⟨v, hv⟩ : ∃ v, j.val = v + 1 := ⟨j.val - 1, by omega⟩
    have hQ : inProj C j = 1 := by simp [inProj, hj0]
    rw [hQ, hv, Realization.dstate_succ]
    have hcut : cutAt fl (v + 1) = 2 * (v + 1) := cutAt_of_false (by
      rw [← hv]; exact (not_bad_iff (Bad := Bad)).mp hj)
    obtain ⟨l, hl⟩ : ∃ l, cutAt fl (v + 1) - cutAt fl v = l + 1 :=
      ⟨cutAt fl (v + 1) - cutAt fl v - 1, by have := cutAt_le fl v; omega⟩
    have hlast : cutAt fl v + l = 2 * j.val - 1 := by
      have := cutAt_le_succ fl v
      omega
    have hpiece : r.piece fl v = (r.seg (2 * j.val - 1)).comp (KFam.chain r.seg (cutAt fl v) l) :=
      by rw [Realization.piece, hl, KFam.chain_succ, hlast]
    have h𝒬 : ((1 : Matrix L L ℂ) ⊗ₖ Pf).IsHermitian := by
      rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hPf.eq]
    rw [hpiece]
    exact app_filter h𝒬 (passes_comp (h1 hj0) _) _

variable (Bad) in
/-- **The map of the location `j` of `C` in the simulation** (Lemma 14.5): at a bad location, the
piece of `FT(C)` assigned to it, in decoded coordinates (Section 14.4.3: the \*-decoder moved
through a bad exRec leaves a noisy location); at a good location, the ideal gate times the
syndrome operators given by the correctness of its exRec (Theorem 14.1). -/
noncomputable def Realization.simLoc (hP : P.Correct Bad) (j : Fin (n + 2)) : KFam (L × R) :=
  if hj : j ∈ StripExRec.badBy Bad Φ then
    (r.piece (StripExRec.flagBy Bad Φ) j.val).conj P.dec
  else
    let h := hP Φ r j (StripExRec.cutBy Bad Φ j) fun hb => hj (StripExRec.mem_badBy_iff.mpr hb)
    goodFam (C.gate j) h.choose fun k => (h.choose_spec.2.2.2.2 k).choose

theorem Realization.simLoc_of_bad (hP : P.Correct Bad) {j : Fin (n + 2)}
    (hj : j ∈ StripExRec.badBy Bad Φ) :
    r.simLoc Bad hP j = (r.piece (StripExRec.flagBy Bad Φ) j.val).conj P.dec := by
  rw [Realization.simLoc, dite_eq_left hj]

/-- At a good location the map of the simulation is `goodFam` for a filter and syndrome
operators satisfying the hypotheses of `goodFam_spec`. -/
theorem Realization.simLoc_of_not_bad (hP : P.Correct Bad) {j : Fin (n + 2)}
    (hj : j ∉ StripExRec.badBy Bad Φ) :
    ∃ (Pf : Matrix R R ℂ)
      (A : (KFam.chain r.seg (2 * j.val) (if StripExRec.cutBy Bad Φ j then 1 else 2)).idx →
        Matrix R R ℂ),
      Pf.IsHermitian ∧ Pf * Pf = Pf ∧ (j.val = 0 → Pf * P.initEnv = P.initEnv) ∧
      (j.val ≠ 0 → Passes P.dec Pf (r.seg (2 * j.val - 1))) ∧
      (∀ k, P.dec * (KFam.chain r.seg (2 * j.val)
          (if StripExRec.cutBy Bad Φ j then 1 else 2)).op k * P.decᴴ * (inProj C j ⊗ₖ Pf) =
        (C.gate j * inProj C j) ⊗ₖ A k) ∧
      r.simLoc Bad hP j = goodFam (C.gate j) Pf A := by
  set h := hP Φ r j (StripExRec.cutBy Bad Φ j) fun hb => hj (StripExRec.mem_badBy_iff.mpr hb)
  refine ⟨h.choose, fun k => (h.choose_spec.2.2.2.2 k).choose, h.choose_spec.1,
    h.choose_spec.2.1, h.choose_spec.2.2.1, h.choose_spec.2.2.2.1,
    fun k => (h.choose_spec.2.2.2.2 k).choose_spec, ?_⟩
  rw [Realization.simLoc, dite_eq_right hj]

theorem Realization.isTP_piece (fl : ℕ → Bool) (v : ℕ) : (r.piece fl v).IsTP :=
  KFam.isTP_chain r.isTP_seg _ _

/-- The simulated location is trace preserving, and acts on the decoded state of `FT(C)` as the
piece of `FT(C)` assigned to it. -/
theorem Realization.simLoc_spec (hP : P.Correct Bad) (j : Fin (n + 2)) :
    (r.simLoc Bad hP j).IsTP ∧
      (r.simLoc Bad hP j).app (r.dstate (StripExRec.flagBy Bad Φ) j.val) =
        r.dstate (StripExRec.flagBy Bad Φ) (j.val + 1) := by
  rw [Realization.dstate_succ]
  by_cases hj : j ∈ StripExRec.badBy Bad Φ
  · rw [r.simLoc_of_bad hP hj]
    exact ⟨KFam.IsTP.conj P.dec_isometry P.dec_unitary (r.isTP_piece _ _), rfl⟩
  · obtain ⟨Pf, A, hPf, hPP, h0, h1, hA, heq⟩ := r.simLoc_of_not_bad hP hj
    have hspec := goodFam_spec P.dec_isometry P.dec_unitary (C.gate_isometry j)
      (inProj_isHermitian j) (inProj_mul_self j) (inProj_ne_zero j) hPf hPP
      (KFam.isTP_chain r.isTP_seg _ _) hA
    obtain ⟨hf1, hf2⟩ := r.dstate_filter hj hPf h0 h1
    rw [heq, r.piece_eq_of_not_bad hj]
    exact ⟨hspec.1, hspec.2 _ hf1 hf2⟩

theorem Realization.simLoc_ideal (hP : P.Correct Bad) {j : Fin (n + 2)}
    (hj : j ∉ StripExRec.badBy Bad Φ) (k : (r.simLoc Bad hP j).idx) :
    ∃ B : Matrix R R ℂ, (r.simLoc Bad hP j).op k = C.gate j ⊗ₖ B := by
  obtain ⟨Pf, A, -, -, -, -, -, heq⟩ := r.simLoc_of_not_bad hP hj
  revert k
  rw [heq]
  exact goodFam_op_ideal _ _ _

variable (Bad) in
/-- **The realization of the noisy `C` that simulates `r`** (Lemma 14.5): the environment is the
syndrome register with the environment of the noise, initially in the decoded initial state;
the locations are the maps `simLoc`. It is confined to the bad locations of Procedure 14.1. -/
noncomputable def Realization.simReal (hP : P.Correct Bad) :
    C.Realization R (StripExRec.badBy Bad Φ) where
  env := P.initEnv
  env_psd := P.initEnv_psd
  env_trace := P.initEnv_trace
  loc := r.simLoc Bad hP
  loc_tp j := (r.simLoc_spec hP j).1
  loc_ideal _ hj k := r.simLoc_ideal hP hj k

/-- The states of the simulating realization are the decoded states of `FT(C)`. -/
theorem Realization.simReal_state (hP : P.Correct Bad) :
    ∀ m, m ≤ n + 2 → (r.simReal Bad hP).state m = r.dstate (StripExRec.flagBy Bad Φ) m
  | 0, _ => by
    rw [StripCircuit.Realization.state, KFam.chain, KFam.app_one, Realization.dstate_zero]
    rfl
  | m + 1, hm => by
    rw [StripCircuit.Realization.state_succ, Realization.simReal_state hP m (by omega)]
    have hloc : (r.simReal Bad hP).locN m = r.simLoc Bad hP ⟨m, by omega⟩ := by
      simp only [StripCircuit.Realization.locN, show m < n + 2 by omega, dite_true]
      rfl
    rw [hloc]
    exact (r.simLoc_spec hP ⟨m, by omega⟩).2

/-- **Lemma 14.5 in Hilbert space, for circuits with arbitrary gates** (Gottesman, p. 266, with
Section 14.4.3 and Procedure 14.1). Let every good exRec of `FT(C)` be correct
(`StripSim.Correct`). For every fault path `Φ` and every realization of the noisy `FT(C)`
confined to it (arbitrary completely positive maps at the faulty locations, with a persistent
environment), the output of `FT(C)` has the same distribution as the output of `C` in which the
locations that are bad for `Φ` (Procedure 14.1) are replaced by noisy locations, the
trace-preserving maps obtained by moving the \*-decoder through the bad exRecs, and every other
location is ideal. -/
theorem Realization.simReal_out (hP : P.Correct Bad) [DecidableEq Out] :
    (r.simReal Bad hP).out = r.out := by
  funext o
  rw [StripCircuit.Realization.out, r.simReal_state hP (n + 2) le_rfl,
    Realization.dstate_last r (StripExRec.flagBy_of_le Φ le_rfl)]
  rfl

end Simulation

/-! ### Theorem 14.2, the noisy `FT(C)`, and level reduction (Theorem 14.6) -/

section LevelReduction

variable {Bad : Fin (n + 2) → Bool → Finset (Site n Le Lg) → Prop}
  [∀ j cut S, Decidable (Bad j cut S)]

omit [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg] in
/-- Without faults no location is bad, provided the empty set of faults is not bad. -/
theorem badBy_empty (hBad : ∀ j cut, ¬ Bad j cut ∅) :
    StripExRec.badBy Bad (∅ : Finset (Site n Le Lg)) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
  rw [StripExRec.mem_badBy_iff] at hj
  have h : StripExRec.faultsIn (∅ : Finset (Site n Le Lg)) j (StripExRec.cutBy Bad ∅ j) = ∅ :=
    Finset.filter_empty _
  rw [h] at hj
  exact hBad _ _ hj

/-- **Theorem 14.2 in Hilbert space, for circuits with arbitrary gates** (Gottesman, p. 253): if
no exRec is bad for the fault path `Φ` (all exRecs good), the output of `FT(C)` has the ideal
outcome distribution of `C`, for every realization of the faults of `Φ`. -/
theorem Realization.out_eq_ideal (hP : P.Correct Bad) [DecidableEq Out]
    {Φ : Finset (Site n Le Lg)} (r : P.Realization Φ) (h : StripExRec.badBy Bad Φ = ∅) :
    r.out = C.ideal := by
  rw [← r.simReal_out hP]
  exact (r.simReal Bad hP).out_eq_ideal_of_eq_empty h

variable (P Bad)

/-- **The noisy `FT(C)`** as a `NoisyCircuit` on the locations of `FT(C)`: its realizations
confined to a fault path are those of `StripSim.Realization`, its outcome distribution that of
`StripSim.Realization.out`. Its ideal distribution is the ideal distribution of `C`; that a
realization without faults has it is Theorem 14.2, and that every outcome distribution is a
probability distribution follows from Lemma 14.5. -/
noncomputable def ftNoisy [Fintype Out] [DecidableEq Out] (hP : P.Correct Bad)
    (hBad : ∀ j cut, ¬ Bad j cut ∅) : NoisyCircuit (Site n Le Lg) Out where
  Real Φ := P.Realization Φ
  out r := r.out
  ideal := C.ideal
  isProbDist_out r := by
    rw [← r.simReal_out hP]
    exact StripCircuit.Realization.isProbDist_out _
  isProbDist_ideal := C.isProbDist_ideal
  out_empty r := r.out_eq_ideal hP (badBy_empty hBad)

/-- **Level reduction for circuits with arbitrary gates** (Gottesman, Lemma 14.5 and
Theorem 14.6, with Procedure 14.1): the noisy `FT(C)` and the noisy `C` form a `LevelReduction`,
with the bad locations of Procedure 14.1 for the criterion `Bad` and malignant families `mal`
with disjoint witnesses (`exists_disjoint_witness_of_fam`,
`exists_disjoint_witness_count`). -/
noncomputable def levelReduction [Fintype Out] [DecidableEq Out] (hP : P.Correct Bad)
    (hBad : ∀ j cut, ¬ Bad j cut ∅) (mal : Fin (n + 2) → Finset (Finset (Site n Le Lg)))
    (hwit : ∀ Φ : Finset (Site n Le Lg), ∃ g : Fin (n + 2) → Finset (Site n Le Lg),
      (∀ j ∈ StripExRec.badBy Bad Φ, g j ∈ mal j ∧ g j ⊆ Φ) ∧
      ∀ j ∈ StripExRec.badBy Bad Φ, ∀ j' ∈ StripExRec.badBy Bad Φ, j ≠ j' →
        Disjoint (g j) (g j')) :
    LevelReduction (P.ftNoisy Bad hP hBad) (C.noisy R) where
  bad := StripExRec.badBy Bad
  malignant := mal
  sim r := ⟨r.simReal Bad hP, r.simReal_out hP⟩
  exists_disjoint_witness := hwit

variable {P Bad}

omit [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg] in
/-- Disjoint witnesses for a criterion whose bad sets contain malignant sets (Definition 14.7). -/
theorem exists_disjoint_witness_of_fam {mal : Fin (n + 2) → Finset (Finset (Site n Le Lg))}
    (hfam : ∀ j cut S, Bad j cut S → ∃ W ∈ mal j, W ⊆ S) (Φ : Finset (Site n Le Lg)) :
    ∃ g : Fin (n + 2) → Finset (Site n Le Lg),
      (∀ j ∈ StripExRec.badBy Bad Φ, g j ∈ mal j ∧ g j ⊆ Φ) ∧
      ∀ j ∈ StripExRec.badBy Bad Φ, ∀ j' ∈ StripExRec.badBy Bad Φ, j ≠ j' →
        Disjoint (g j) (g j') := by
  obtain ⟨g, hg, hd⟩ := StripExRec.exists_disjoint_witnessBy hfam Φ
  exact ⟨g, fun j hj => ⟨(hg j hj).1, (hg j hj).2.trans (StripExRec.faultsIn_subset _ _ _)⟩,
    hd⟩

/-- **Theorem 14.6 for circuits with arbitrary gates** (Gottesman, p. 267, eq. (14.42)): if the
good exRecs of `FT(C)` are correct and every bad set of faults contains a malignant set of its
location, every adversarial local stochastic noise `ν` on `FT(C)` is simulated, with the same
hidden variable and the same outcome distribution, by an adversarial local stochastic noise on
`C` whose rate at the location `j` is the sum over the malignant sets `S` of `j` of
`∏_{l ∈ S} p_l`. -/
theorem exists_reduced_noise [Fintype Out] [DecidableEq Out] (hP : P.Correct Bad)
    (hBad : ∀ j cut, ¬ Bad j cut ∅) {mal : Fin (n + 2) → Finset (Finset (Site n Le Lg))}
    (hfam : ∀ j cut S, Bad j cut S → ∃ W ∈ mal j, W ⊆ S) {I : Type*} [Fintype I]
    (ν : AdvNoise (P.ftNoisy Bad hP hBad) I) :
    ∃ ν' : AdvNoise (C.noisy R) I, ν'.out = ν.out ∧
      ∀ j, ν'.rate j = ∑ S ∈ mal j, ∏ l ∈ S, ν.rate l :=
  ⟨(P.levelReduction Bad hP hBad mal (exists_disjoint_witness_of_fam hfam)).reduce ν,
    LevelReduction.reduce_out _ ν, fun _ => rfl⟩

end LevelReduction

/-! #### The criterion of Definition 14.4 -/

section Count

variable {t : ℕ}

omit [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg] in
theorem not_countBad_empty (j : Fin (n + 2)) (cut : Bool) :
    ¬ StripExRec.countBad (Le := Le) (Lp := Lg) (Lm := Lg) (Lg := fun _ => Lg) t j cut ∅ := by
  simp

variable (P) [Fintype Out] [DecidableEq Out]

/-- The level reduction for the criterion of Definition 14.4 (a good exRec has at most `t`
faults), with malignant sets all sets of `t + 1` locations of an exRec. -/
noncomputable def countLevelReduction (hP : P.Correct (StripExRec.countBad t)) :
    LevelReduction (P.ftNoisy (StripExRec.countBad t) hP not_countBad_empty) (C.noisy R) :=
  P.levelReduction (StripExRec.countBad t) hP not_countBad_empty
    (fun j => (StripExRec.exRec j false).powersetCard (t + 1))
    fun Φ => StripExRec.exists_disjoint_witness_full Φ

variable {P}

/-- **Theorem 14.6 for circuits with arbitrary gates** (Gottesman, p. 267, eqs. (14.42) and
(14.49)): if the good exRecs of `FT(C)` (at most `t` faults) are correct and every exRec has at
most `A` locations, adversarial local stochastic noise of rate at most `q` on `FT(C)` is
simulated, with the same outcome distribution, by adversarial local stochastic noise of rate at
most `A.choose (t + 1) * q ^ (t + 1)` on `C`, whose faulty locations act as arbitrary
trace-preserving maps on the register and the environment. -/
theorem levelReduces_count (hP : P.Correct (StripExRec.countBad t)) {A : ℕ}
    (hA : ∀ j : Fin (n + 2), (StripExRec.exRec (Lp := Lg) (Lm := Lg) (Le := Le)
      (Lg := fun _ => Lg) j false).card ≤ A) (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (P.ftNoisy (StripExRec.countBad t) hP not_countBad_empty) (C.noisy R) q
      (A.choose (t + 1) * q ^ (t + 1)) :=
  (P.countLevelReduction hP).levelReduces_choose (fun j => StripExRec.exRec j false)
    (fun _ => subset_rfl) hA hq

/-- **One level of the threshold theorem for circuits with arbitrary gates** (Gottesman,
Theorem 10.4 and eq. (14.59), one level of concatenation): under the hypotheses of
`levelReduces_count`, every adversarial local stochastic noise of rate at most `q` on `FT(C)`
gives an outcome distribution within `(n + 2) * A.choose (t + 1) * q ^ (t + 1)` of the ideal
outcome distribution of `C`, in statistical distance. -/
theorem statDist_out_le (hP : P.Correct (StripExRec.countBad t)) {A : ℕ}
    (hA : ∀ j : Fin (n + 2), (StripExRec.exRec (Lp := Lg) (Lm := Lg) (Le := Le)
      (Lg := fun _ => Lg) j false).card ≤ A) {I : Type*} [Fintype I]
    (ν : AdvNoise (P.ftNoisy (StripExRec.countBad t) hP not_countBad_empty) I) {q : ℝ}
    (hq : 0 ≤ q) (hν : ∀ l, ν.rate l ≤ q) :
    statDist ν.out C.ideal ≤ (n + 2) * (A.choose (t + 1) * q ^ (t + 1)) := by
  obtain ⟨ν', hout, hrate⟩ := levelReduces_count hP hA I hq ν hν
  rw [← hout]
  have h := ν'.statDist_out_ideal_le_card_mul hrate
  rw [Fintype.card_fin] at h
  exact_mod_cast h

end Count

/-! ### Theorem 10.4 for circuits with arbitrary gates, with the higher levels assumed -/

section Tower

variable {Out' : Type} [Fintype Out']

/-- The location types of a tower whose levels `0` and `1` are given separately and whose level
`k + 2` has the locations `Loc k`. -/
def towerLoc (Loc0 Loc1 : Type) (Loc : ℕ → Type) : ℕ → Type
  | 0 => Loc0
  | 1 => Loc1
  | k + 2 => Loc k

instance towerLoc.instDecidableEq {Loc0 Loc1 : Type} {Loc : ℕ → Type} [DecidableEq Loc0]
    [DecidableEq Loc1] [∀ k, DecidableEq (Loc k)] : ∀ k, DecidableEq (towerLoc Loc0 Loc1 Loc k)
  | 0 => inferInstanceAs (DecidableEq Loc0)
  | 1 => inferInstanceAs (DecidableEq Loc1)
  | k + 2 => inferInstanceAs (DecidableEq (Loc k))

instance towerLoc.instFinite {Loc0 Loc1 : Type} {Loc : ℕ → Type} [Finite Loc0] [Finite Loc1]
    [∀ k, Finite (Loc k)] : ∀ k, Finite (towerLoc Loc0 Loc1 Loc k)
  | 0 => inferInstanceAs (Finite Loc0)
  | 1 => inferInstanceAs (Finite Loc1)
  | k + 2 => inferInstanceAs (Finite (Loc k))

/-- The tower `N0, N1, N 0, N 1, …`. -/
def towerNoisy {Loc0 Loc1 : Type} {Loc : ℕ → Type} (N0 : NoisyCircuit.{0, 0, 1} Loc0 Out')
    (N1 : NoisyCircuit.{0, 0, 1} Loc1 Out') (N : ∀ k, NoisyCircuit.{0, 0, 1} (Loc k) Out') :
    ∀ k, NoisyCircuit.{0, 0, 1} (towerLoc Loc0 Loc1 Loc k) Out'
  | 0 => N0
  | 1 => N1
  | k + 2 => N k

/-- The level reductions of the tower `towerNoisy`. -/
def towerRed {Loc0 Loc1 : Type} {Loc : ℕ → Type} {N0 : NoisyCircuit.{0, 0, 1} Loc0 Out'}
    {N1 : NoisyCircuit.{0, 0, 1} Loc1 Out'} {N : ∀ k, NoisyCircuit.{0, 0, 1} (Loc k) Out'}
    (R0 : LevelReduction N1 N0) (R1 : LevelReduction (N 0) N1)
    (R : ∀ k, LevelReduction (N (k + 1)) (N k)) :
    ∀ k, LevelReduction (towerNoisy N0 N1 N (k + 1)) (towerNoisy N0 N1 N k)
  | 0 => R0
  | 1 => R1
  | k + 2 => R k

variable {t : ℕ} [Fintype Out] [DecidableEq Out]

/-- **Theorem 10.4 for circuits with arbitrary gates** (Gottesman, p. 173, with Theorem 14.7 and
eq. (14.50)), with the first level proved and the higher levels assumed, as in
`toleratesRate_of_lt_thresholdRate`. Let `C` be a one-block circuit with arbitrary gates (for
instance Clifford and `T` gates) and `FT(C)` a Hilbert-space simulation whose good exRecs (at most
`t ≥ 1` faults) are correct, with exRecs of at most `A` locations. Let the noisy `FT(C)` be the
level `1` of a tower whose further levels are level reductions with malignant sets of `t + 1`
locations in exRecs of at most `A` locations. Then the tower tolerates every rate below
`A.choose (t + 1) ^ (-1 / t)`: its high levels compute the ideal outcome distribution of `C` to
every accuracy. -/
theorem toleratesRate_tower (hP : P.Correct (StripExRec.countBad t)) (ht : t ≠ 0) {A : ℕ}
    (hAt : t + 1 ≤ A)
    (hA0 : ∀ j : Fin (n + 2), (StripExRec.exRec (Lp := Lg) (Lm := Lg) (Le := Le)
      (Lg := fun _ => Lg) j false).card ≤ A)
    {Loc : ℕ → Type} [∀ k, DecidableEq (Loc k)] [∀ k, Finite (Loc k)]
    (N : ∀ k, NoisyCircuit.{0, 0, 1} (Loc k) Out)
    (R1 : LevelReduction (N 0) (P.ftNoisy (StripExRec.countBad t) hP not_countBad_empty))
    (Red : ∀ k, LevelReduction (N (k + 1)) (N k)) (E1 : Site n Le Lg → Finset (Loc 0))
    (hE1 : ∀ x, R1.malignant x ⊆ (E1 x).powersetCard (t + 1)) (hA1 : ∀ x, #(E1 x) ≤ A)
    (E : ∀ k, Loc k → Finset (Loc (k + 1)))
    (hE : ∀ k x, (Red k).malignant x ⊆ (E k x).powersetCard (t + 1)) (hA : ∀ k x, #(E k x) ≤ A)
    (I : Type*) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < thresholdRate (A.choose (t + 1)) t) :
    ToleratesRate I (towerNoisy (C.noisy R)
      (P.ftNoisy (StripExRec.countBad t) hP not_countBad_empty) N) p := by
  let Et : ∀ k, towerLoc (Fin (n + 2)) (Site n Le Lg) Loc k →
      Finset (towerLoc (Fin (n + 2)) (Site n Le Lg) Loc (k + 1))
    | 0 => fun j => StripExRec.exRec j false
    | 1 => E1
    | k + 2 => E k
  refine toleratesRate_of_lt_thresholdRate _ (towerRed (P.countLevelReduction hP) R1 Red) ht hAt
    Et (fun k x => ?_) (fun k x => ?_) hp0 hp
  · match k with
    | 0 => exact subset_rfl
    | 1 => exact hE1 x
    | k + 2 => exact hE k x
  · match k with
    | 0 => exact hA0 x
    | 1 => exact hA1 x
    | k + 2 => exact hA k x

end Tower

end StripSim

/-! ### A simulation satisfying the hypotheses, for every circuit -/

namespace BareSim

variable {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L] (C : StripCircuit n L Out)
  {R : Type} [Fintype R] [DecidableEq R]

/-- The pure state `e₀` of the environment. -/
def pureState (e₀ : R) : Matrix R R ℂ :=
  vecMulVec (Pi.single e₀ 1) (star (Pi.single e₀ 1))

omit [Fintype L] [DecidableEq L] [Fintype R] in
theorem pureState_psd [Finite R] (e₀ : R) : (pureState e₀).PosSemidef :=
  posSemidef_vecMulVec_self_star _

omit [Fintype L] [DecidableEq L] in
theorem pureState_trace (e₀ : R) : (pureState e₀).trace = 1 := by
  simp [pureState, trace, vecMulVec_apply, Pi.single_apply]

/-- The Kraus operators of the map act on the register as `G`, and arbitrarily on the
environment. -/
def ActsAs (G : Matrix L L ℂ) (K : KFam (L × R)) : Prop :=
  ∀ k, ∃ B : Matrix R R ℂ, K.op k = G ⊗ₖ B

omit [Fintype L] [Fintype R] in
theorem actsAs_one : ActsAs (1 : Matrix L L ℂ) (KFam.one : KFam (L × R)) :=
  fun _ => ⟨1, (one_kronecker_one).symm⟩

omit [DecidableEq L] [DecidableEq R] in
theorem ActsAs.comp {G₁ G₂ : Matrix L L ℂ} {F K : KFam (L × R)} (h₁ : ActsAs G₁ F)
    (h₂ : ActsAs G₂ K) : ActsAs (G₁ * G₂) (F.comp K) := by
  rintro ⟨k₂, k₁⟩
  obtain ⟨B₁, hB₁⟩ := h₁ k₁
  obtain ⟨B₂, hB₂⟩ := h₂ k₂
  exact ⟨B₁ * B₂, by rw [KFam.comp_op, hB₁, hB₂, mul_kronecker_mul]⟩

/-- **The bare simulation** of `C` (no code, `t = 0`): `FT(C)` is `C` itself, with one location
per gadget and per EC gadget (a wait), the \*-decoder is the identity, and a fault-free gadget
acts ideally on the register (and arbitrarily on the environment). It witnesses that the
hypotheses of the level reduction can be met for every circuit, in particular for circuits with
`T` gates. -/
noncomputable def bareSim (e₀ : R) : StripSim C R (L × R) Unit Unit where
  dec := 1
  dec_isometry := by rw [conjTranspose_one, Matrix.one_mul]
  dec_unitary := by rw [conjTranspose_one, Matrix.one_mul]
  initState := vecMulVec C.input (star C.input) ⊗ₖ pureState e₀
  initEnv := pureState e₀
  initEnv_psd := pureState_psd e₀
  initEnv_trace := pureState_trace e₀
  dec_initState := by rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  admEC _ F K := K.IsTP ∧ (F = ∅ → ActsAs 1 K)
  admGad j F K := K.IsTP ∧ (F = ∅ → ActsAs (C.gate j) K)
  isTP_of_admEC _ _ _ h := h.1
  isTP_of_admGad _ _ _ h := h.1

theorem correctOn_of_actsAs {G Q : Matrix L L ℂ} {K : KFam (L × R)} (h : ActsAs G K) :
    CorrectOn (1 : Matrix (L × R) (L × R) ℂ) Q 1 G K := by
  intro k
  obtain ⟨B, hB⟩ := h k
  exact ⟨B, by rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hB, ← mul_kronecker_mul,
    Matrix.mul_one]⟩

/-- **The bare simulation satisfies the hypothesis of Lemma 14.5** for the criterion of
Definition 14.4 with `t = 0`: an exRec without faults is correct. -/
theorem bareSim_correct (e₀ : R) : (bareSim C e₀).Correct (StripExRec.countBad 0) := by
  intro Φ r j cut hgood
  have hF : StripExRec.faultsIn Φ j cut = ∅ := by
    simpa [Finset.card_pos, ← Finset.ne_empty_iff_nonempty] using hgood
  have hmem : ∀ x ∈ Φ, StripExRec.inExRec j cut x = true → False := fun x hx hin => by
    have : x ∈ StripExRec.faultsIn Φ j cut := Finset.mem_filter.mpr ⟨hx, hin⟩
    rw [hF] at this
    exact Finset.notMem_empty _ this
  have hgad : ActsAs (C.gate j) (r.seg (2 * j.val)) := by
    rw [StripSim.Realization.seg_gad]
    refine (r.gad_adm j).2 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
    exact hmem _ (Finset.mem_filter.mp ha).2 (inExRec_gadSite j cut a)
  have htrail : cut = false → ActsAs (1 : Matrix L L ℂ) (r.seg (2 * j.val + 1)) := by
    intro hcut
    by_cases hj : j.val < n + 1
    · rw [StripSim.Realization.seg_ec r ⟨j.val, hj⟩]
      refine (r.ec_adm _).2 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      refine hmem _ (Finset.mem_filter.mp ha).2 ?_
      rw [StripExRec.inExRec_ec]
      exact Or.inr ⟨rfl, hcut⟩
    · have h1 : (2 * j.val + 1) % 2 = 1 := by omega
      have h2 : ¬ (2 * j.val + 1) / 2 < n + 1 := by omega
      have : r.seg (2 * j.val + 1) = KFam.one := by
        simp only [StripSim.Realization.seg, h1, one_ne_zero, ↓reduceIte, h2, ↓reduceDIte]
      rw [this]
      exact actsAs_one
  refine ⟨1, isHermitian_one, Matrix.one_mul 1, fun _ => Matrix.one_mul _, fun _ k => ?_, ?_⟩
  · rw [one_kronecker_one, Matrix.one_mul]
  · cases cut with
    | true =>
      have h := hgad.comp (actsAs_one (L := L) (R := R))
      rw [Matrix.mul_one] at h
      exact correctOn_of_actsAs h
    | false =>
      have h := (htrail rfl).comp (hgad.comp (actsAs_one (L := L) (R := R)))
      rw [Matrix.mul_one, Matrix.one_mul] at h
      exact correctOn_of_actsAs h

end BareSim

/-! ### Example: level reduction for a circuit with a `T` gate -/

/-- The one-qubit circuit `|0⟩ → T → measurement`: the preparation of `|0⟩`, the non-Clifford
gate `T` (`Clifford.tGate_notMem_clifford`), and the readout in the computational basis. -/
noncomputable def tCircuit : StripCircuit 1 (Fin 1 → F2) F2 where
  gate j := if j.val = 1 then Clifford.tGate 0 else 1
  gate_isometry j := by
    split_ifs
    · have h := Clifford.tGate_mem_unitaryGroup (0 : Fin 1)
      rw [Matrix.mem_unitaryGroup_iff'] at h
      simpa [Matrix.star_eq_conjTranspose] using h
    · rw [conjTranspose_one, Matrix.one_mul]
  input := Pi.single 0 1
  input_norm := by simp [dotProduct, Pi.single_apply]
  read x := x 0

/-- The gate of the location `1` of `tCircuit` is `T`. -/
theorem tCircuit_gate_one : tCircuit.gate 1 = Clifford.tGate 0 := by
  simp [tCircuit]

/-- **Theorem 14.6 for a circuit with a `T` location** (non-vacuity of the hypotheses): for the
bare simulation of `|0⟩ → T → measurement`, noise of rate at most `q` on `FT(C)` is simulated by
noise of rate at most `3 q` on `C` (every location of `C` is bad as soon as one of the three
locations of its exRec is faulty). -/
theorem tCircuit_levelReduces (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I ((BareSim.bareSim tCircuit ()).ftNoisy (StripExRec.countBad 0)
      (BareSim.bareSim_correct tCircuit ()) StripSim.not_countBad_empty) (tCircuit.noisy Unit) q
      ((3 : ℕ).choose (0 + 1) * q ^ (0 + 1)) :=
  StripSim.levelReduces_count (BareSim.bareSim_correct tCircuit ())
    (fun j => StripExRec.card_exRec_le j false (by simp) (fun _ => by simp) (by simp)) I hq

end HilbertStrip
