/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertCPTower
import FTQCLean.FT.ExRec.HilbertDepthOneTower

/-!
# Circuits whose locations are channels: measurement and feed-forward in Hilbert space

`HilbertStrip.StripCircuit` has unitary locations: a location outside the fault path acts as
`gate ⊗ A`. Measurements with classical outcomes and classically controlled corrections, which
every EC gadget of a compiled `FT(C)` uses (Chapter 12), are not locations of such a circuit.
This file introduces circuits whose ideal locations are **projective instruments**, trace-
preserving maps whose Kraus operators `G a` have orthogonal initial projections `G a† G a`.
Writing classical outcomes into *dephased classical registers* (qudits only ever in diagonal
states), every location of a fault-tolerant circuit is one: a unitary gate, a classically
controlled unitary (a unitary controlled by a dephased register), a preparation (reset), a
measurement copying the outcome into a classical register, and any classical computation on
dephased registers (`KFam.basisFam`).

## Main definitions

* `HilbertStrip.KFam.IsProj G`: `G` is a projective instrument.
* `HilbertStrip.KFam.IdealOn G K`: the map `K` on the register and an environment is an ideal
  location for the channel `G`: every Kraus operator of `K` is a Kraus operator `G a` of `G` (its
  *label*) times an operator on the environment, and the environment operators of every label form
  a trace-preserving family. The environment may depend on the outcome of an instrument; for a
  unitary `G` this is `StripCircuit`'s `gate ⊗ A`.
* `HilbertStrip.ChCircuit n L Out`: a circuit of `n + 2` locations in time order with projective
  instruments as ideal locations, an input state, and the computational-basis readout followed by
  a classical map `read`.
* `ChCircuit.Realization`, `ChCircuit.LocalRealization`, `ChCircuit.noisyLocalAny`: the noisy
  circuit with a persistent environment, and with block-local faults (Definitions 10.2, 10.3:
  every location acts on its blocks and their environments; faulty locations arbitrarily).
* `HilbertStrip.StripCircuit.toCh`: a unitary circuit as a channel circuit.
* `HilbertMB.ChLevel C' blk' C Λ t Le Lg`: one level of a tower of channel circuits: every
  realization of `C'` with block-local faults confined to `F'` has the outcome distribution of a
  realization of `C` with block-local faults confined to the bad locations of `F'` (for at most
  `t` faults per exRec) in an `FT(C)` layout of `C'`.

## Main results

* `KFam.IdealOn.ptr_app` (**an ideal location acts as its channel on the register**, whatever
  the environment): `tr_R (K ρ) = G (tr_R ρ)`; `KFam.IdealOn.isTP`.
* `KFam.IsProj.eq_of_sum_kronecker`: the environment operators of a projective instrument are
  determined label by label (used to make simulated good locations ideal).
* `ChCircuit.Realization.out_eq_ideal_of_empty` (**a realization without faults has the ideal
  outcome distribution**): the reduced state on the register follows the ideal channels.
* `KFam.isProj_unitFam`, `KFam.isProj_basisFam`: unitary gates and basis-state maps (preparation,
  measurement into a classical register, classical computation) are projective instruments.
* `StripCircuit.toCh_ideal`, `StripCircuit.Realization.toCh`, `ChCircuit.Realization.ofToCh`:
  unitary circuits and their realizations are exactly those of their channel circuits.
* `HilbertMB.ChLevel.levelReduction`, `HilbertMB.toleratesRate_chTower`,
  `HilbertMB.statDist_le_chTower` (**Theorem 10.4 for channel circuits under arbitrary
  block-local CP faults**, multi-level, from one-level compilation data).
* `HilbertMB.ChLevel.ofHilbertLevel`, `HilbertMB.DepthOne.toleratesRate_towerSpecCh`: every level
  of a unitary tower is a level of a channel tower; non-vacuity with a nontrivial readout.

## Restrictions

* The compilation data `ChLevel.sim` is a hypothesis here; `FTQCLean.FT.ExRec.HilbertChannelLevel`
  proves Lemma 14.5 and Theorem 14.1 for channel gadgets, which provide it from the gadget
  properties of a code.
* Classical registers are qudits: a faulty location acting on a classical register may leave it in
  any state. Noiseless classical side processing is not modelled separately.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 10.3, 10.5, 10.6 (measurement and preparation locations),
Theorem 10.4, Section 14.3 (Lemma 14.5, Theorems 14.6, 14.7, eqs. (14.50), (14.57)).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

namespace KFam

/-! ### Projective instruments -/

section Proj

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **A projective instrument**: a trace-preserving map whose Kraus operators are nonzero and have
orthogonal initial projections `G a† G a` (a projective measurement followed, for every outcome,
by a partial isometry). Unitary gates, preparations, measurements into classical registers and
classical computations on dephased registers are projective instruments. -/
structure IsProj (G : KFam X) : Prop where
  tp : G.IsTP
  ne : ∀ a, G.op a ≠ 0
  orth : ∀ a b, a ≠ b → (G.op a)ᴴ * G.op a * ((G.op b)ᴴ * G.op b) = 0

theorem IsProj.idem {G : KFam X} (h : G.IsProj) (a : G.idx) :
    (G.op a)ᴴ * G.op a * ((G.op a)ᴴ * G.op a) = (G.op a)ᴴ * G.op a := by
  have h1 : (G.op a)ᴴ * G.op a * ∑ b, (G.op b)ᴴ * G.op b = (G.op a)ᴴ * G.op a := by
    rw [h.tp, Matrix.mul_one]
  rw [Matrix.mul_sum, Finset.sum_eq_single a (fun b _ hb => h.orth a b (Ne.symm hb))
    (fun ha => absurd (mem_univ a) ha)] at h1
  exact h1

theorem IsProj.conjTranspose_mul_ne {G : KFam X} (h : G.IsProj) (a : G.idx) :
    (G.op a)ᴴ * G.op a ≠ 0 := fun h0 =>
  h.ne a (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 (by rw [h0, trace_zero]))

/-- **The environment operators of a projective instrument are determined label by label**: if
`∑ₐ G a† G a ⊗ M a = 1 ⊗ P`, then `M a = P` for every `a`. -/
theorem IsProj.eq_of_sum_kronecker {R : Type} [Finite R] {G : KFam X}
    (h : G.IsProj) {M : G.idx → Matrix R R ℂ} {P : Matrix R R ℂ}
    (hs : ∑ a, ((G.op a)ᴴ * G.op a) ⊗ₖ M a = (1 : Matrix X X ℂ) ⊗ₖ P) (a : G.idx) :
    M a = P := by
  classical
  have := Fintype.ofFinite R
  have h1 := congrArg (fun Z => (((G.op a)ᴴ * G.op a) ⊗ₖ (1 : Matrix R R ℂ)) * Z) hs
  simp only [Matrix.mul_sum, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] at h1
  rw [Finset.sum_eq_single a (fun b _ hb => by
      rw [h.orth a b (Ne.symm hb), Matrix.kroneckerMap_zero_left]
      intro x
      exact zero_mul x)
    (fun ha => absurd (mem_univ a) ha), h.idem a] at h1
  exact eq_of_kronecker_eq_left (h.conjTranspose_mul_ne a) h1

end Proj

section Fams

variable {X : Type}

/-- A single unitary (or isometric) Kraus operator. -/
def unitFam (U : Matrix X X ℂ) : KFam X :=
  ⟨Unit, fun _ => U⟩

@[simp]
theorem unitFam_op (U : Matrix X X ℂ) (u : Unit) : (unitFam U).op u = U :=
  rfl

theorem app_unitFam [Fintype X] (U : Matrix X X ℂ) (ρ : Matrix X X ℂ) :
    (unitFam U).app ρ = U * ρ * Uᴴ := by
  change ∑ _u : Unit, U * ρ * Uᴴ = _
  rw [Fintype.sum_unique]

/-- **A unitary gate is a projective instrument.** -/
theorem isProj_unitFam [Fintype X] [DecidableEq X] [Nonempty X] {U : Matrix X X ℂ}
    (hU : Uᴴ * U = 1) : (unitFam U).IsProj where
  tp := by
    change ∑ _u : Unit, Uᴴ * U = 1
    rw [Fintype.sum_unique, hU]
  ne _ hU0 := by
    change U = 0 at hU0
    rw [hU0, Matrix.mul_zero] at hU
    exact one_ne_zero hU.symm
  orth _ _ hab := (hab rfl).elim

/-- The Kraus operator `|g x⟩⟨x|`. -/
def basisOp [DecidableEq X] (g : X → X) (x : X) : Matrix X X ℂ :=
  Matrix.of fun y z => if y = g x ∧ z = x then 1 else 0

/-- **The map of a classical function on basis states**: the Kraus operators `|g x⟩⟨x|`. It
dephases the register and applies `g` to the basis states: a preparation (constant `g`), a
measurement copying an outcome into a classical register, or any classical computation on dephased
registers. -/
def basisFam [Fintype X] [DecidableEq X] (g : X → X) : KFam X :=
  ⟨X, basisOp g⟩

theorem basisOp_conj_mul [Fintype X] [DecidableEq X] (g : X → X) (x : X) :
    (basisOp g x)ᴴ * basisOp g x = Matrix.of fun y z => if y = x ∧ z = x then 1 else 0 := by
  ext y z
  simp only [basisOp, Matrix.mul_apply, conjTranspose_apply, of_apply]
  rw [Finset.sum_eq_single (g x) (fun w _ hw => by simp [hw]) (fun h => absurd (mem_univ _) h)]
  by_cases hy : y = x <;> by_cases hz : z = x <;> simp [hy, hz]

/-- **A classical function on basis states is a projective instrument.** -/
theorem isProj_basisFam [Fintype X] [DecidableEq X] (g : X → X) : (basisFam g).IsProj where
  tp := by
    change ∑ x, (basisOp g x)ᴴ * basisOp g x = 1
    simp only [basisOp_conj_mul]
    ext y z
    simp only [Matrix.sum_apply, of_apply, Matrix.one_apply]
    by_cases hyz : y = z
    · subst hyz
      simp
    · simp only [hyz, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hy : y = x
      · subst hy
        simp [Ne.symm hyz]
      · simp [hy]
  ne x h0 := by
    change X at x
    have := congrFun (congrFun h0 (g x)) x
    change basisOp g x (g x) x = 0 at this
    simp [basisOp] at this
  orth x y hxy := by
    change X at x y
    change (basisOp g x)ᴴ * basisOp g x * ((basisOp g y)ᴴ * basisOp g y) = 0
    rw [basisOp_conj_mul, basisOp_conj_mul]
    ext u v
    simp only [Matrix.mul_apply, of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hw : w = y
    · subst hw
      have hwx : ¬ w = x := fun h => hxy h.symm
      simp [hwx]
    · simp [hw]

end Fams


/-! ### Ideal locations of a channel with an environment -/

section Ideal

variable {L R : Type}

open scoped Classical in
/-- **An ideal location of the channel `G` with an environment `R`** (Definitions 10.2, 10.3, with
a persistent environment): every Kraus operator of `K` is a Kraus operator `G (lab k)` of `G` times
an operator `A k` on the environment, and for every label `a` the environment operators labelled
`a` form a trace-preserving family. The environment may record the outcome of the instrument but
does not act on the register. -/
def IdealOn [Fintype R] [DecidableEq R] (G : KFam L) (K : KFam (L × R)) : Prop :=
  ∃ (lab : K.idx → G.idx) (A : K.idx → Matrix R R ℂ), (∀ k, K.op k = G.op (lab k) ⊗ₖ A k) ∧
    ∀ a, ∑ k with lab k = a, (A k)ᴴ * A k = 1

theorem sum_kronecker_left {ι : Type} (s : Finset ι) (M : ι → Matrix L L ℂ) (A : Matrix R R ℂ) :
    (∑ i ∈ s, M i) ⊗ₖ A = ∑ i ∈ s, M i ⊗ₖ A := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

/-- **An ideal location acts as its channel on the register**: `tr_R (K ρ) = G (tr_R ρ)` for every
state `ρ` of the register and the environment. -/
theorem IdealOn.ptr_app [Fintype L] [Fintype R] [DecidableEq R] {G : KFam L}
    {K : KFam (L × R)} (h : IdealOn G K) (X : Matrix (L × R) (L × R) ℂ) :
    partialTraceRight (K.app X) = G.app (partialTraceRight X) := by
  classical
  obtain ⟨lab, A, hK, hA⟩ := h
  have hk : ∀ k, partialTraceRight (K.op k * X * (K.op k)ᴴ) =
      G.op (lab k) * partialTraceRight (X * ((1 : Matrix L L ℂ) ⊗ₖ ((A k)ᴴ * A k))) *
        (G.op (lab k))ᴴ := by
    intro k
    have e1 : K.op k = (G.op (lab k) ⊗ₖ (1 : Matrix R R ℂ)) * ((1 : Matrix L L ℂ) ⊗ₖ A k) := by
      rw [hK k, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have e2 : K.op k * X * (K.op k)ᴴ = (G.op (lab k) ⊗ₖ (1 : Matrix R R ℂ)) *
        (((1 : Matrix L L ℂ) ⊗ₖ A k) * X * ((1 : Matrix L L ℂ) ⊗ₖ A k)ᴴ) *
          ((G.op (lab k))ᴴ ⊗ₖ (1 : Matrix R R ℂ)) := by
      rw [e1, conjTranspose_mul, conjTranspose_kronecker (G.op (lab k)), conjTranspose_one]
      simp only [Matrix.mul_assoc]
    rw [e2, partialTraceRight_kronecker_one_mul_mul,
      HilbertExRec.partialTraceRight_one_kronecker_conj]
  unfold app
  rw [HilbertExRec.partialTraceRight_sum]
  simp only [hk]
  rw [← Finset.sum_fiberwise univ lab]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hsum : ∑ k with lab k = a, G.op (lab k) *
      partialTraceRight (X * ((1 : Matrix L L ℂ) ⊗ₖ ((A k)ᴴ * A k))) * (G.op (lab k))ᴴ =
      G.op a * partialTraceRight (X * ((1 : Matrix L L ℂ) ⊗ₖ
        ∑ k with lab k = a, (A k)ᴴ * A k)) * (G.op a)ᴴ := by
    rw [HilbertExRec.kronecker_sum, Matrix.mul_sum, HilbertExRec.partialTraceRight_sum,
      Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.1 hk).2]
  rw [hsum, hA a, one_kronecker_one, Matrix.mul_one]

/-- **An ideal location of a trace-preserving channel is trace preserving.** -/
theorem IdealOn.isTP [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] {G : KFam L}
    {K : KFam (L × R)} (h : IdealOn G K) (hG : G.IsTP) : K.IsTP := by
  classical
  obtain ⟨lab, A, hK, hA⟩ := h
  unfold IsTP at hG ⊢
  simp only [hK, conjTranspose_kronecker, ← mul_kronecker_mul]
  rw [← Finset.sum_fiberwise univ lab]
  have hstep : ∀ a, ∑ k with lab k = a, ((G.op (lab k))ᴴ * G.op (lab k)) ⊗ₖ ((A k)ᴴ * A k) =
      ((G.op a)ᴴ * G.op a) ⊗ₖ (1 : Matrix R R ℂ) := by
    intro a
    calc ∑ k with lab k = a, ((G.op (lab k))ᴴ * G.op (lab k)) ⊗ₖ ((A k)ᴴ * A k)
        = ∑ k with lab k = a, ((G.op a)ᴴ * G.op a) ⊗ₖ ((A k)ᴴ * A k) :=
          Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2]
      _ = ((G.op a)ᴴ * G.op a) ⊗ₖ ∑ k with lab k = a, (A k)ᴴ * A k :=
          (HilbertExRec.kronecker_sum _ _ _).symm
      _ = _ := by convert rfl using 2; exact (hA a).symm
  rw [Finset.sum_congr rfl fun a _ => hstep a, ← sum_kronecker_left, hG, one_kronecker_one]

/-- The channel `G` on the register with the identity on the environment. -/
def extOne [DecidableEq R] (G : KFam L) : KFam (L × R) :=
  ⟨G.idx, fun a => G.op a ⊗ₖ (1 : Matrix R R ℂ)⟩

open scoped Classical in
theorem idealOn_extOne [Fintype R] [DecidableEq R] (G : KFam L) :
    IdealOn G (extOne (R := R) G) := by
  refine ⟨id, fun _ => 1, fun _ => rfl, fun a => ?_⟩
  simp only [id, conjTranspose_one, Matrix.one_mul, Finset.sum_filter]
  exact (Finset.sum_ite_eq' univ a _).trans (ite_eq_left_iff.2 fun h => absurd (mem_univ a) h)

end Ideal

end KFam

/-! ### Circuits with channel locations -/

/-- **A circuit whose locations are channels.** The locations are `0, 1, …, n + 1` in time order
on a register with basis `L`; the location `j` has an ideal action `gate j`, a projective
instrument (a unitary, a preparation, a measurement into a dephased classical register, a
classically controlled unitary, …). The register starts in `input`; at the end it is read in the
computational basis and post-processed by `read` (for classical registers, the readout of their
recorded outcomes). -/
structure ChCircuit (n : ℕ) (L Out : Type) [Fintype L] [DecidableEq L] where
  /-- The ideal action of each location. -/
  gate : Fin (n + 2) → KFam L
  /-- Ideal actions are projective instruments. -/
  gate_proj : ∀ j, (gate j).IsProj
  /-- The input state. -/
  input : L → ℂ
  input_norm : star input ⬝ᵥ input = 1
  /-- The classical post-processing of the final readout. -/
  read : L → Out

namespace ChCircuit

variable {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L] (C : ChCircuit n L Out)

/-- The unitary circuit with the same input and readout and identity gates: its realizations
confined to all locations are those of `C` without the ideality condition, and its readout is that
of `C`. -/
def shadow : StripCircuit n L Out where
  gate _ := 1
  gate_isometry _ := by rw [conjTranspose_one, Matrix.one_mul]
  input := C.input
  input_norm := C.input_norm
  read := C.read

/-- The channel of the location `m`, extended by the identity after the last location. -/
def gateN (m : ℕ) : KFam L :=
  if h : m < n + 2 then C.gate ⟨m, h⟩ else KFam.one

/-- The input state as a density matrix. -/
def inState : Matrix L L ℂ :=
  vecMulVec C.input (star C.input)

/-- **The ideal state** after the first `m` locations. -/
def idealState (m : ℕ) : Matrix L L ℂ :=
  (KFam.chain C.gateN 0 m).app C.inState

/-- **The ideal outcome distribution** of `C`. -/
def ideal [DecidableEq Out] (o : Out) : ℝ :=
  ∑ x with C.read x = o, (C.idealState (n + 2) x x).re

theorem idealState_succ (m : ℕ) : C.idealState (m + 1) = (C.gateN m).app (C.idealState m) := by
  rw [idealState, KFam.chain_succ, KFam.app_comp, zero_add]
  rfl

/-- **A realization of the noisy channel circuit confined to the fault path `F`**, with the
environment `R` (Definitions 10.2, 10.3, 14.1 with a persistent environment): an initial state of
the environment and a trace-preserving map at every location, which outside `F` is an ideal
location of the channel of the location. -/
structure Realization (R : Type) [Fintype R] [DecidableEq R] (F : Finset (Fin (n + 2))) where
  /-- The initial state of the environment. -/
  env : Matrix R R ℂ
  env_psd : env.PosSemidef
  env_trace : env.trace = 1
  /-- The map applied at each location. -/
  loc : Fin (n + 2) → KFam (L × R)
  loc_tp : ∀ j, (loc j).IsTP
  /-- Locations outside the fault path are ideal locations of their channels. -/
  loc_ideal : ∀ j ∉ F, KFam.IdealOn (C.gate j) (loc j)

namespace Realization

variable {C} {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}
  (r : C.Realization R F)

/-- The same maps as a realization of the shadow circuit with every location faulty. -/
def toShadow : C.shadow.Realization R univ where
  env := r.env
  env_psd := r.env_psd
  env_trace := r.env_trace
  loc := r.loc
  loc_tp := r.loc_tp
  loc_ideal j hj := absurd (mem_univ j) hj

/-- The state after the first `m` locations. -/
def state (m : ℕ) : Matrix (L × R) (L × R) ℂ :=
  r.toShadow.state m

/-- **The outcome distribution of the realization.** -/
def out [DecidableEq Out] (o : Out) : ℝ :=
  C.shadow.readout (r.state (n + 2)) o

theorem isProbDist_out [Fintype Out] [DecidableEq Out] : IsProbDist r.out :=
  r.toShadow.isProbDist_out

omit [DecidableEq R] in
/-- The readout of a state depends only on its reduced state on the register. -/
theorem readout_eq [DecidableEq Out] (ρ : Matrix (L × R) (L × R) ℂ) (o : Out) :
    C.shadow.readout ρ o = ∑ x with C.read x = o, (partialTraceRight ρ x x).re := by
  unfold StripCircuit.readout
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [partialTraceRight_apply, Complex.re_sum]

/-- **Without faults the reduced state on the register is the ideal state.** -/
theorem ptr_state_of_empty (r : C.Realization R ∅) :
    ∀ m, partialTraceRight (r.state m) = C.idealState m
  | 0 => by
    have h0 : r.state 0 = vecMulVec C.input (star C.input) ⊗ₖ r.env := by
      rw [state, StripCircuit.Realization.state, KFam.chain, KFam.app_one]
      rfl
    rw [h0, partialTraceRight_kronecker, r.env_trace, one_smul, idealState, KFam.chain,
      KFam.app_one]
    rfl
  | m + 1 => by
    rw [state, StripCircuit.Realization.state_succ, C.idealState_succ, ← ptr_state_of_empty r m]
    by_cases hm : m < n + 2
    · have hloc : r.toShadow.locN m = r.loc ⟨m, hm⟩ := by
        simp [StripCircuit.Realization.locN, hm]
        rfl
      have hgate : C.gateN m = C.gate ⟨m, hm⟩ := by simp [gateN, hm]
      rw [hloc, hgate]
      exact (r.loc_ideal ⟨m, hm⟩ (Finset.notMem_empty _)).ptr_app _
    · have hloc : r.toShadow.locN m = KFam.one := by simp [StripCircuit.Realization.locN, hm]
      have hgate : C.gateN m = KFam.one := by simp [gateN, hm]
      rw [hloc, hgate, KFam.app_one, KFam.app_one]
      rfl

/-- **Without faults the realization has the ideal outcome distribution.** -/
theorem out_eq_ideal_of_empty [DecidableEq Out] (r : C.Realization R ∅) : r.out = C.ideal := by
  funext o
  rw [out, readout_eq, ideal, ptr_state_of_empty r]

theorem out_eq_ideal_of_eq_empty [DecidableEq Out] (r : C.Realization R F) (h : F = ∅) :
    r.out = C.ideal := by
  subst h
  exact r.out_eq_ideal_of_empty

end Realization

/-- A fault-free realization: the environment in a pure state, untouched. -/
def trivialRealization (R : Type) [Fintype R] [DecidableEq R] (e₀ : R) : C.Realization R ∅ where
  env := vecMulVec (Pi.single e₀ 1) (star (Pi.single e₀ 1))
  env_psd := posSemidef_vecMulVec_self_star _
  env_trace := by simp [trace, vecMulVec_apply, Pi.single_apply]
  loc j := KFam.extOne (C.gate j)
  loc_tp j := (KFam.idealOn_extOne _).isTP (C.gate_proj j).tp
  loc_ideal j _ := KFam.idealOn_extOne _

theorem isProbDist_ideal [Fintype Out] [DecidableEq Out] : IsProbDist C.ideal := by
  have h := (C.trivialRealization Unit ()).isProbDist_out
  rwa [Realization.out_eq_ideal_of_empty] at h

/-! ### Block-local faults -/

section Local

variable {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  (C : ChCircuit n (B → Lb) Out) (blk : Fin (n + 2) → Finset B)

/-- The Kraus operators of the ideal channel of every location act on the blocks of the
location. -/
def GateLocal : Prop :=
  ∀ j a, ManyBody.IsSupportedOn (X := fun _ : B => Lb) ((C.gate j).op a) (blk j)

/-- **A realization of `C` with block-local faults** (Definitions 10.2, 10.3 and 14.1 with a
persistent environment per block): every location, faulty or not, acts only on its blocks and
their environments. -/
structure LocalRealization (Eb : Type) [Fintype Eb] [DecidableEq Eb]
    (F : Finset (Fin (n + 2))) extends C.Realization (B → Eb) F where
  /-- Every location acts on its blocks and their environments only. -/
  loc_local : ∀ j k, HilbertMB.IsBlockLocal ((loc j).op k) (blk j)

/-- **A realization of `C` with block-local faults and an environment of any type.** -/
structure AnyLocalRealization (F : Finset (Fin (n + 2))) : Type 1 where
  /-- The environment of a block. -/
  Eb : Type
  [instFintype : Fintype Eb]
  [instDecEq : DecidableEq Eb]
  /-- The realization. -/
  real : C.LocalRealization blk Eb F

attribute [instance] AnyLocalRealization.instFintype AnyLocalRealization.instDecEq

/-- **The noisy channel circuit `C` with block-local faults** and environments of any type, as a
`NoisyCircuit`. -/
noncomputable def noisyLocalAny [Fintype Out] [DecidableEq Out] :
    NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out where
  Real F := C.AnyLocalRealization blk F
  out r := r.real.toRealization.out
  ideal := C.ideal
  isProbDist_out r := r.real.toRealization.isProbDist_out
  isProbDist_ideal := C.isProbDist_ideal
  out_empty r := r.real.toRealization.out_eq_ideal_of_empty

/-- A realization with a fixed environment as a realization with an environment of any type. -/
def LocalRealization.toAny {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset (Fin (n + 2))}
    (r : C.LocalRealization blk Eb F) : C.AnyLocalRealization blk F :=
  ⟨Eb, r⟩

variable {C blk}

/-- **Fault-free realizations with block-local faults exist** when the ideal channels act on the
blocks of their locations. -/
def trivialLocalRealization (hgate : C.GateLocal blk) (Eb : Type) [Fintype Eb] [DecidableEq Eb]
    (e₀ : B → Eb) : C.LocalRealization blk Eb ∅ :=
  { C.trivialRealization (B → Eb) e₀ with
    loc_local := fun j a =>
      HilbertMB.isBlockLocal_kronecker (hgate j a) (ManyBody.isSupportedOn_one _) }

end Local

end ChCircuit

/-! ### Unitary circuits as channel circuits -/

namespace StripCircuit

variable {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L] (C : StripCircuit n L Out)

/-- **A unitary circuit as a channel circuit**: every gate is a single Kraus operator. -/
def toCh : ChCircuit n L Out where
  gate j := KFam.unitFam (C.gate j)
  gate_proj j := by
    have := C.nonempty_of_input
    exact KFam.isProj_unitFam (C.gate_isometry j)
  input := C.input
  input_norm := C.input_norm
  read := C.read

theorem toCh_idealState : ∀ m,
    C.toCh.idealState m = vecMulVec (C.idealVec m) (star (C.idealVec m))
  | 0 => by
    rw [ChCircuit.idealState, KFam.chain, KFam.app_one]
    rfl
  | m + 1 => by
    rw [ChCircuit.idealState_succ, toCh_idealState m, idealVec]
    by_cases hm : m < n + 2
    · have hg : C.toCh.gateN m = KFam.unitFam (C.gate ⟨m, hm⟩) := by
        simp [ChCircuit.gateN, hm]
        rfl
      have hg' : C.gateN m = C.gate ⟨m, hm⟩ := by simp [gateN, hm]
      rw [hg, hg', KFam.app_unitFam, mul_vecMulVec, vecMulVec_mul, star_mulVec]
    · have hg : C.toCh.gateN m = KFam.one := by simp [ChCircuit.gateN, hm]
      have hg' : C.gateN m = 1 := by simp [gateN, hm]
      rw [hg, hg', KFam.app_one, one_mulVec]

/-- **The channel circuit of a unitary circuit has its ideal outcome distribution.** -/
theorem toCh_ideal [DecidableEq Out] : C.toCh.ideal = C.ideal := by
  funext o
  rw [ChCircuit.ideal, toCh_idealState, ideal]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

variable {C} {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}

open scoped Classical in
/-- An ideal location `gate ⊗ A` of a trace-preserving map is an ideal location of the channel. -/
theorem idealOn_of_kronecker (r : C.Realization R F) {j : Fin (n + 2)} (hj : j ∉ F) :
    KFam.IdealOn (KFam.unitFam (C.gate j)) (r.loc j) := by
  have := C.nonempty_of_input
  choose A hA using r.loc_ideal j hj
  refine ⟨fun _ => (), A, hA, fun u => ?_⟩
  have hTP := r.loc_tp j
  unfold KFam.IsTP at hTP
  simp only [hA, conjTranspose_kronecker, ← mul_kronecker_mul, C.gate_isometry] at hTP
  rw [← HilbertExRec.kronecker_sum] at hTP
  rw [Finset.sum_filter]
  refine (Finset.sum_congr (g := fun k => (A k)ᴴ * A k) rfl fun k _ => ?_).trans ?_
  · split_ifs with h
    · rfl
    · exact absurd rfl h
  exact HilbertExRec.eq_of_one_kronecker_eq (L := L) (hTP.trans (one_kronecker_one).symm)

/-- **A realization of a unitary circuit is a realization of its channel circuit.** -/
def Realization.toCh (r : C.Realization R F) : C.toCh.Realization R F where
  env := r.env
  env_psd := r.env_psd
  env_trace := r.env_trace
  loc := r.loc
  loc_tp := r.loc_tp
  loc_ideal _ hj := idealOn_of_kronecker r hj

theorem Realization.toCh_out [DecidableEq Out] (r : C.Realization R F) : r.toCh.out = r.out :=
  rfl

end StripCircuit

namespace ChCircuit

variable {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L] {C : StripCircuit n L Out}
  {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}

/-- **A realization of the channel circuit of a unitary circuit is a realization of the unitary
circuit.** -/
def Realization.ofToCh (r : C.toCh.Realization R F) : C.Realization R F where
  env := r.env
  env_psd := r.env_psd
  env_trace := r.env_trace
  loc := r.loc
  loc_tp := r.loc_tp
  loc_ideal j hj k := by
    obtain ⟨lab, A, hK, -⟩ := r.loc_ideal j hj
    exact ⟨A k, hK k⟩

theorem Realization.ofToCh_out [DecidableEq Out] (r : C.toCh.Realization R F) :
    r.ofToCh.out = r.out :=
  rfl

variable {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {C : StripCircuit n (B → Lb) Out} {blk : Fin (n + 2) → Finset B}

/-- Block-local realizations of a unitary circuit and of its channel circuit correspond. -/
def AnyLocalRealization.ofToCh (r : C.toCh.AnyLocalRealization blk F) :
    C.AnyLocalRealization blk F :=
  ⟨r.Eb, { r.real.toRealization.ofToCh with loc_local := r.real.loc_local }⟩

end ChCircuit

namespace StripCircuit

variable {n : ℕ} {Out : Type} {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb]
  [DecidableEq Lb] {C : StripCircuit n (B → Lb) Out} {blk : Fin (n + 2) → Finset B}
  {F : Finset (Fin (n + 2))}

/-- A block-local realization of a unitary circuit as one of its channel circuit. -/
def AnyLocalRealization.toCh (r : C.AnyLocalRealization blk F) :
    C.toCh.AnyLocalRealization blk F :=
  ⟨r.Eb, { r.real.toRealization.toCh with loc_local := r.real.loc_local }⟩

end StripCircuit

end HilbertStrip

/-! ### One level of a tower of channel circuits, and the multi-level threshold -/

namespace HilbertMB

open HilbertStrip

section Level

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk Le Lg : Type} [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg]

/-- **One level of a tower of channel circuits** (Gottesman, Section 14.3 and Definition 10.5):
the locations of `C'` are locations of an `FT(C)` laid out by `Λ` (`e`, injective), and every
realization of `C'` with block-local faults confined to `F'` has the outcome distribution of a
realization of `C` with block-local faults confined to the bad locations of `F'` (Procedure 14.1
for at most `t` faults per exRec). This is the conclusion of Lemma 14.5 with the closure of the
noise class; `FTQCLean.FT.ExRec.HilbertChannelLevel` derives it from the gadget properties. -/
structure ChLevel {n' : ℕ} {B' Lb' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb']
    [DecidableEq Lb'] (C' : ChCircuit n' (B' → Lb') Out) (blk' : Fin (n' + 2) → Finset B')
    (C : ChCircuit n (B → Lb) Out) (Λ : Layout n B Lk) (t : ℕ) (Le Lg : Type) [Fintype Le]
    [DecidableEq Le] [Fintype Lg] [DecidableEq Lg] where
  /-- The location of `FT(C)` of each location of `C'`. -/
  e : Fin (n' + 2) ↪ Site n Lk Le Lg
  /-- Lemma 14.5 into block-local noise. -/
  sim : ∀ {F' : Finset (Fin (n' + 2))} (r : C'.AnyLocalRealization blk' F'),
    ∃ r0 : C.AnyLocalRealization Λ.blk
      (Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) (F'.map e)),
      r0.real.toRealization.out = r.real.toRealization.out

namespace ChLevel

variable {n' : ℕ} {B' Lb' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  {C' : ChCircuit n' (B' → Lb') Out} {blk' : Fin (n' + 2) → Finset B'}
  {C : ChCircuit n (B → Lb) Out} {Λ : Layout n B Lk} {t : ℕ}

/-- The locations of `C'` in the exRec of the location `j` of `C`. -/
def exRecPre (H : ChLevel C' blk' C Λ t Le Lg) (j : Fin (n + 2)) : Finset (Fin (n' + 2)) :=
  univ.filter fun x => H.e x ∈ Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false

omit [Fintype Out] in
theorem card_exRecPre_le (H : ChLevel C' blk' C Λ t Le Lg) (j : Fin (n + 2)) :
    #(H.exRecPre j) ≤ #(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) :=
  card_le_card_of_injOn H.e (fun _ hx => (mem_filter.1 hx).2) H.e.injective.injOn

/-- **The level reduction of one level of a tower of channel circuits** (Gottesman, Lemma 14.5,
Theorem 14.6, Procedure 14.1): the noisy `C'` with block-local faults reduces to the noisy `C`
with block-local faults; the malignant sets of a location of `C` are the sets of `t + 1`
locations of `C'` in its exRec. -/
noncomputable def levelReduction (H : ChLevel C' blk' C Λ t Le Lg) :
    LevelReduction (C'.noisyLocalAny blk') (C.noisyLocalAny Λ.blk) where
  bad F' := Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) (F'.map H.e)
  malignant j := (H.exRecPre j).powersetCard (t + 1)
  sim r := H.sim r
  exists_disjoint_witness F' := by
    obtain ⟨g, hg, hd⟩ := Λ.W.exists_disjoint_witness_full (Le := Le) (Lg := fun _ => Lg)
      (t := t) (F'.map H.e)
    refine ⟨fun j => F'.filter fun x => H.e x ∈ g j, fun j hj => ⟨?_, filter_subset _ _⟩,
      fun j hj j' hj' hne => ?_⟩
    · obtain ⟨hgm, hgs⟩ := hg j hj
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 hgm
      have hmap : (F'.filter fun x => H.e x ∈ g j).map H.e = g j := by
        ext y
        simp only [mem_map, mem_filter]
        constructor
        · rintro ⟨x, ⟨-, hx⟩, rfl⟩
          exact hx
        · intro hy
          obtain ⟨x, hx, rfl⟩ := mem_map.1 (hgs hy)
          exact ⟨x, ⟨hx, hy⟩, rfl⟩
      refine mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩
      · exact mem_filter.2 ⟨mem_univ _, hsub (mem_filter.1 hx).2⟩
      · rw [← card_map H.e, hmap, hcard]
    · rw [disjoint_left]
      intro x hx hx'
      exact disjoint_left.1 (hd j hj j' hj' hne) (mem_filter.1 hx).2 (mem_filter.1 hx').2

theorem malignant_subset (H : ChLevel C' blk' C Λ t Le Lg) (j : Fin (n + 2)) :
    H.levelReduction.malignant j ⊆ (H.exRecPre j).powersetCard (t + 1) :=
  subset_rfl

omit [DecidableEq Lk] in
/-- **One level of the threshold theorem for channel circuits** (Gottesman, Theorem 14.6,
eq. (14.49)). -/
theorem levelReduces (H : ChLevel C' blk' C Λ t Le Lg) {A : ℕ}
    (hA : ∀ j, #(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) ≤ A)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (C'.noisyLocalAny blk') (C.noisyLocalAny Λ.blk) q
      (A.choose (t + 1) * q ^ (t + 1)) := by
  classical
  exact H.levelReduction.levelReduces_choose H.exRecPre H.malignant_subset
    (fun j => (H.card_exRecPre_le j).trans (hA j)) hq

/-- **Every level of a unitary tower is a level of the channel tower.** -/
noncomputable def ofHilbertLevel {C' : StripCircuit n' (B' → Lb') Out}
    {C : StripCircuit n (B → Lb) Out} (H : HilbertLevel C' blk' C Λ t Le Lg) :
    ChLevel C'.toCh blk' C.toCh Λ t Le Lg where
  e := H.e
  sim r := by
    obtain ⟨r0, h0⟩ := H.levelReduction.sim (ChCircuit.AnyLocalRealization.ofToCh r)
    exact ⟨StripCircuit.AnyLocalRealization.toCh r0, h0⟩

end ChLevel

end Level

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {n : ℕ → ℕ} {B Lb Lk Le Lg : ℕ → Type}
  [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] [∀ k, Fintype (Lb k)] [∀ k, DecidableEq (Lb k)]
  [∀ k, Fintype (Lk k)] [∀ k, Fintype (Le k)] [∀ k, DecidableEq (Le k)]
  [∀ k, Fintype (Lg k)] [∀ k, DecidableEq (Lg k)]
  [∀ k, DecidableEq (Lk k)]

omit [∀ k, DecidableEq (Lk k)] in
/-- **Theorem 10.4 for circuits with channel locations under arbitrary block-local CP faults,
multi-level, from one-level compilation data** (Gottesman, Theorem 10.4 with Definitions 10.2,
10.3, Theorem 14.7 and eq. (14.50)). Let `C k` be channel circuits (measurements, preparations,
classically controlled gates) laid out in blocks `Λ k`, each level `C (k + 1)` with block-local
faults simulating `C k` (`ChLevel`) for at most `t ≥ 1` faults per exRec, with exRecs of at most
`A ≥ t + 1` locations. Then the tower of the noisy `C k` with arbitrary block-local CP faults
tolerates every rate below `A.choose (t + 1) ^ (-1 / t)`. -/
theorem toleratesRate_chTower (C : ∀ k, ChCircuit (n k) (B k → Lb k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k)) {t : ℕ}
    (H : ∀ k, ChLevel (C (k + 1)) (Λ (k + 1)).blk (C k) (Λ k) t (Le k) (Lg k))
    (ht : t ≠ 0) {A : ℕ} (hAt : t + 1 ≤ A)
    (hA : ∀ k j, #((Λ k).W.exRec (Le := Le k) (Lg := fun _ => Lg k) j fun _ => false) ≤ A)
    (I : Type*) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < thresholdRate (A.choose (t + 1)) t) :
    ToleratesRate I (fun k => (C k).noisyLocalAny (Λ k).blk) p := by
  classical
  exact toleratesRate_of_lt_thresholdRate _ (fun k => (H k).levelReduction) ht hAt
    (fun k => (H k).exRecPre) (fun k => (H k).malignant_subset)
    (fun k j => ((H k).card_exRecPre_le j).trans (hA k j)) hp0 hp

omit [∀ k, DecidableEq (Lk k)] in
/-- **The accuracy of the level `l`** of a tower of channel circuits under arbitrary block-local
CP faults below the threshold (Gottesman, Theorem 14.7, eq. (14.57)). -/
theorem statDist_le_chTower (C : ∀ k, ChCircuit (n k) (B k → Lb k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k)) {t : ℕ}
    (H : ∀ k, ChLevel (C (k + 1)) (Λ (k + 1)).blk (C k) (Λ k) t (Le k) (Lg k))
    (ht : t ≠ 0) {A : ℕ} (hAt : t + 1 ≤ A)
    (hA : ∀ k j, #((Λ k).W.exRec (Le := Le k) (Lg := fun _ => Lg k) j fun _ => false) ≤ A)
    {I : Type*} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ thresholdRate (A.choose (t + 1)) t) (l : ℕ)
    (ν : AdvNoise ((C l).noisyLocalAny (Λ l).blk) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (C 0).ideal ≤ (n 0 + 2 : ℕ) *
      (thresholdRate (A.choose (t + 1)) t * (p / thresholdRate (A.choose (t + 1)) t) ^
        ((t + 1) ^ l)) := by
  classical
  have h := tvDist_le_thresholdRate_pow_of_exRecs (fun k => (C k).noisyLocalAny (Λ k).blk)
    (fun k => (H k).levelReduction) ht hAt (fun k => (H k).exRecPre)
    (fun k => (H k).malignant_subset) (fun k j => ((H k).card_exRecPre_le j).trans (hA k j))
    hp0 hp l ν hν
  rw [Fintype.card_fin] at h
  exact h

end Tower

/-! ### Non-vacuity: the depth-one Steane tower as a tower of channel circuits -/

namespace DepthOne

variable {Out : Type} [Fintype Out] [DecidableEq Out] {B : Type} [Fintype B] [DecidableEq B]
  {n : ℕ}

/-- **Theorem 10.4 for channel circuits, instance with a nontrivial readout**: the tower of Steane
compilations of a depth-one circuit of idles and `CNOT`s, as channel circuits, tolerates every
rate below `1 / 21` under arbitrary block-local CP faults. -/
theorem toleratesRate_towerSpecCh [Nonempty B] (D : DSpec B n Out) (I : Type) [Fintype I]
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1 / 21) :
    ToleratesRate I (fun k => (towerSpec D k).circuit.toCh.noisyLocalAny
      (Layout.ofUses (towerSpec D k).blk).blk) p :=
  toleratesRate_chTower (Lb := fun _ => Fin 1 → F2) (Le := fun _ => Empty)
    (Lg := fun _ => Fin 7) (fun k => (towerSpec D k).circuit.toCh)
    (fun k => Layout.ofUses (towerSpec D k).blk)
    (fun k => ChLevel.ofHilbertLevel (towerSpec D k).hilbertLevel)
    one_ne_zero (by norm_num) (card_exRec_towerSpec_le D) I hp0 (thresholdRate_seven ▸ hp)

end DepthOne

end HilbertMB
