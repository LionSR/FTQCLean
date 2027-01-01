/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.ViewClassRouted
import FTQCLean.FT.Generic.Compiled.CompileBase
import FTQCLean.FT.Gadget.Hilbert.Lift
import QICLean.Analysis.Real.ComplexSqrt

/-!
# Pauli faults suffice, with a persistent environment shared by all locations

Gottesman, Section 14.3.3 (p. 252), says that to decide whether a set of locations of an exRec is
benign it suffices to consider Pauli errors, including the identity, at those locations: by the
argument of Theorem 10.3 a set benign for Pauli errors is benign for general errors, even when
the adversary interacts the faulty locations with a persistent ancilla, possibly entangled with
the input. This file proves the operator form of that argument for the circuits with a classical
memory (`HilbertStrip.CMCircuit`) and the noise of Definition 14.1 with one environment shared by
all locations (`CMCircuit.noisySharedM`; `CMCircuit.noisySharedAny` when the qubits of a location
do not depend on the memory).

Fix a list `l` of locations, the memory `m` before it and the outcomes `o` reported along it. A
**branch** (`CMCircuit.branchSet F T l m o`) is a product over `l`, in time order, of the
operator `Y · G_x(q)` at a location `x` of the fault path `F`, for a member `Y` of a set
`T x m` spanning the operators on the blocks of `x` at the memory `m` before it (the Pauli
operators of those qubits, which the memory may choose, `CMCircuit.regCondM`) and any outcome `q`
of the ideal instrument, and of the operator `G_x(o_x)` of the reported outcome at every other
location. The ideal instrument `G_x` is the one the memory selects. A branch is the operator of a
Pauli fault pattern with record flips: `q` is the outcome the qubits give, the location reports
`o_x`. A path of a realization of the noise is a choice of one Kraus operator per location; its
operator `pOp l m p` acts on the register and the environment.

* `CMCircuit.ViewRealization.pOp_mem_span_branch`: the operator of every path of a realization
  confined to `F` lies in the span of the operators `t ⊗ E`, `t` a branch with the outcomes
  reported along the path and `E` any operator on the environment.
* `CMCircuit.ViewRealization.pOp_mem_of_branch`: hence a property of path operators that is a
  subspace for each sequence of reported outcomes holds for every realization once it holds for
  every `t ⊗ E` (**Pauli faults suffice**).
* `CMCircuit.ViewRealization.exists_kron_of_branch`: the case used for exRecs. If, after a linear
  map `f` (a \*-decoder and an input filter), every `t ⊗ E` is the operator `g o` of the reported
  outcomes on the logical register times some operator on the syndromes and environment, then so
  is every path operator of every realization. This is the Kraus form of correctness consumed by
  `HilbertStrip.CMCircuit.goodLoc_ofKraus`.
* `CMCircuit.ViewRealization.exists_kron_of_pauliBranch`: the same with the Pauli operators of the
  qubits of the blocks.
* `CMCircuit.ViewRealization.map_pOp_eq_zero_of_branch`,
  `CMCircuit.ViewRealization.map_pOp_eq_zero_of_pauliBranch`: a linear identity of the branches,
  such as the preservation of a filter, holds for every path operator.

## The hypothesis must be the Kraus form

Correctness of an exRec in Definition 14.6 is an identity of operators, branch by branch, between
the decoded rectangle and the ideal location times an operator on the syndromes. That is a linear
condition on each path operator, so it passes from the Pauli branches to their combinations. A
property of the *outcome law* alone is not linear, and it does not pass. `PauliLift.lawFault` is
an example: a qubit in `|+⟩` measured in the `Z` basis reports each outcome with probability one
half under every Pauli fault at the measurement and every flip of its record, but the faulty
measurement with the Kraus operators `(K₀ + X K₁)/√2`, `(K₁ - X K₀)/√2`, combinations of Pauli
branches, reports `0` with certainty (`PauliLift.law_pauli`, `PauliLift.law_lawFault`). In the
Kraus form the branch `X K₁` reporting `0` is not `K₀` times an operator on the environment, so
the location is malignant there too.

At the input of a measurement in its own basis the Kraus form allows a logical operator that
commutes with the measured observable: `K_m Z = (-1)^m K_m` for the `Z` measurement. The phase
depends on the outcome, and so may the operator on the environment in an ideal location
(`HilbertStrip.IdealCM`): an ideal measurement may tell the environment its outcome. A controlled
logical `Z` from the environment just before a `Z` measurement is therefore an ideal location in
this model, and the Pauli branch `Z` there need not be counted as a logical fault.

## What this does not give

The results here are about the operators of paths through a list of locations. To conclude that a
set of locations is benign in the sense of `HilbertMB.SegLevel.EMalAt` one also needs decoders of
the code for which the Pauli branches have the Kraus form; the classical Pauli-frame models of the
threshold proofs (`CSSTower.SelectCircuit.noisy`) do not supply them. Lemma 14.5, the assembly of
the correct exRecs into a simulation, is a separate step, and with one environment shared by the
EC gadgets of different blocks it fails (`Env146.readout_bookState_ne_ftState`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.1, Corollary 10.2, Theorem 10.3, Definition 14.1, Definitions 14.6–14.8
and Section 14.3.3 (p. 252); P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218,
§5.
-/

open Finset Matrix
open scoped Kronecker Pointwise

namespace HilbertStrip

namespace CMCircuit

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L] (C : CMCircuit n L M Out)

/-- **The branches of a list of locations** (Gottesman, Corollary 10.2 and Section 14.3.3), the
memory being `m` before the first location and the outcomes `o` being reported along the list:
the products, in time order, of an operator `Y · G_x(q)` at every location `x` of `F`, for a
member `Y` of `T x m` and any outcome `q`, and of `G_x(o_x)` at every other location, where `G_x`
is the instrument selected by the memory `m` before `x`. With the Pauli operators of the qubits
of `x` at the memory `m` for `T x m`, these are the operators of the Pauli fault patterns on `F`
with record flips; the qubits may be chosen by the memory (`CMCircuit.regCondM`). -/
def branchSet (F : Finset (Fin (n + 2))) (T : Fin (n + 2) → M → Set (Matrix L L ℂ)) :
    ∀ l : List (Fin (n + 2)), M → C.OPath l → Set (Matrix L L ℂ)
  | [], _, _ => {1}
  | x :: l, m, o => {X | ∃ t ∈ branchSet F T l (C.upd x m o.1) o.2,
      (x ∈ F ∧ ∃ Y ∈ T x m, ∃ q, X = t * (Y * C.gate x m q)) ∨
        (x ∉ F ∧ X = t * C.gate x m o.1)}

/-- The operators `t ⊗ E` for a branch `t` and an operator `E` on the environment. -/
def branchKron (F : Finset (Fin (n + 2))) (T : Fin (n + 2) → M → Set (Matrix L L ℂ)) (R : Type)
    (l : List (Fin (n + 2))) (m : M) (o : C.OPath l) : Set (Matrix (L × R) (L × R) ℂ) :=
  {X | ∃ t ∈ C.branchSet F T l m o, ∃ E : Matrix R R ℂ, X = t ⊗ₖ E}

end CMCircuit

end HilbertStrip

namespace PauliLift

/-- An operator on a register and an environment as a sum of its slices between two states of
the environment, tensored with matrix units. -/
theorem eq_sum_slice_kronecker {L R : Type} [Fintype R] [DecidableEq R]
    (K : Matrix (L × R) (L × R) ℂ) :
    K = ∑ u, ∑ u', Matrix.of (fun σ τ => K (σ, u) (τ, u')) ⊗ₖ Matrix.single u u' (1 : ℂ) := by
  ext ⟨σ, u⟩ ⟨τ, u'⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single u (fun b _ hb => ?_) (by simp)]
  · rw [Matrix.sum_apply, Finset.sum_eq_single u' (fun b _ hb => ?_) (by simp)]
    · simp [kroneckerMap_apply]
    · simp [kroneckerMap_apply, hb]
  · rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun c _ => by simp [kroneckerMap_apply, hb]

/-- `A ⊗ E` lies in the span of the `a ⊗ E'`, `a ∈ s`, when `A` lies in the span of `s`. -/
theorem kronecker_mem_span {L R : Type} {s : Set (Matrix L L ℂ)} {A : Matrix L L ℂ}
    (hA : A ∈ Submodule.span ℂ s) (E : Matrix R R ℂ) :
    A ⊗ₖ E ∈ Submodule.span ℂ {X | ∃ a ∈ s, ∃ E' : Matrix R R ℂ, X = a ⊗ₖ E'} := by
  induction hA using Submodule.span_induction with
  | mem a ha => exact Submodule.subset_span ⟨a, ha, E, rfl⟩
  | zero => rw [zero_kronecker]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_kronecker]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_kronecker]; exact Submodule.smul_mem _ c ha

/-- `A * g` lies in the span of the `a * g`, `a ∈ s`, when `A` lies in the span of `s`. -/
theorem mul_mem_span {L : Type} [Fintype L] {s : Set (Matrix L L ℂ)} {A : Matrix L L ℂ}
    (hA : A ∈ Submodule.span ℂ s)
    (g : Matrix L L ℂ) : A * g ∈ Submodule.span ℂ {X | ∃ a ∈ s, X = a * g} := by
  induction hA using Submodule.span_induction with
  | mem a ha => exact Submodule.subset_span ⟨a, ha, rfl⟩
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [Matrix.add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c ha

/-- A product of two members of spans of sets lies in the span of the products. -/
theorem mul_mem_span_mul {X : Type} [Fintype X] {s t : Set (Matrix X X ℂ)}
    {A B : Matrix X X ℂ} (hA : A ∈ Submodule.span ℂ s) (hB : B ∈ Submodule.span ℂ t) :
    A * B ∈ Submodule.span ℂ (s * t) := by
  classical
  rw [← Submodule.span_mul_span]
  exact Submodule.mul_mem_mul hA hB

/-- **The Kraus form of correctness** (Gottesman, Definition 14.6 in decoded coordinates): the
operators `X` that the linear map `f` sends to `g ⊗ Z` for some operator `Z`. They form a
subspace. -/
def kronForm {V A S : Type} [AddCommGroup V] [Module ℂ V]
    (f : V →ₗ[ℂ] Matrix (A × S) (A × S) ℂ) (g : Matrix A A ℂ) : Submodule ℂ V where
  carrier := {X | ∃ Z : Matrix S S ℂ, f X = g ⊗ₖ Z}
  add_mem' := by
    rintro X Y ⟨Z, hZ⟩ ⟨Z', hZ'⟩
    exact ⟨Z + Z', by rw [map_add, hZ, hZ', kronecker_add]⟩
  zero_mem' := ⟨0, by rw [map_zero, kronecker_zero]⟩
  smul_mem' := by
    rintro c X ⟨Z, hZ⟩
    exact ⟨c • Z, by rw [map_smul, hZ, kronecker_smul]⟩

/-- The Pauli matrices of the qubits of `S`. -/
noncomputable def pauliMats {Q : Type} [Fintype Q] [DecidableEq Q] (S : Finset Q) :
    Set (Matrix (Q → F2) (Q → F2) ℂ) :=
  Pauli.toMatrix '' {P : Pauli Q | P.support ⊆ S}

/-- The Pauli matrices of the qubits of `S` span the operators on `S` (Gottesman,
Corollary 2.5). -/
theorem mem_span_pauliMats {Q : Type} [Fintype Q] [DecidableEq Q] {S : Finset Q}
    {X : Matrix (Q → F2) (Q → F2) ℂ} (hX : X.IsSupportedOn S) :
    X ∈ Submodule.span ℂ (pauliMats S) :=
  LocGadget.isSupportedOn_mem_span_pauli hX

end PauliLift

namespace HilbertStrip

namespace CMCircuit

open PauliLift

section Local

variable {n : ℕ} {M Out : Type} {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb]
  [DecidableEq Lb] {C : CMCircuit n (B → Lb) M Out} {blk : Fin (n + 2) → M → Finset B}

/-- **A faulty location is a combination of branches** (Gottesman, Corollary 10.2 and
Theorem 10.3): a Kraus operator `K` of a location `x` at the memory `m` whose slices between
states of the environment act on the blocks `S` on which the selected instrument acts is a
combination of the operators `(Y · G_x(q)) ⊗ E`, `Y` in a set spanning the operators on these
blocks. -/
theorem mem_span_branch_of_slices {R : Type} [Finite R] {T : Set (Matrix (B → Lb) (B → Lb) ℂ)}
    {x : Fin (n + 2)} {m : M} {S : Finset B}
    (hT : ∀ X : Matrix (B → Lb) (B → Lb) ℂ, X.IsSupportedOn S → X ∈ Submodule.span ℂ T)
    (hgate : ∀ q, Matrix.IsSupportedOn (X := fun _ : B => Lb) (C.gate x m q) S)
    {K : Matrix ((B → Lb) × R) ((B → Lb) × R) ℂ}
    (hK : ∀ u u' : R,
      Matrix.IsSupportedOn (X := fun _ : B => Lb) (fun σ τ => K (σ, u) (τ, u')) S) :
    K ∈ Submodule.span ℂ {X | ∃ a ∈ {Z | ∃ Y ∈ T, ∃ q, Z = Y * C.gate x m q},
      ∃ E : Matrix R R ℂ, X = a ⊗ₖ E} := by
  classical
  have := Fintype.ofFinite R
  rw [eq_sum_slice_kronecker K]
  refine Submodule.sum_mem _ fun u _ => Submodule.sum_mem _ fun u' _ => ?_
  refine kronecker_mem_span ?_ _
  set Z : Matrix (B → Lb) (B → Lb) ℂ := Matrix.of fun σ τ => K (σ, u) (τ, u')
  have htp : ∑ q, (C.gate x m q)ᴴ * C.gate x m q = 1 := (C.gate_proj x m).tp
  have hZ : Z = ∑ q, Z * (C.gate x m q)ᴴ * C.gate x m q := by
    rw [← Finset.sum_congr rfl fun q _ => (Matrix.mul_assoc Z _ _).symm, ← Matrix.mul_sum, htp,
      Matrix.mul_one]
  rw [hZ]
  refine Submodule.sum_mem _ fun q _ => ?_
  have h1 : Z * (C.gate x m q)ᴴ ∈ Submodule.span ℂ T :=
    hT _ ((hK u u').mul (hgate q).conjTranspose)
  refine Submodule.span_mono ?_ (mul_mem_span h1 (C.gate x m q))
  rintro _ ⟨Y, hY, rfl⟩
  exact ⟨Y, hY, q, rfl⟩

namespace ViewRealization

variable {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}
  {T : Fin (n + 2) → M → Set (Matrix (B → Lb) (B → Lb) ℂ)}

/-- **Every path operator of a realization of Definition 14.1 is a combination of branches**
(Gottesman, Theorem 10.3 and Section 14.3.3): for a realization confined to `F` in which every
location acts, between any two states of the shared environment, on the blocks chosen by the
memory only (the class `CMCircuit.noisySharedM`, and `CMCircuit.noisySharedAny` for blocks that
do not depend on the memory), the operator of every path through a list of locations lies in the
span of the operators `t ⊗ E`, `t` a branch with the outcomes reported along the path. -/
theorem pOp_mem_span_branch (r : C.ViewRealization R univ)
    (hr : r.Meets F (C.idealCond R) (C.regCondM blk R)) (hgate : C.GateLocalM blk)
    (hT : ∀ x m, ∀ X : Matrix (B → Lb) (B → Lb) ℂ, X.IsSupportedOn (blk x m) →
      X ∈ Submodule.span ℂ (T x m)) :
    ∀ (l : List (Fin (n + 2))) (m : M) (p : r.PIdx l),
      r.pOp l m p ∈ Submodule.span ℂ (C.branchKron F T R l m (r.pOut l m p))
  | [], m, p => Submodule.subset_span ⟨1, rfl, 1, by
      change (1 : Matrix ((B → Lb) × R) ((B → Lb) × R) ℂ) = 1 ⊗ₖ 1
      rw [one_kronecker_one]⟩
  | x :: l, m, p => by
    set g := C.gate x m
    set m' := C.upd x m (r.outc x g p.1)
    have ih := pOp_mem_span_branch r hr hgate hT l m' p.2
    change r.pOp l m' p.2 * r.op x g p.1 ∈
      Submodule.span ℂ (C.branchKron F T R (x :: l) m (r.outc x g p.1, r.pOut l m' p.2))
    by_cases hx : x ∈ F
    · have hloc := mem_span_branch_of_slices (C := C) (hT x m) (hgate x m) (hr.2 x m p.1)
      refine Submodule.span_mono ?_ (mul_mem_span_mul ih hloc)
      rintro _ ⟨_, ⟨t, ht, E, rfl⟩, _, ⟨_, ⟨Y, hY, q, rfl⟩, E', rfl⟩, rfl⟩
      exact ⟨t * (Y * g q), ⟨t, ht, Or.inl ⟨hx, Y, hY, q, rfl⟩⟩, E * E',
        (mul_kronecker_mul _ _ _ _).symm⟩
    · obtain ⟨A, hA, -⟩ := hr.1 x hx m
      have hop : r.op x g p.1 = g (r.outc x g p.1) ⊗ₖ A p.1 := hA p.1
      rw [hop]
      refine Submodule.span_mono ?_ (mul_mem_span_mul ih
        (Submodule.subset_span (s := {X | X = g (r.outc x g p.1) ⊗ₖ A p.1}) rfl))
      rintro _ ⟨_, ⟨t, ht, E, rfl⟩, _, rfl, rfl⟩
      exact ⟨t * g (r.outc x g p.1), ⟨t, ht, Or.inr ⟨hx, rfl⟩⟩, E * A p.1,
        (mul_kronecker_mul _ _ _ _).symm⟩

/-- **Pauli faults suffice** (Gottesman, Section 14.3.3, by the argument of Theorem 10.3): a
property of the operators of the paths through `l`, a subspace `P o` for each sequence `o` of
reported outcomes, holds for every realization of Definition 14.1 confined to `F` once it holds
for every `t ⊗ E` with `t` a branch reporting `o`. -/
theorem pOp_mem_of_branch (r : C.ViewRealization R univ)
    (hr : r.Meets F (C.idealCond R) (C.regCondM blk R)) (hgate : C.GateLocalM blk)
    (hT : ∀ x m, ∀ X : Matrix (B → Lb) (B → Lb) ℂ, X.IsSupportedOn (blk x m) →
      X ∈ Submodule.span ℂ (T x m))
    {l : List (Fin (n + 2))} {m : M} {V : Type} [AddCommGroup V] [Module ℂ V]
    (P : C.OPath l → Submodule ℂ V) (f : Matrix ((B → Lb) × R) ((B → Lb) × R) ℂ →ₗ[ℂ] V)
    (h : ∀ o, ∀ t ∈ C.branchSet F T l m o, ∀ E : Matrix R R ℂ, f (t ⊗ₖ E) ∈ P o)
    (p : r.PIdx l) : f (r.pOp l m p) ∈ P (r.pOut l m p) := by
  have h1 : Submodule.span ℂ (C.branchKron F T R l m (r.pOut l m p)) ≤
      (P (r.pOut l m p)).comap f :=
    Submodule.span_le.2 fun _ ⟨t, ht, E, he⟩ => he ▸ h _ t ht E
  exact h1 (pOp_mem_span_branch r hr hgate hT l m p)

/-- **Kraus-form correctness for Pauli branches gives it for every realization** (Gottesman,
Section 14.3.3 and Definition 14.6, by the argument of Theorem 10.3): if a linear map `f` (a
\*-decoder followed by an input filter) sends every `t ⊗ E`, `t` a branch reporting `o`, to the
operator `g o` on the logical register times an operator on the syndromes and the environment,
then it sends the operator of every path of every realization of Definition 14.1 confined to `F`
to `g` of the outcomes reported along the path times such an operator. -/
theorem exists_kron_of_branch (r : C.ViewRealization R univ)
    (hr : r.Meets F (C.idealCond R) (C.regCondM blk R)) (hgate : C.GateLocalM blk)
    (hT : ∀ x m, ∀ X : Matrix (B → Lb) (B → Lb) ℂ, X.IsSupportedOn (blk x m) →
      X ∈ Submodule.span ℂ (T x m))
    {l : List (Fin (n + 2))} {m : M} {A S : Type}
    (f : Matrix ((B → Lb) × R) ((B → Lb) × R) ℂ →ₗ[ℂ] Matrix (A × S) (A × S) ℂ)
    (g : C.OPath l → Matrix A A ℂ)
    (h : ∀ o, ∀ t ∈ C.branchSet F T l m o, ∀ E : Matrix R R ℂ, ∃ Z, f (t ⊗ₖ E) = g o ⊗ₖ Z)
    (p : r.PIdx l) : ∃ Z, f (r.pOp l m p) = g (r.pOut l m p) ⊗ₖ Z :=
  pOp_mem_of_branch r hr hgate hT (fun o => kronForm f (g o)) LinearMap.id h p

/-- **A linear identity of the Pauli branches holds for every realization** (Gottesman,
Section 14.3.3, by the argument of Theorem 10.3): if a linear map `f` vanishes on every `t ⊗ E`,
`t` a branch, it vanishes on the operator of every path of every realization of Definition 14.1
confined to `F`. With `f X = P X V - X V` this is the filter invariant of the decoded state
(`HilbertStrip.CMCircuit.DecRect.mul_state_eq`): a filter `P` that every branch preserves on the
range of `V` is preserved by every path operator. -/
theorem map_pOp_eq_zero_of_branch (r : C.ViewRealization R univ)
    (hr : r.Meets F (C.idealCond R) (C.regCondM blk R)) (hgate : C.GateLocalM blk)
    (hT : ∀ x m, ∀ X : Matrix (B → Lb) (B → Lb) ℂ, X.IsSupportedOn (blk x m) →
      X ∈ Submodule.span ℂ (T x m))
    {l : List (Fin (n + 2))} {m : M} {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : Matrix ((B → Lb) × R) ((B → Lb) × R) ℂ →ₗ[ℂ] V)
    (h : ∀ o, ∀ t ∈ C.branchSet F T l m o, ∀ E : Matrix R R ℂ, f (t ⊗ₖ E) = 0)
    (p : r.PIdx l) : f (r.pOp l m p) = 0 :=
  (Submodule.mem_bot ℂ).1 (pOp_mem_of_branch r hr hgate hT (fun _ => ⊥) f
    (fun o t ht E => (Submodule.mem_bot ℂ).2 (h o t ht E)) p)

end ViewRealization

end Local

section Qubits

variable {n : ℕ} {M Out B : Type} [Fintype B] [DecidableEq B] {C : CMCircuit n (B → F2) M Out}
  {blk : Fin (n + 2) → M → Finset B} {R : Type} [Fintype R] [DecidableEq R]
  {F : Finset (Fin (n + 2))}

/-- **Pauli faults suffice, for qubits** (Gottesman, Section 14.3.3, Corollary 10.2 and
Theorem 10.3): on a register of qubits, Kraus-form correctness for the Pauli branches (a Pauli
operator of the qubits of each location of `F` at the memory before it, after any outcome of its
instrument, with any reported outcome) gives it for every path of every realization of
Definition 14.1 confined to `F`, with the environment shared by all locations and the qubits of
a location chosen by the memory. -/
theorem ViewRealization.exists_kron_of_pauliBranch (r : C.ViewRealization R univ)
    (hr : r.Meets F (C.idealCond R) (C.regCondM blk R)) (hgate : C.GateLocalM blk)
    {l : List (Fin (n + 2))} {m : M} {A S : Type}
    (f : Matrix ((B → F2) × R) ((B → F2) × R) ℂ →ₗ[ℂ] Matrix (A × S) (A × S) ℂ)
    (g : C.OPath l → Matrix A A ℂ)
    (h : ∀ o, ∀ t ∈ C.branchSet F (fun x m => pauliMats (blk x m)) l m o, ∀ E : Matrix R R ℂ,
      ∃ Z, f (t ⊗ₖ E) = g o ⊗ₖ Z)
    (p : r.PIdx l) : ∃ Z, f (r.pOp l m p) = g (r.pOut l m p) ⊗ₖ Z :=
  r.exists_kron_of_branch hr hgate (fun _ _ _ hX => mem_span_pauliMats hX) f g h p

/-- **A linear identity of the Pauli branches holds for every realization, for qubits**
(Gottesman, Section 14.3.3, Corollary 10.2 and Theorem 10.3). -/
theorem ViewRealization.map_pOp_eq_zero_of_pauliBranch (r : C.ViewRealization R univ)
    (hr : r.Meets F (C.idealCond R) (C.regCondM blk R)) (hgate : C.GateLocalM blk)
    {l : List (Fin (n + 2))} {m : M} {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : Matrix ((B → F2) × R) ((B → F2) × R) ℂ →ₗ[ℂ] V)
    (h : ∀ o, ∀ t ∈ C.branchSet F (fun x m => pauliMats (blk x m)) l m o, ∀ E : Matrix R R ℂ,
      f (t ⊗ₖ E) = 0)
    (p : r.PIdx l) : f (r.pOp l m p) = 0 :=
  r.map_pOp_eq_zero_of_branch hr hgate (fun _ _ _ hX => mem_span_pauliMats hX) f h p

end Qubits

end CMCircuit

end HilbertStrip

/-! ### The outcome law of Pauli faults does not determine that of general faults -/

namespace PauliLift

open Complex

/-- The Kraus operators of the measurement of a qubit in the `Z` basis. -/
def kz (m : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  if m then !![0, 0; 0, 1] else !![1, 0; 0, 0]

/-- The Pauli matrices of a qubit: `1`, `X`, `Y`, `Z`. -/
def sigma : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, !![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]]

/-- The state `|+⟩`. -/
noncomputable def plus : Fin 2 → ℂ :=
  ![invSqrtTwo, invSqrtTwo]

/-- The probability of the Kraus operator `K` on `|+⟩`. -/
noncomputable def prob (K : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  star (K *ᵥ plus) ⬝ᵥ (K *ᵥ plus)

/-- **A faulty `Z` measurement**: the Kraus operators `(K₀ + X K₁)/√2`, reporting `0`, and
`(K₁ - X K₀)/√2`, reporting `1`. Each is a combination of Pauli branches of the measurement with
the reported outcome fixed. -/
noncomputable def lawFault (o : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  invSqrtTwo • if o then kz true - sigma 1 * kz false else kz false + sigma 1 * kz true

/-- **Every Pauli fault leaves the outcome law ideal**: with any Pauli operator after any outcome
`q` of the `Z` measurement of `|+⟩`, and so with any flip of the record, every outcome is
reported with probability one half. -/
theorem law_pauli (a : Fin 4) (q : Bool) : prob (sigma a * kz q) = 1 / 2 := by
  have h := invSqrtTwo_sq
  fin_cases a <;> cases q <;>
    simp [prob, plus, sigma, kz, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring_nf <;>
    simp [h, Complex.I_sq]

/-- The faulty measurement is trace preserving. -/
theorem sum_lawFault : ∑ o, (lawFault o)ᴴ * lawFault o = 1 := by
  have h := invSqrtTwo_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lawFault, sigma, kz, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [h]

/-- **The faulty measurement reports `0` with certainty** on `|+⟩`: the law-level benignness of
a set of locations for Pauli faults, with the identity among them, does not give it for general
faults (compare `HilbertStrip.CMCircuit.ViewRealization.exists_kron_of_branch`, whose hypothesis
is the Kraus form). -/
theorem law_lawFault : prob (lawFault false) = 1 := by
  have h := invSqrtTwo_sq
  have h4 : invSqrt 2 ^ 4 = (invSqrtTwo ^ 2) ^ 2 := by ring
  simp [prob, plus, lawFault, sigma, kz, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring_nf
  rw [h4, h]
  norm_num

end PauliLift
