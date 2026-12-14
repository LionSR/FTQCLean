/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertCorrect

/-!
# Theorem 10.3: fault tolerance with a persistent environment

Gottesman's Theorem 10.3: if a gadget satisfies a fault-tolerance property whenever Pauli errors
are inserted at the locations of a fault path `S`, it also satisfies it when a persistent
environment, starting in an arbitrary state (possibly entangled with the input), interacts with
the locations of `S` through arbitrary unitaries (Figure 10.3), the properties being extended by
the environment and traced over it at the end (Figure 10.4). The proof expands every interaction
over Pauli operators, `U_i = ∑_P P ⊗ V_{i,P}` (eq. (10.25)), so that the circuit with the
environment is the sum over Pauli fault paths (eq. (10.29)).

## The model

A gadget circuit is a sequence of locations (`PersistentEnv.SeqGadget`): the location `i` acts on
the qubits `supp i` of a register `Q` by its ideal action `gate i`, followed by the operator put
there; the input is embedded by `inj` and the output read by `out`. Its operator `eval N` is
multilinear in the operators `N i` and the circuit is a `LocGadget`. With a persistent
environment `E`, location `i` carries an operator `U i` on register and environment
(`SeqGadget.envEval`), an element of `SeqGadget.interactions Φ i`: a combination of `A ⊗ V` with
`A` acting on `supp i` if `i ∈ Φ`, and `A = 1` (free evolution of the environment) otherwise.
A property of the gadget is a subspace of operators; with the environment it means that every
block of the operator between environment basis states (`PersistentEnv.envBlock`) has it.

## Main statements

* `PersistentEnv.SeqGadget.envEval_kronecker`: on product interactions, the circuit with the
  environment is the circuit tensored with the product of the environment operators.
* `PersistentEnv.SeqGadget.envBlock_mem_of_forall_pauli` (**Theorem 10.3**, operator form, every
  property) and `PersistentEnv.SeqGadget.partialTraceRight_mulVec_mem_of_forall_pauli`
  (**Theorem 10.3** with the environment traced out, for the recovery and propagation
  properties).
* `PersistentEnv.eq_sum_envCoeff`, `PersistentEnv.eq_sum_envCoeff_of_mem`,
  `PersistentEnv.envCoeff_sum` (**eq. (10.25)**: the Pauli expansion of an interaction, over the
  Pauli operators of the location, and its uniqueness).
* `PersistentEnv.sum_conjTranspose_mul_eq_one` (**eqs. (10.26)–(10.27)**) and
  `PersistentEnv.sum_trace_env_eq` (**the corrected eq. (10.31)**: the environment's dynamics is
  trace preserving).
* `PersistentEnv.eq_10_31_counterexample`: eqs. (10.28) and (10.31) as printed are false.
* `HilbertExRec.IsBenign.envBlock_correct` (**Section 14.3.3**: a benign set is benign with a
  persistent adversary ancilla entangled with the input) and
  `PersistentEnv.envExRec_correct_of_card_le` (**Theorem 14.1 with a persistent environment**).

## Erratum

Eqs. (10.28) and (10.31) drop the phases of the products of Pauli operators. For the unitary
`(X + Z)/√2` on one qubit with a trivial environment, `V_X = V_Z = 1/√2`, so that
`∑_{P,Q} V_P† V_Q = 2 ≠ I` and `∑_P V_P† V_{P·XZ} = 1 ≠ 0`. The conclusion of the proof survives:
the environment's dynamics `ρ ↦ ∑_P V_P ρ V_P†` preserves the trace by eq. (10.27) alone, and the
operator form of the properties needs no trace computation at all.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 10.2.5: Theorem 10.1, Corollary 10.2, Theorem 10.3 and its proof
(eqs. (10.25)–(10.31)), Figures 10.3 and 10.4; Theorem 14.1 and Section 14.3.3.
-/

open Finset Matrix
open scoped Kronecker

namespace PersistentEnv

/-! ### Products of steps and their environment extension -/

section Steps

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ}

/-- The product of `n` steps `N i * g i` in the order of the steps: step `0` acts first, so the
product is `(N (n-1) * g (n-1)) * ⋯ * (N 0 * g 0)`. It is multilinear in the `N i`. -/
def stepProd (g : Fin n → A) : MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => A) A :=
  ((MultilinearMap.mkPiAlgebraFin ℂ n A).compLinearMap
    (fun i => LinearMap.mulRight ℂ (g (Fin.rev i)))).domDomCongr Fin.revPerm

theorem stepProd_apply (g : Fin n → A) (N : Fin n → A) :
    stepProd g N = (List.ofFn fun i => N (Fin.rev i) * g (Fin.rev i)).prod := by
  simp [stepProd]

end Steps

/-- The product of Kronecker products is the Kronecker product of the products. -/
theorem prod_ofFn_kronecker {Q E : Type*} [Fintype Q] [DecidableEq Q] [Fintype E]
    [DecidableEq E] {n : ℕ} (M : Fin n → Matrix Q Q ℂ) (V : Fin n → Matrix E E ℂ) :
    (List.ofFn fun i => M i ⊗ₖ V i).prod = (List.ofFn M).prod ⊗ₖ (List.ofFn V).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [ih (fun i => M i.succ) (fun i => V i.succ), mul_kronecker_mul]

/-- The linear map `M ↦ a M b`. -/
def sandwich {Y K X : Type*} [Fintype K] (a : Matrix Y K ℂ) (b : Matrix K X ℂ) :
    Matrix K K ℂ →ₗ[ℂ] Matrix Y X ℂ where
  toFun M := a * M * b
  map_add' M M' := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- The block of an operator on `system × environment` between the environment basis states
`e` and `e'`. -/
def envBlock {Y X E : Type*} (M : Matrix (Y × E) (X × E) ℂ) (e e' : E) : Matrix Y X ℂ :=
  Matrix.of fun y x => M (y, e) (x, e')

theorem envBlock_kronecker {Y X E : Type*} (A : Matrix Y X ℂ) (V : Matrix E E ℂ) (e e' : E) :
    envBlock (A ⊗ₖ V) e e' = V e e' • A := by
  ext y x
  simp [envBlock, mul_comm]

/-- Taking a block is linear. -/
def envBlockLM {Y X E : Type*} (e e' : E) : Matrix (Y × E) (X × E) ℂ →ₗ[ℂ] Matrix Y X ℂ where
  toFun M := envBlock M e e'
  map_add' M M' := by ext; simp [envBlock]
  map_smul' c M := by ext; simp [envBlock]

theorem envBlock_mul {Y K X E : Type*} [Fintype K] [Fintype E] (M : Matrix (Y × E) (K × E) ℂ)
    (N : Matrix (K × E) (X × E) ℂ) (e e'' : E) :
    envBlock (M * N) e e'' = ∑ e', envBlock M e e' * envBlock N e' e'' := by
  ext y x
  simp only [envBlock, Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem envBlock_kronecker_one_mul {Y K X E : Type*} [Fintype K] [DecidableEq E] [Fintype E]
    (D : Matrix Y K ℂ) (M : Matrix (K × E) (X × E) ℂ) (e e' : E) :
    envBlock ((D ⊗ₖ (1 : Matrix E E ℂ)) * M) e e' = D * envBlock M e e' := by
  ext y x
  simp only [envBlock, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Tracing out the environment** (Gottesman, Theorem 10.3, the properties "extended by the
environment and traced over it at the end", Figure 10.4). If every block of an operator `M` on
`system × environment` maps all vectors into a subspace `V` of the system (for instance the
`s`-filtered space of the ECRP or the GPP), then for every input `ρ` of system and environment,
the output with the environment traced out, `tr_E (M ρ M†)`, has its range in `V`. -/
theorem partialTraceRight_mulVec_mem {Y X E : Type*} [Fintype Y] [Fintype X] [Fintype E]
    {V : Submodule ℂ (Y → ℂ)} {M : Matrix (Y × E) (X × E) ℂ}
    (hM : ∀ e e' ψ, envBlock M e e' *ᵥ ψ ∈ V) (ρ : Matrix (X × E) (X × E) ℂ) (φ : Y → ℂ) :
    partialTraceRight (M * ρ * Mᴴ) *ᵥ φ ∈ V := by
  rw [Matrix.mul_assoc]
  generalize ρ * Mᴴ = N
  have h : partialTraceRight (M * N) *ᵥ φ = ∑ e, ∑ e₁, envBlock M e e₁ *ᵥ
      (fun x => ∑ y', N (x, e₁) (y', e) * φ y') := by
    funext y
    simp only [Matrix.mulVec, dotProduct, partialTraceRight_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Finset.sum_apply, envBlock, Matrix.of_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y' _ => ?_
    ring
  rw [h]
  exact Submodule.sum_mem _ fun e _ => Submodule.sum_mem _ fun e₁ _ => hM e e₁ _

/-! ### Gadget circuits with a persistent environment -/

/-- **A gadget circuit as a sequence of locations.** The register is `Q`; the gadget has `n`
locations, location `i` acting on the qubits `supp i`, with ideal action `gate i`, after which
the fault operator of the location is applied (Gottesman's Pauli error model). The input `X` is
embedded by `inj` (for instance, the data block with ancillas prepared), and the output is read by
`out` (for instance, projection onto a measurement record and discarding the ancillas), so that
the circuit is an operator from `X` to `Y`. Location `0` acts first. -/
structure SeqGadget (Q : Type*) [Fintype Q] [DecidableEq Q] (n : ℕ) (X Y : Type*) where
  /-- The qubits of each location. -/
  supp : Fin n → Finset Q
  /-- The ideal action of each location. -/
  gate : Fin n → Matrix (Q → F2) (Q → F2) ℂ
  /-- The input map. -/
  inj : Matrix (Q → F2) X ℂ
  /-- The output map. -/
  out : Matrix Y (Q → F2) ℂ

namespace SeqGadget

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {X Y E : Type*} (C : SeqGadget Q n X Y)

/-- The operator of the circuit as a multilinear function of the fault operators: the location
`i` carries `N i * gate i`, applied in the order of the locations. -/
noncomputable def eval : MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => Matrix (Q → F2) (Q → F2) ℂ)
    (Matrix Y X ℂ) :=
  (sandwich C.out C.inj).compMultilinearMap (stepProd C.gate)

/-- The gadget circuit as a `LocGadget`, to which Theorem 10.1 and Corollary 10.2 apply. -/
noncomputable def toLocGadget : LocGadget Q (Fin n) (Matrix Y X ℂ) :=
  ⟨C.supp, C.eval⟩

variable [Fintype E] [DecidableEq E]

/-- **The circuit with a persistent environment** (Gottesman, Theorem 10.3, Figure 10.3). Every
location `i` now carries an operator `U i` on the register *and* an environment `E`: its
interaction with the environment. The environment is carried along through the whole circuit
(it is persistent), starts and ends in an arbitrary state (it is an extra input and output), and
is otherwise untouched. -/
noncomputable def envEval : MultilinearMap (RingHom.id ℂ)
    (fun _ : Fin n => Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ) (Matrix (Y × E) (X × E) ℂ) :=
  (sandwich (C.out ⊗ₖ (1 : Matrix E E ℂ)) (C.inj ⊗ₖ (1 : Matrix E E ℂ))).compMultilinearMap
    (stepProd fun i => C.gate i ⊗ₖ (1 : Matrix E E ℂ))

/-- The product of the environment operators in the order of the locations. -/
def envProd (V : Fin n → Matrix E E ℂ) : Matrix E E ℂ :=
  (List.ofFn fun i => V (Fin.rev i)).prod

/-- On product interactions `N i ⊗ V i` the circuit with the environment is the circuit with
the faults `N i`, tensored with the product of the environment operators. -/
theorem envEval_kronecker (N : Fin n → Matrix (Q → F2) (Q → F2) ℂ)
    (V : Fin n → Matrix E E ℂ) :
    C.envEval (fun i => N i ⊗ₖ V i) = C.eval N ⊗ₖ envProd V := by
  simp only [envEval, eval, LinearMap.compMultilinearMap_apply, stepProd_apply, sandwich,
    LinearMap.coe_mk, AddHom.coe_mk, envProd]
  have h : (fun i => (N (Fin.rev i) ⊗ₖ V (Fin.rev i)) * (C.gate (Fin.rev i) ⊗ₖ
      (1 : Matrix E E ℂ))) = fun i => (N (Fin.rev i) * C.gate (Fin.rev i)) ⊗ₖ V (Fin.rev i) := by
    funext i
    rw [← mul_kronecker_mul, Matrix.mul_one]
  rw [h, prod_ofFn_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

/-- The operators mapping every vector into the subspace `V` (the form of the recovery and
propagation properties ECRP, GPP, PPP), a subspace. -/
def mapsInto [Fintype X] (V : Submodule ℂ (Y → ℂ)) : Submodule ℂ (Matrix Y X ℂ) where
  carrier := {op | ∀ ψ, op *ᵥ ψ ∈ V}
  add_mem' ha hb ψ := by rw [Matrix.add_mulVec]; exact V.add_mem (ha ψ) (hb ψ)
  zero_mem' ψ := by rw [Matrix.zero_mulVec]; exact V.zero_mem
  smul_mem' c _ ha ψ := by rw [Matrix.smul_mulVec]; exact V.smul_mem c (ha ψ)

/-- The interactions allowed at location `i` for the fault path `Φ`: on a faulty location, any
operator on the qubits of the location and the environment (a linear combination of products
`A ⊗ V` with `A` supported on `supp i`); on a fault-free location the identity on the register,
with an arbitrary operator on the environment (its free evolution). -/
def interactions (Φ : Finset (Fin n)) (i : Fin n) :
    Submodule ℂ (Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ) :=
  Submodule.span ℂ {M | ∃ (A : Matrix (Q → F2) (Q → F2) ℂ) (V : Matrix E E ℂ),
    (i ∈ Φ → ManyBody.IsSupportedOn A (C.supp i)) ∧ (i ∉ Φ → A = 1) ∧ M = A ⊗ₖ V}

/-- **Theorem 10.3 (Gottesman, p. 171), operator form.** Let a fault-tolerance property be a
subspace `Sp` of operators of the gadget (each property of Definitions 10.13–10.18 is one,
`FTQCLean.FT.HilbertLift`), and suppose it holds for every Pauli branch on the fault path `Φ`.
Let the environment interact with the faulty locations through arbitrary operators (in
particular unitaries) and evolve freely at the other locations. Then every block of the circuit
with the environment between environment basis states lies in `Sp`: the property holds with the
persistent environment, whatever its initial state (it may be entangled with the input). The
proof is the expansion (10.29) of the circuit over Pauli fault paths. -/
theorem envBlock_mem_of_forall_pauli {Sp : Submodule ℂ (Matrix Y X ℂ)} {Φ : Finset (Fin n)}
    (h : ∀ P, C.toLocGadget.IsPauliFault Φ P → C.toLocGadget.pauliBranch P ∈ Sp)
    {U : Fin n → Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ} (hU : ∀ i, U i ∈ C.interactions Φ i)
    (e e' : E) : envBlock (C.envEval U) e e' ∈ Sp := by
  refine ((envBlockLM e e').compMultilinearMap C.envEval).mem_of_forall_mem_span Sp
    (fun i => {M | ∃ (A : Matrix (Q → F2) (Q → F2) ℂ) (V : Matrix E E ℂ),
      (i ∈ Φ → ManyBody.IsSupportedOn A (C.supp i)) ∧ (i ∉ Φ → A = 1) ∧ M = A ⊗ₖ V})
    (fun M hM => ?_) U hU
  choose A V hA₁ hA₂ hM using hM
  have hMeq : M = fun i => A i ⊗ₖ V i := funext hM
  have hfam : C.toLocGadget.IsFaultFamily Φ A := by
    refine ⟨fun i hi => hA₁ i hi, fun i hi => ?_⟩
    rw [hA₂ i hi]
    exact Submodule.mem_span_singleton_self _
  have hmem : C.eval A ∈ Sp := C.toLocGadget.mem_of_forall_pauli h hfam
  simp only [LinearMap.compMultilinearMap_apply, hMeq, envEval_kronecker]
  change envBlock (C.eval A ⊗ₖ envProd V) e e' ∈ Sp
  rw [envBlock_kronecker]
  exact Sp.smul_mem _ hmem

/-- **Theorem 10.3 as an equality of CP maps, for the recovery and propagation properties**
(Gottesman, Theorem 10.3 and Figure 10.4). If every Pauli branch on `Φ` maps all states into the
subspace `V` (for instance ECRP or GPP: `V` is an `s`-filtered space), then with a persistent
environment interacting arbitrarily with the locations of `Φ`, for every input state of the
system and the environment (entangled or not) the output state with the environment traced out
is supported in `V`. -/
theorem partialTraceRight_mulVec_mem_of_forall_pauli [Fintype X] [Fintype Y]
    {V : Submodule ℂ (Y → ℂ)} {Φ : Finset (Fin n)}
    (h : ∀ P, C.toLocGadget.IsPauliFault Φ P → ∀ ψ, C.toLocGadget.pauliBranch P *ᵥ ψ ∈ V)
    {U : Fin n → Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ} (hU : ∀ i, U i ∈ C.interactions Φ i)
    (ρ : Matrix (X × E) (X × E) ℂ) (φ : Y → ℂ) :
    partialTraceRight (C.envEval U * ρ * (C.envEval U)ᴴ) *ᵥ φ ∈ V :=
  partialTraceRight_mulVec_mem
    (fun e e' => (C.envBlock_mem_of_forall_pauli (Sp := mapsInto V) h hU e e' :)) ρ φ

end SeqGadget

/-! ### The Pauli expansion of an interaction with the environment, eqs. (10.25)–(10.31) -/

section Expansion

variable {Q E : Type*} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E]

/-- The Hermitian Pauli matrix `σ_v` (a tensor product of `I`, `X`, `Y`, `Z`). -/
noncomputable abbrev sigma (v : Symp Q F2) : Matrix (Q → F2) (Q → F2) ℂ :=
  Pauli.toMatrix (Pauli.herm v)

theorem sigma_conjTranspose (v : Symp Q F2) : (sigma v)ᴴ = sigma v :=
  (Pauli.isHermitian_toMatrix_herm v).eq

theorem sigma_mul_self (v : Symp Q F2) : sigma v * sigma v = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff').1 (Pauli.toMatrix_mem_unitaryGroup (Pauli.herm v))
  rwa [Matrix.star_eq_conjTranspose, sigma_conjTranspose] at h

/-- The operator on the environment that multiplies `σ_v` in the Pauli expansion of an
interaction `W` (eq. (10.25)): `V_v = 2^{-n} tr_Q ((σ_v ⊗ 1) W)`. -/
noncomputable def envCoeff (W : Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ) (v : Symp Q F2) :
    Matrix E E ℂ :=
  ((2 : ℂ) ^ Fintype.card Q)⁻¹ • partialTraceLeft ((sigma v ⊗ₖ (1 : Matrix E E ℂ)) * W)

omit [Fintype E] [DecidableEq E] in
theorem partialTraceLeft_apply_eq_trace (X : Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ) (e e' : E) :
    partialTraceLeft X e e' = (envBlock X e e').trace := by
  simp [partialTraceLeft_apply, Matrix.trace, envBlock]

theorem envCoeff_apply (W : Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ) (v : Symp Q F2) (e e' : E) :
    envCoeff W v e e' = ((2 : ℂ) ^ Fintype.card Q)⁻¹ * (sigma v * envBlock W e e').trace := by
  rw [envCoeff, Matrix.smul_apply, smul_eq_mul, partialTraceLeft_apply_eq_trace,
    envBlock_kronecker_one_mul]

omit [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] in
theorem envBlock_sum {Y X ι : Type*} (s : Finset ι) (M : ι → Matrix (Y × E) (X × E) ℂ)
    (e e' : E) : envBlock (∑ i ∈ s, M i) e e' = ∑ i ∈ s, envBlock (M i) e e' :=
  map_sum (envBlockLM (Y := Y) (X := X) e e') M s

/-- **Eq. (10.25): the Pauli expansion of an interaction.** Every operator on the register and the
environment is `∑_v σ_v ⊗ V_v` with `V_v = envCoeff W v`. -/
theorem eq_sum_envCoeff (W : Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ) :
    W = ∑ v : Symp Q F2, sigma v ⊗ₖ envCoeff W v := by
  ext ⟨q, e⟩ ⟨q', e'⟩
  have h := congrFun (congrFun (Pauli.eq_sum_trace_smul_toMatrix_herm (envBlock W e e')) q) q'
  simp only [envBlock, Matrix.of_apply] at h
  rw [h]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply,
    envCoeff_apply, envBlock]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

/-- The Pauli expansion is unique: the operator multiplying `σ_v` in any expansion is
`envCoeff W v`. -/
theorem envCoeff_sum (V : Symp Q F2 → Matrix E E ℂ) (v : Symp Q F2) :
    envCoeff (∑ w : Symp Q F2, sigma w ⊗ₖ V w) v = V v := by
  ext e e'
  rw [envCoeff_apply, envBlock_sum]
  simp only [envBlock_kronecker]
  rw [Pauli.trace_toMatrix_herm_mul_sum_smul, inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)]

/-- The trace of `σ_v A` vanishes when `A` acts on the qubits `T` and `σ_v` does not. -/
theorem trace_sigma_mul_eq_zero {T : Finset Q} {A : Matrix (Q → F2) (Q → F2) ℂ}
    (hA : ManyBody.IsSupportedOn A T) {v : Symp Q F2} (hv : ¬ Symp.support v ⊆ T) :
    (sigma v * A).trace = 0 := by
  have hspan := LocGadget.isSupportedOn_mem_span_pauli hA
  refine Submodule.span_induction (p := fun A _ => (sigma v * A).trace = 0) ?_ ?_ ?_ ?_ hspan
  · rintro _ ⟨P, hP, rfl⟩
    rw [← sigma_conjTranspose, sigma,
      GenPauli.trace_conjTranspose_mul_toMatrix Pauli.phaseChar Pauli.isPrimitive_phaseChar_toPhase,
      Pauli.toSymp_herm, ite_eq_right_iff]
    intro h
    subst h
    exact (hv hP).elim
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero]
  · intro c x _ hx
    rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

/-- The interactions on the qubits `T`: linear combinations of `A ⊗ V` with `A` acting on `T`. -/
def interactionsOn (T : Finset Q) : Submodule ℂ (Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ) :=
  Submodule.span ℂ {M | ∃ (A : Matrix (Q → F2) (Q → F2) ℂ) (V : Matrix E E ℂ),
    ManyBody.IsSupportedOn A T ∧ M = A ⊗ₖ V}

/-- **Eq. (10.25) with the support of the location**: an interaction of the environment with the
qubits `T` of a location is `∑ σ_v ⊗ V_v` over the Pauli operators `σ_v` acting on `T` only. -/
theorem envCoeff_eq_zero_of_mem {T : Finset Q} {W : Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ}
    (hW : W ∈ interactionsOn T) {v : Symp Q F2} (hv : ¬ Symp.support v ⊆ T) :
    envCoeff W v = 0 := by
  refine Submodule.span_induction (p := fun W _ => envCoeff W v = 0) ?_ ?_ ?_ ?_ hW
  · rintro _ ⟨A, V, hA, rfl⟩
    ext e e'
    rw [envCoeff_apply, envBlock_kronecker, Matrix.mul_smul, Matrix.trace_smul,
      trace_sigma_mul_eq_zero hA hv]
    simp
  · ext e e'
    rw [envCoeff_apply, show envBlock (0 : Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ) e e' = 0 from
      map_zero (envBlockLM e e')]
    simp
  · intro x y _ _ hx hy
    ext e e'
    have h1 := congrFun (congrFun hx e) e'
    have h2 := congrFun (congrFun hy e) e'
    rw [envCoeff_apply] at h1 h2 ⊢
    simp only [Matrix.zero_apply] at h1 h2 ⊢
    have : envBlock (x + y) e e' = envBlock x e e' + envBlock y e e' :=
      map_add (envBlockLM e e') x y
    rw [this, Matrix.mul_add, Matrix.trace_add, mul_add, h1, h2, add_zero]
  · intro c x _ hx
    ext e e'
    have h1 := congrFun (congrFun hx e) e'
    rw [envCoeff_apply] at h1 ⊢
    simp only [Matrix.zero_apply] at h1 ⊢
    have : envBlock (c • x) e e' = c • envBlock x e e' := map_smul (envBlockLM e e') c x
    rw [this, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_left_comm, h1, mul_zero]

/-- **Eq. (10.25)**: an interaction on the qubits `T` is the sum over the Pauli operators acting on
`T` of `σ_v ⊗ V_v`. -/
theorem eq_sum_envCoeff_of_mem {T : Finset Q} {W : Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ}
    (hW : W ∈ interactionsOn T) :
    W = ∑ v ∈ univ.filter (fun v : Symp Q F2 => Symp.support v ⊆ T),
      sigma v ⊗ₖ envCoeff W v := by
  conv_lhs => rw [eq_sum_envCoeff W]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · rfl
  · rw [envCoeff_eq_zero_of_mem hW hv, kronecker_zero]

omit [Fintype E] [DecidableEq E] in
theorem partialTraceLeft_sum {ι : Type*} (s : Finset ι)
    (X : ι → Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ) :
    partialTraceLeft (∑ i ∈ s, X i) = ∑ i ∈ s, partialTraceLeft (X i) := by
  ext e e'
  simp only [partialTraceLeft_apply, Matrix.sum_apply]
  exact Finset.sum_comm

/-- **Eqs. (10.26)–(10.27).** If `W = ∑ σ_v ⊗ V_v` is unitary (indeed an isometry suffices), then
`∑_v V_v† V_v = 1`. -/
theorem sum_conjTranspose_mul_eq_one {W : Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ}
    (V : Symp Q F2 → Matrix E E ℂ) (hW : W = ∑ v, sigma v ⊗ₖ V v) (hU : Wᴴ * W = 1) :
    ∑ v, (V v)ᴴ * V v = 1 := by
  have h2 : ((2 : ℂ) ^ Fintype.card Q) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hWW : Wᴴ * W = ∑ v, ∑ w, (sigma v * sigma w) ⊗ₖ ((V v)ᴴ * V w) := by
    rw [hW, conjTranspose_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [conjTranspose_kronecker, sigma_conjTranspose, ← mul_kronecker_mul]
  have hL : partialTraceLeft (Wᴴ * W) = ((2 : ℂ) ^ Fintype.card Q) • ∑ v, (V v)ᴴ * V v := by
    rw [hWW, partialTraceLeft_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [partialTraceLeft_sum]
    simp only [partialTraceLeft_kronecker, Pauli.trace_toMatrix_herm_mul]
    rw [Finset.sum_eq_single v (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
    simp
  have hR : partialTraceLeft (1 : Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ) =
      ((2 : ℂ) ^ Fintype.card Q) • 1 := by
    rw [← one_kronecker_one, partialTraceLeft_kronecker, Matrix.trace_one]
    simp
  rw [hU, hR] at hL
  exact (smul_right_injective _ h2 hL).symm

/-- **The corrected eq. (10.31).** The environment's reduced dynamics at one interaction,
`ρ ↦ ∑_v V_v ρ V_v†`, is trace preserving: `∑_v tr (V_v ρ V_v†) = tr ρ`. This follows from
eq. (10.27) alone (see `eq_10_31_counterexample` for the version printed in the book). -/
theorem sum_trace_env_eq {W : Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ}
    (V : Symp Q F2 → Matrix E E ℂ) (hW : W = ∑ v, sigma v ⊗ₖ V v) (hU : Wᴴ * W = 1)
    (ρ : Matrix E E ℂ) : ∑ v, (V v * ρ * (V v)ᴴ).trace = ρ.trace := by
  have h := sum_conjTranspose_mul_eq_one V hW hU
  calc ∑ v, (V v * ρ * (V v)ᴴ).trace = ∑ v, ((V v)ᴴ * V v * ρ).trace := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = ((∑ v, (V v)ᴴ * V v) * ρ).trace := by rw [Finset.sum_mul, Matrix.trace_sum]
    _ = ρ.trace := by rw [h, Matrix.one_mul]

end Expansion

/-! ### Erratum: eqs. (10.28) and (10.31) as printed -/

section Erratum

variable {Q : Type*} [DecidableEq Q]

/-- The binary symplectic vector of `X` on the qubit `q`. -/
def xAt (q : Q) : Symp Q F2 := Pi.single (Sum.inl q) 1

/-- The binary symplectic vector of `Z` on the qubit `q`. -/
def zAt (q : Q) : Symp Q F2 := Pi.single (Sum.inr q) 1

theorem form_xAt_zAt [Fintype Q] (q : Q) : Symp.form (xAt q) (zAt q) = 1 := by
  rw [Symp.form_apply]
  have h1 : Symp.z (xAt q) = 0 := by ext i; simp [xAt]
  have h2 : Symp.x (xAt q) = Pi.single q 1 := by ext i; simp [xAt, Pi.single_apply]
  have h3 : Symp.z (zAt q) = Pi.single q 1 := by ext i; simp [zAt, Pi.single_apply]
  rw [h1, h2, h3, zero_dotProduct, zero_sub, single_dotProduct, Pi.single_eq_same, one_mul]
  decide

theorem xAt_ne_zAt (q : Q) : xAt q ≠ zAt q := by
  intro h
  have := congrFun h (Sum.inl q)
  simp [xAt, zAt] at this

theorem xAt_add_zAt_ne_zero (q : Q) : xAt q + zAt q ≠ 0 := by
  intro h
  have := congrFun h (Sum.inl q)
  simp [xAt, zAt] at this

omit [DecidableEq Q] in
theorem add_add_cancel_left' (a b : Symp Q F2) : a + (a + b) = b := by
  ext i
  simp only [Pi.add_apply]
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

omit [DecidableEq Q] in
theorem add_add_cancel_right' (a b : Symp Q F2) : b + (a + b) = a := by
  rw [add_comm a b, add_add_cancel_left']

/-- The real number `1/√2` as a complex number. -/
noncomputable abbrev invSqrtTwo : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem invSqrtTwo_mul_self : invSqrtTwo * invSqrtTwo = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

/-- The one-qubit unitary `(X + Z)/√2` (a Hadamard gate) on the qubit `q`, with a trivial
environment: the interaction used in `eq_10_31_counterexample`. -/
noncomputable def erratumW [Fintype Q] (q : Q) : Matrix ((Q → F2) × Unit) ((Q → F2) × Unit) ℂ :=
  invSqrtTwo • ((sigma (xAt q) + sigma (zAt q)) ⊗ₖ (1 : Matrix Unit Unit ℂ))

/-- Its Pauli coefficients: `1/√2` on `X_q` and `Z_q`, zero elsewhere. -/
noncomputable def erratumV [Fintype Q] (q : Q) (v : Symp Q F2) : Matrix Unit Unit ℂ :=
  if v = xAt q ∨ v = zAt q then invSqrtTwo • 1 else 0

theorem erratumW_eq_sum [Fintype Q] (q : Q) : erratumW q = ∑ v, sigma v ⊗ₖ erratumV q v := by
  rw [Finset.sum_eq_add (xAt q) (zAt q) (xAt_ne_zAt q)
    (fun v _ hv => by simp [erratumV, hv.1, hv.2]) (by simp) (by simp)]
  simp only [erratumV, true_or, or_true, ite_true, erratumW, kronecker_smul, add_kronecker,
    smul_add]

theorem envCoeff_erratumW [Fintype Q] (q : Q) : envCoeff (erratumW q) = erratumV q := by
  funext v
  rw [erratumW_eq_sum, envCoeff_sum]

theorem erratumW_unitary [Fintype Q] (q : Q) : (erratumW q)ᴴ * erratumW q = 1 := by
  have hanti : sigma (xAt q) * sigma (zAt q) = -(sigma (zAt q) * sigma (xAt q)) := by
    refine Pauli.toMatrix_mul_eq_neg_iff.2 ?_
    rw [Pauli.toSymp_herm, Pauli.toSymp_herm]
    exact form_xAt_zAt q
  have hsq : (sigma (xAt q) + sigma (zAt q)) * (sigma (xAt q) + sigma (zAt q)) =
      (2 : ℂ) • 1 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, sigma_mul_self, sigma_mul_self, hanti]
    rw [two_smul]
    abel
  have hstar : star invSqrtTwo = invSqrtTwo := Complex.conj_ofReal _
  rw [erratumW, conjTranspose_smul, conjTranspose_kronecker, conjTranspose_add,
    sigma_conjTranspose, sigma_conjTranspose, conjTranspose_one, hstar, Matrix.smul_mul,
    Matrix.mul_smul, ← mul_kronecker_mul, hsq, Matrix.one_mul, smul_smul, invSqrtTwo_mul_self,
    smul_kronecker, one_kronecker_one, smul_smul]
  norm_num

/-- **Erratum: eqs. (10.28) and (10.31) of Gottesman (p. 172) are false as printed.** For the
unitary interaction `W = (X + Z)/√2` on one qubit with a trivial environment, whose Pauli
expansion (10.25) is unique (`envCoeff_sum`) with `V_X = V_Z = 1/√2`:
* eq. (10.31) as printed, `∑_{P,Q} V_P† V_Q = I`, fails: the sum is `2`;
* eq. (10.28) as printed, `∑_P V_P† V_{PQ} = 0` for `Q ≠ I`, fails for `Q = XZ ∝ Y`: the sum is
  `1`. The correct relations obtained from eq. (10.26) carry the phases of the products of Pauli
  operators. What remains true is eq. (10.27), `∑_P V_P† V_P = I`
  (`sum_conjTranspose_mul_eq_one`), which is all that the trace-preservation of the
  environment needs (`sum_trace_env_eq`). -/
theorem eq_10_31_counterexample [Fintype Q] (q : Q) :
    (erratumW q)ᴴ * erratumW q = 1 ∧
      (∑ v, ∑ w, (envCoeff (erratumW q) v)ᴴ * envCoeff (erratumW q) w ≠ 1) ∧
      xAt q + zAt q ≠ 0 ∧
      (∑ v, (envCoeff (erratumW q) v)ᴴ * envCoeff (erratumW q) (v + (xAt q + zAt q)) ≠ 0) := by
  have hstar : star invSqrtTwo = invSqrtTwo := Complex.conj_ofReal _
  have hc : (invSqrtTwo • (1 : Matrix Unit Unit ℂ))ᴴ * (invSqrtTwo • 1) = (1 / 2 : ℂ) • 1 := by
    rw [conjTranspose_smul, conjTranspose_one, hstar, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      invSqrtTwo_mul_self]
  refine ⟨erratumW_unitary q, ?_, xAt_add_zAt_ne_zero q, ?_⟩
  · have hsum : ∑ v, erratumV q v = invSqrtTwo • 1 + invSqrtTwo • 1 := by
      rw [Finset.sum_eq_add (xAt q) (zAt q) (xAt_ne_zAt q)
        (fun v _ hv => by simp [erratumV, hv.1, hv.2]) (by simp) (by simp)]
      simp [erratumV]
    rw [envCoeff_erratumW, ← Finset.sum_mul_sum, ← conjTranspose_sum, hsum, conjTranspose_add,
      Matrix.add_mul, Matrix.mul_add]
    simp only [hc]
    intro h
    have := congrFun (congrFun h ()) ()
    norm_num at this
  · rw [envCoeff_erratumW, Finset.sum_eq_add (xAt q) (zAt q) (xAt_ne_zAt q)
      (fun v _ hv => by simp [erratumV, hv.1, hv.2]) (by simp) (by simp),
      add_add_cancel_left', add_add_cancel_right']
    simp only [erratumV, true_or, or_true, ite_true, hc]
    intro h
    have := congrFun (congrFun h ()) ()
    norm_num at this

end Erratum

end PersistentEnv

/-! ### Benign sets and good exRecs with a persistent environment (Sections 10.2.5, 14.3.3) -/

namespace PersistentEnv

open HilbertExRec LocGadget

variable {Q Q₁ Q₂ : Type*} [Fintype Q] [DecidableEq Q] [Fintype Q₁] [DecidableEq Q₁]
  [Fintype Q₂] [DecidableEq Q₂] {E : Type*} [Fintype E] [DecidableEq E]

/-- Every block of a circuit with a persistent environment interacting with the locations of `Φ`
is a linear combination of Pauli branches of the circuit on `Φ` (eq. (10.29)). -/
theorem SeqGadget.envBlock_mem_span {n : ℕ} {X Y : Type*} (C : SeqGadget Q n X Y)
    {Φ : Finset (Fin n)} {U : Fin n → Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ}
    (hU : ∀ i, U i ∈ C.interactions Φ i) (e e' : E) :
    envBlock (C.envEval U) e e' ∈ Submodule.span ℂ (pauliOutputs C.toLocGadget Φ) :=
  C.envBlock_mem_of_forall_pauli
    (fun P hP => Submodule.subset_span
      (show C.toLocGadget.pauliBranch P ∈ pauliOutputs C.toLocGadget Φ from ⟨P, hP, rfl⟩)) hU e e'

/-- Products of combinations of Pauli branches of two circuits are combinations of Pauli
branches of the composite circuit. -/
theorem mul_mem_span_pauliOutputs_mulComp {Loc₁ Loc₂ X Y Z : Type*} [Fintype X]
    {C₂ : LocGadget Q Loc₂ (Matrix Y X ℂ)} {C₁ : LocGadget Q Loc₁ (Matrix X Z ℂ)}
    {Φ : Finset (Loc₁ ⊕ Loc₂)} {a : Matrix Y X ℂ} {b : Matrix X Z ℂ}
    (ha : a ∈ Submodule.span ℂ (pauliOutputs C₂ Φ.toRight))
    (hb : b ∈ Submodule.span ℂ (pauliOutputs C₁ Φ.toLeft)) :
    a * b ∈ Submodule.span ℂ (pauliOutputs (mulComp C₂ C₁) Φ) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨P₂, hP₂, rfl⟩ := hx
      obtain ⟨P₁, hP₁, rfl⟩ := hy
      refine Submodule.subset_span ⟨Sum.elim P₁ P₂, ?_, rfl⟩
      exact isPauliFault_mulComp_iff.2 ⟨hP₁, hP₂⟩
    | zero => simp
    | add y y' _ _ hy hy' => rw [Matrix.mul_add]; exact Submodule.add_mem _ hy hy'
    | smul c y _ hy => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hy
  | zero => simp
  | add x x' _ _ hx hx' => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hx'
  | smul c x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c hx

variable {L L' R R' X Y Z : Type*} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  {Din : Matrix (L × R) X ℂ} {Dout : Matrix (L' × R') Y ℂ} {G : Matrix L' L ℂ}

/-- **Benign sets with a persistent environment** (Gottesman, Section 14.3.3, p. 252: "the set is
benign for general errors, including when the adversary interacts faulty locations with a
persistent ancilla that may even begin the circuit entangled with the input state to the
exRec"). Let `S` be benign. Let `N` be the leading gadget and `M` the rectangle, each extended by
the environment, with every block between environment basis states a linear combination of Pauli
branches on the locations of `S` (true for any interactions with the environment at those
locations, `SeqGadget.envBlock_mem_span`). Then the exRec with the environment is correct: after
the \*-decoder (with the identity on the environment), every block of the exRec is
`∑_{e'} (G ⊗ 𝒜 e e') (Din ⊗ 1) N`, i.e. `G ⊗ 𝒜` applied to the \*-decoded output of the leading
gadget, for one operator `𝒜` on the syndrome register and the environment. -/
theorem _root_.HilbertExRec.IsBenign.envBlock_correct {Loc₁ Loc₂ : Type*}
    {lead : LocGadget Q₁ Loc₁ (Matrix X Z ℂ)} {rect : LocGadget Q₂ Loc₂ (Matrix Y X ℂ)}
    {S : Finset (Loc₁ ⊕ Loc₂)} (h : IsBenign Din Dout G lead rect S)
    {M : Matrix (Y × E) (X × E) ℂ} {N : Matrix (X × E) (Z × E) ℂ}
    (hM : ∀ e e', envBlock M e e' ∈ Submodule.span ℂ (pauliOutputs rect S.toRight))
    (hN : ∀ e e', envBlock N e e' ∈ Submodule.span ℂ (pauliOutputs lead S.toLeft)) :
    ∃ A : E → E → Matrix R' R ℂ, ∀ e e'',
      envBlock ((Dout ⊗ₖ (1 : Matrix E E ℂ)) * (M * N)) e e'' =
        ∑ e', (G ⊗ₖ A e e') * envBlock ((Din ⊗ₖ (1 : Matrix E E ℂ)) * N) e' e'' := by
  have hrect : ∀ e e', envBlock M e e' ∈
      correctOn Din Dout G ((Submodule.span ℂ (pauliOutputs lead S.toLeft) :
        Submodule ℂ (Matrix X Z ℂ)) : Set (Matrix X Z ℂ)) := by
    intro e e'
    rw [correctOn_span]
    refine Submodule.span_le.2 (fun x hx => ?_) (hM e e')
    obtain ⟨P, hP, rfl⟩ := hx
    exact h P hP
  choose A hA using hrect
  refine ⟨A, fun e e'' => ?_⟩
  rw [envBlock_kronecker_one_mul, envBlock_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [envBlock_kronecker_one_mul, ← Matrix.mul_assoc, hA e e' _ (hN e' e'')]

/-- **Theorem 14.1 with a persistent environment** (Gottesman, Theorem 14.1 and the remark after
its proof, p. 252: "by theorem 10.3, theorem 14.1 holds not only when faults produce Pauli errors,
but for arbitrary faults, including those chosen by an adversary"). A one-block gate exRec is
made of a leading EC circuit `C₁`, a gate gadget circuit `C₂` and a trailing EC circuit `C₃`
whose Pauli branches realize fault-tolerant frame gadgets on every fault path. Let `S` be a set
of at most `t` locations of the exRec, and let a persistent environment, in an arbitrary initial
state possibly entangled with the input, interact through arbitrary operators with the locations
of `S` (and evolve freely in between). Then the exRec with the environment is correct for
\*-decoding: after the \*-decoder, the exRec is `U_L ⊗ 𝒜` applied to the \*-decoded output of
the leading EC circuit, for one operator `𝒜` on the syndrome register and the environment. -/
theorem envExRec_correct_of_card_le {ι lam κ Φ₁ Φ₂ Φ₃ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ] {n₁ n₂ n₃ : ℕ}
    {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) {t : ℕ} (hd : S.DistGE (2 * t + 1)) {E₁ : PauliFrame.ECGadget ι Φ₁}
    {Gg : PauliFrame.GateGadget ι Φ₂} {E₃ : PauliFrame.ECGadget ι Φ₃}
    {w : Symp ι F2 → Symp ι F2} {Ubar U_L : Matrix _ _ ℂ} (hE₁ : E₁.IsFTEC S.hat t)
    (hG : Gg.IsFTGate S.hat t w) (hw : w 0 = 0) (hE₃ : E₃.IsFTEC S.hat t)
    (hU : Ubar * F.encoderMatrix z = F.encoderMatrix z * U_L)
    (C₁ : SeqGadget Q₁ n₁ (ι → F2) (ι → F2)) (C₂ : SeqGadget Q₂ n₂ (ι → F2) (ι → F2))
    (C₃ : SeqGadget Q₂ n₃ (ι → F2) (ι → F2))
    (h₁ : ∀ Ψ P, C₁.toLocGadget.IsPauliFault Ψ P →
      PauliFrame.RealizesEC S E₁ Ψ.card (C₁.toLocGadget.pauliBranch P))
    (h₂ : ∀ Ψ P, C₂.toLocGadget.IsPauliFault Ψ P →
      PauliFrame.RealizesGate S Gg Ubar Ψ.card (C₂.toLocGadget.pauliBranch P))
    (h₃ : ∀ Ψ P, C₃.toLocGadget.IsPauliFault Ψ P →
      PauliFrame.RealizesEC S E₃ Ψ.card (C₃.toLocGadget.pauliBranch P))
    {Sloc : Finset (Fin n₁ ⊕ (Fin n₂ ⊕ Fin n₃))} (hS : Sloc.card ≤ t)
    {U₁ : Fin n₁ → Matrix ((Q₁ → F2) × E) ((Q₁ → F2) × E) ℂ}
    {U₂ : Fin n₂ → Matrix ((Q₂ → F2) × E) ((Q₂ → F2) × E) ℂ}
    {U₃ : Fin n₃ → Matrix ((Q₂ → F2) × E) ((Q₂ → F2) × E) ℂ}
    (hU₁ : ∀ i, U₁ i ∈ C₁.interactions Sloc.toLeft i)
    (hU₂ : ∀ i, U₂ i ∈ C₂.interactions Sloc.toRight.toLeft i)
    (hU₃ : ∀ i, U₃ i ∈ C₃.interactions Sloc.toRight.toRight i) :
    ∃ A : E → E → Matrix (κ → F2) (κ → F2) ℂ, ∀ e e'',
      envBlock (((F.embed z)ᴴ ⊗ₖ (1 : Matrix E E ℂ)) *
          (C₃.envEval U₃ * C₂.envEval U₂ * C₁.envEval U₁)) e e'' =
        ∑ e', (U_L ⊗ₖ A e e') *
          envBlock (((F.embed z)ᴴ ⊗ₖ (1 : Matrix E E ℂ)) * C₁.envEval U₁) e' e'' := by
  have hben := isBenign_of_card_le F z hMin hd hE₁ hG hw hE₃ hU C₁.toLocGadget C₂.toLocGadget
    C₃.toLocGadget h₁ h₂ h₃ hS
  refine hben.envBlock_correct (fun e e' => ?_) (C₁.envBlock_mem_span hU₁)
  rw [envBlock_mul]
  exact Submodule.sum_mem _ fun e₁ _ =>
    mul_mem_span_pauliOutputs_mulComp (C₃.envBlock_mem_span hU₃ e e₁)
      (C₂.envBlock_mem_span hU₂ e₁ e')

end PersistentEnv
