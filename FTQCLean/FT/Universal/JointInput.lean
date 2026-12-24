/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.RealizedIn
import FTQCLean.FT.Universal.AnyInput

/-!
# Inputs that are mixed, entangled with the environment or entangled with a reference

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 with
Definition 10.1 (a computation starts with preparation locations) and Definitions 10.2, 10.3
(faults with a persistent environment).

A circuit that resets every qubit before using it has, under block-local faults, the same outcome
distributions whatever state its qubits start in: the register, the environments of the qubits
and a reference system that no location acts on start in an arbitrary joint density matrix (the
simulation is that of `FTQCLean.FT.Universal.AnyInput`). The class of noisy runs so obtained,
`QSpec.noisyJoint`, contains the runs on every pure input (`QSpec.exists_joint_withInput`) and has
the outcome distributions of the runs of the circuit on its own input (`QSpec.exists_real_joint`,
`QSpec.exists_advNoise_joint`).

## Main definitions

* `HilbertStrip.CMCircuit.ViewRealization.stateFrom`, `outFrom`: the run of a realization from
  an arbitrary joint state of the register and the environment.
* `HilbertStrip.CKFam.beside`, `ViewRealization.stateRef`, `outRef`: the run beside a reference
  system that no location acts on.
* `HilbertStrip.CMCircuit.JointRealization`: a realization with block-local faults started from
  an arbitrary joint state of the register, the environments and a reference.
* `HilbertMB.MemTower.QSpec.noisyJoint`: the noisy circuit of these realizations.

## Main statements

* `ViewRealization.partialTraceRight_stateRef`, `outRef_eq_outFrom`: the reference is traced
  out.
* `QSpec.exists_real_from`, `QSpec.exists_real_joint`: the outcome distribution of a run from a
  joint state is that of a run of the circuit on its own input, with the same fault path.
* `QSpec.exists_joint_withInput`, `QSpec.withInput_realizedIn_noisyJoint`,
  `QSpec.exists_advNoise_joint_of_withInput`: the runs on a pure input are in the class.
* `QSpec.noisyJoint_realizedIn`, `QSpec.exists_advNoise_joint`: noise on the class is noise on
  the circuit, with the same fault paths and rates.
* `QSpec.exists_real_withInput`, `QSpec.exists_advNoise_withInput`: the same for the runs on a
  pure input, the environment being in a product state with the register.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

/-- **A memory-controlled instrument acting beside a system it does not touch**: every Kraus
operator is extended by the identity of the system `S`. -/
def CKFam.beside {X M : Type} (S : Type) [DecidableEq S] (G : CKFam X M) : CKFam (X × S) M :=
  ⟨fun m => KFam.extOne (R := S) (G.fam m), G.nxt⟩

/-- **Tracing out a system no Kraus operator acts on**: the reduced state after an instrument
acting beside the system `S` is the action of the instrument on the reduced state. -/
theorem CKFam.partialTraceRight_step_beside {X M : Type} [Fintype X]
    [Fintype M] [DecidableEq M] (S : Type) [Fintype S] [DecidableEq S] (G : CKFam X M)
    (ρ : M → Matrix (X × S) (X × S) ℂ) (m' : M) :
    partialTraceRight ((G.beside S).step ρ m') =
      G.step (fun m => partialTraceRight (ρ m)) m' := by
  change partialTraceRightLM (∑ m, ∑ k, _) = _
  simp only [map_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
  rw [apply_ite partialTraceRightLM, map_zero]
  exact if_congr Iff.rfl (partialTraceRight_kronecker_conj_of_right_isometry _ _
      (by rw [conjTranspose_one, Matrix.one_mul]) _) rfl

namespace CMCircuit

namespace ViewRealization

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
  {C : CMCircuit n L M Out} {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}

/-- **The run from an arbitrary joint state**: the classical-quantum state after the first `t`
locations of the realization, when the register and the environment start in the joint state
`ρ₀` (the initial state `env` of the environment recorded in the realization is not used). -/
def stateFrom (r : C.ViewRealization R F) (ρ₀ : Matrix (L × R) (L × R) ℂ) (t : ℕ) :
    M → Matrix (L × R) (L × R) ℂ :=
  (CKFam.chain r.toRealization.locN 0 t).step (Pi.single C.m0 ρ₀)

/-- **The outcome distribution of the run from the joint state `ρ₀`.** -/
noncomputable def outFrom [DecidableEq Out] (r : C.ViewRealization R F)
    (ρ₀ : Matrix (L × R) (L × R) ℂ) (o : Out) : ℝ :=
  ∑ m, ∑ x with C.read m x = o, ∑ e, (r.stateFrom ρ₀ (n + 2) m (x, e) (x, e)).re

/-- The run from the product of the input of the circuit and the state of the environment is
the run of the realization. -/
theorem stateFrom_inState (r : C.ViewRealization R F) (t : ℕ) :
    r.stateFrom (C.inState ⊗ₖ r.env) t = r.toRealization.state t :=
  rfl

/-- The outcome distribution of the run from the product of the input of the circuit and the
state of the environment is that of the realization. -/
theorem outFrom_inState [DecidableEq Out] (r : C.ViewRealization R F) :
    r.outFrom (C.inState ⊗ₖ r.env) = r.out :=
  rfl

/-- The run from a joint state before the first location. -/
theorem stateFrom_zero (r : C.ViewRealization R F) (ρ₀ : Matrix (L × R) (L × R) ℂ) :
    r.stateFrom ρ₀ 0 = Pi.single C.m0 ρ₀ :=
  CKFam.step_one (X := L × R) (M := M) (Pi.single C.m0 ρ₀)

/-- The run from a joint state after one more location of the circuit. -/
theorem stateFrom_succ_of_lt (r : C.ViewRealization R F) (ρ₀ : Matrix (L × R) (L × R) ℂ)
    {t : ℕ} (ht : t < n + 2) (m' : M) :
    r.stateFrom ρ₀ (t + 1) m' = ∑ m, ∑ k,
      if C.upd ⟨t, ht⟩ m (r.outc ⟨t, ht⟩ (C.gate ⟨t, ht⟩ m) k) = m' then
        r.op ⟨t, ht⟩ (C.gate ⟨t, ht⟩ m) k * r.stateFrom ρ₀ t m *
          (r.op ⟨t, ht⟩ (C.gate ⟨t, ht⟩ m) k)ᴴ else 0 := by
  rw [stateFrom, CKFam.chain, CKFam.step_comp, zero_add, CMCircuit.Realization.locN,
    dite_eq_left ht]
  rfl

/-- The run from a joint state is unchanged after the last location. -/
theorem stateFrom_succ_of_le (r : C.ViewRealization R F) (ρ₀ : Matrix (L × R) (L × R) ℂ)
    {t : ℕ} (ht : n + 2 ≤ t) : r.stateFrom ρ₀ (t + 1) = r.stateFrom ρ₀ t := by
  rw [stateFrom, CKFam.chain, CKFam.step_comp, zero_add, CMCircuit.Realization.locN,
    dite_eq_right (Nat.not_lt.2 ht), CKFam.step_one]
  rfl

/-- **The run beside a reference**: the classical-quantum state after the first `t` locations
when the register, the environment and a reference system `S` start in the joint state `ρ₀` and
no location acts on the reference. -/
def stateRef (r : C.ViewRealization R F) (S : Type) [Fintype S] [DecidableEq S]
    (ρ₀ : Matrix ((L × R) × S) ((L × R) × S) ℂ) (t : ℕ) :
    M → Matrix ((L × R) × S) ((L × R) × S) ℂ :=
  (CKFam.chain (fun t => (r.toRealization.locN t).beside S) 0 t).step (Pi.single C.m0 ρ₀)

/-- **The outcome distribution of the run beside a reference.** -/
noncomputable def outRef [DecidableEq Out] (r : C.ViewRealization R F) (S : Type) [Fintype S]
    [DecidableEq S] (ρ₀ : Matrix ((L × R) × S) ((L × R) × S) ℂ) (o : Out) : ℝ :=
  ∑ m, ∑ x with C.read m x = o, ∑ e, ∑ s,
    (r.stateRef S ρ₀ (n + 2) m ((x, e), s) ((x, e), s)).re

/-- **The reference is traced out**: the reduced state of the register and the environment in
the run beside a reference is the run from the reduced initial state. -/
theorem partialTraceRight_stateRef (r : C.ViewRealization R F) (S : Type) [Fintype S]
    [DecidableEq S] (ρ₀ : Matrix ((L × R) × S) ((L × R) × S) ℂ) (t : ℕ) (m : M) :
    partialTraceRight (r.stateRef S ρ₀ t m) = r.stateFrom (partialTraceRight ρ₀) t m := by
  induction t generalizing m with
  | zero =>
    have h0 : r.stateRef S ρ₀ 0 = Pi.single C.m0 ρ₀ :=
      CKFam.step_one (X := (L × R) × S) (M := M) (Pi.single C.m0 ρ₀)
    rw [h0, stateFrom_zero]
    by_cases hm : m = C.m0
    · subst hm
      simp only [Pi.single_eq_same]
    · simp only [Pi.single_eq_of_ne hm]
      exact map_zero (partialTraceRightLM (α := L × R) (β := S))
  | succ t ih =>
    have hR : r.stateRef S ρ₀ (t + 1) =
        ((r.toRealization.locN t).beside S).step (r.stateRef S ρ₀ t) := by
      rw [stateRef, CKFam.chain, CKFam.step_comp, zero_add]
      rfl
    have hF : r.stateFrom (partialTraceRight ρ₀) (t + 1) =
        (r.toRealization.locN t).step (r.stateFrom (partialTraceRight ρ₀) t) := by
      rw [stateFrom, CKFam.chain, CKFam.step_comp, zero_add]
      rfl
    rw [hR, hF]
    exact (CKFam.partialTraceRight_step_beside S _ _ m).trans
      (congrArg (fun ρ => (r.toRealization.locN t).step ρ m) (funext ih))

/-- **The outcome distribution does not see the reference**: it is that of the run from the
reduced initial state of the register and the environment. -/
theorem outRef_eq_outFrom [DecidableEq Out] (r : C.ViewRealization R F) (S : Type) [Fintype S]
    [DecidableEq S] (ρ₀ : Matrix ((L × R) × S) ((L × R) × S) ℂ) :
    r.outRef S ρ₀ = r.outFrom (partialTraceRight ρ₀) := by
  funext o
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun e _ => ?_
  rw [← partialTraceRight_stateRef, partialTraceRight_apply, Complex.re_sum]

end ViewRealization

section Joint

variable {n : ℕ} {M Out : Type} {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb]
  [DecidableEq Lb] (C : CMCircuit n (B → Lb) M Out) (blk : Fin (n + 2) → Finset B)

/-- **A realization with block-local faults seeing the selected gate, started from an arbitrary
joint state**: the register, the environments of the blocks and a reference system `Ref` that no
location acts on start in the density matrix `init`. The locations are those of `real`; the
initial state of the environment recorded in `real` is not used. -/
structure JointRealization (F : Finset (Fin (n + 2))) : Type 1 where
  /-- The environment of a block. -/
  Eb : Type
  [instFintypeEb : Fintype Eb]
  [instDecEqEb : DecidableEq Eb]
  /-- The reference system. -/
  Ref : Type
  [instFintypeRef : Fintype Ref]
  [instDecEqRef : DecidableEq Ref]
  /-- The locations. -/
  real : C.ViewLocalRealization blk Eb F
  /-- The initial state of the register, the environments and the reference. -/
  init : Matrix (((B → Lb) × (B → Eb)) × Ref) (((B → Lb) × (B → Eb)) × Ref) ℂ
  init_psd : init.PosSemidef
  init_trace : init.trace = 1

attribute [instance] JointRealization.instFintypeEb JointRealization.instDecEqEb
  JointRealization.instFintypeRef JointRealization.instDecEqRef

variable {C blk}

/-- **The outcome distribution of a realization started from a joint state.** -/
noncomputable def JointRealization.out [Fintype M] [DecidableEq M] [DecidableEq Out]
    {F : Finset (Fin (n + 2))} (r : C.JointRealization blk F) : Out → ℝ :=
  r.real.toViewRealization.outRef r.Ref r.init

end Joint

end CMCircuit

end HilbertStrip

namespace HilbertMB

namespace MemTower

open HilbertStrip

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [DecidableEq Out]

omit [DecidableEq Out] in
/-- **A joint initial state read out**: the register in `a`, and the environment with its copy
register in the joint state `ρ₀` (the copy register holding the register part of `ρ₀`), read with
every qubit taken from the copy register, is `ρ₀`. -/
theorem readOut_univ_joint {Eb : Type} (a : (Q → F2) → ℂ) (ha : (vecMulVec a (star a)).trace = 1)
    (ρ₀ : Matrix ((Q → F2) × (Q → Eb)) ((Q → F2) × (Q → Eb)) ℂ) :
    readOut univ (vecMulVec a (star a) ⊗ₖ ρ₀.submatrix (envEquiv.trans (Equiv.prodComm _ _))
      (envEquiv.trans (Equiv.prodComm _ _))) = ρ₀ := by
  have hs : ∑ c, a c * star (a c) = 1 := by simpa [trace, vecMulVec_apply] using ha
  ext ⟨x, e⟩ ⟨x', e'⟩
  simp only [readOut_apply, partialTraceRight_apply, submatrix_apply, Function.comp_apply,
    swapOn, mixOn_univ, copyEquiv, envEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    kroneckerMap_apply, vecMulVec_apply, Pi.star_apply, Equiv.trans_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [← Finset.sum_mul, hs, one_mul]

/-- **A run from an arbitrary joint state is a run on the own input**: for a circuit that
resets every qubit before using it, a realization with block-local faults started from any
density matrix `ρ₀` of the register and the environments has the outcome distribution of a
realization of the circuit on its own input, with the same fault path (the environment of a
qubit carries a copy of the qubit, which its first location hands to the register). -/
theorem QSpec.exists_real_from {A : QSpec Q n Out} (h : A.ResetFirst) {Eb : Type} [Fintype Eb]
    [DecidableEq Eb] {F : Finset (Fin (n + 2))}
    (r : A.circuit.ViewLocalRealization A.layout.blk Eb F)
    (ρ₀ : Matrix ((Q → F2) × (Q → Eb)) ((Q → F2) × (Q → Eb)) ℂ) (hρ : ρ₀.PosSemidef)
    (htr : ρ₀.trace = 1) :
    ∃ r' : A.circuit.AnyViewRealization A.layout.blk F,
      r'.real.toViewRealization.out = r.toViewRealization.outFrom ρ₀ := by
  choose jq hjq hfirst using h
  have hinj : Function.Injective jq := fun q₁ q₂ he => by
    have h1 := hjq q₁
    have h2 := hjq q₂
    rw [he] at h1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2 <;> simp_all
  let r0 : (A.withInput A.input A.input_norm).circuit.ViewLocalRealization
      (A.withInput A.input A.input_norm).layout.blk Eb F := r
  let g := (envEquiv (Q := Q) (Eb := Eb)).trans (Equiv.prodComm _ _)
  let c := copyReal A A.input A.input_norm jq r0 hjq
  let r' : A.circuit.ViewLocalRealization A.layout.blk (Eb × F2) F :=
    { c with
      env := ρ₀.submatrix g g
      env_psd := hρ.submatrix g
      env_trace := by rw [trace_submatrix_equiv]; exact htr }
  have key : ∀ t (m : Q → F2), r.toViewRealization.stateFrom ρ₀ t m =
      readOut (unread jq t) (r'.toRealization.state t m) := by
    intro t
    induction t with
    | zero =>
      intro m
      rw [CMCircuit.ViewRealization.stateFrom_zero, CMCircuit.ViewRealization.state_zero,
        Pi.single_apply, Pi.single_apply]
      have hU : unread jq 0 = univ := by
        ext
        simp [unread]
      rw [hU]
      split_ifs
      · exact (readOut_univ_joint A.input A.circuit.inState_trace ρ₀).symm
      · exact (map_zero _).symm
    | succ t ih =>
      intro m'
      by_cases ht : t < n + 2
      · rw [CMCircuit.ViewRealization.stateFrom_succ_of_lt _ _ ht,
          CMCircuit.ViewRealization.state_succ_of_lt _ ht, map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_sum, ih m]
        exact sum_readOut_copyOp (ψ := A.input) (hψ := A.input_norm) (r := r0) hjq hfirst
          hinj ht m m' _
      · have hU : unread jq (t + 1) = unread jq t := by
          ext q
          simp only [unread, mem_filter, mem_univ, true_and]
          have := (jq q).isLt
          omega
        rw [CMCircuit.ViewRealization.stateFrom_succ_of_le _ _ (Nat.not_lt.1 ht),
          CMCircuit.ViewRealization.state_succ_of_le _ (Nat.not_lt.1 ht), hU, ih m']
  refine ⟨⟨Eb × F2, r'⟩, funext fun o => ?_⟩
  have hU : unread jq (n + 2) = ∅ := by
    ext q
    simp only [unread, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_le]
    exact (jq q).isLt
  refine Finset.sum_congr rfl fun (m : Q → F2) _ => Finset.sum_congr rfl fun (x : Q → F2) _ => ?_
  change ∑ e : Q → Eb × F2, (r'.toRealization.state (n + 2) m (x, e) (x, e)).re =
    ∑ e : Q → Eb, (r.toViewRealization.stateFrom ρ₀ (n + 2) m (x, e) (x, e)).re
  rw [key (n + 2) m, hU, ← Complex.re_sum, ← Complex.re_sum, sum_readOut_empty]

/-- **A run from a joint state with a reference is a run on the own input**: for a circuit that
resets every qubit before using it, a realization started from any density matrix of the
register, the environments and a reference has the outcome distribution of a realization of
the circuit on its own input, with the same fault path. -/
theorem QSpec.exists_real_joint {A : QSpec Q n Out} (h : A.ResetFirst)
    {F : Finset (Fin (n + 2))} (r : A.circuit.JointRealization A.layout.blk F) :
    ∃ r' : A.circuit.AnyViewRealization A.layout.blk F,
      r'.real.toViewRealization.out = r.out := by
  obtain ⟨r', hr'⟩ := QSpec.exists_real_from h r.real (partialTraceRight r.init)
    r.init_psd.partialTraceRight ((trace_partialTraceRight _).trans r.init_trace)
  exact ⟨r', hr'.trans (r.real.toViewRealization.outRef_eq_outFrom r.Ref r.init).symm⟩

/-- **The runs on a pure input are runs from a joint state**: a realization with block-local
faults of the circuit run on the pure input `ψ` has the outcome distribution of a realization
of the circuit started from a joint state (the product of `ψ` and the state of the
environment, with a trivial reference), with the same fault path. -/
theorem QSpec.exists_joint_withInput (A : QSpec Q n Out) (ψ : (Q → F2) → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset (Fin (n + 2))}
    (r : (A.withInput ψ hψ).circuit.ViewLocalRealization (A.withInput ψ hψ).layout.blk Eb F) :
    ∃ r' : A.circuit.JointRealization A.layout.blk F, r'.out = r.toViewRealization.out := by
  let real' : A.circuit.ViewLocalRealization A.layout.blk Eb F :=
    { env := r.env, env_psd := r.env_psd, env_trace := r.env_trace, I := r.I, op := r.op,
      outc := r.outc, tp := r.tp, ideal := r.ideal, loc_local := r.loc_local }
  refine ⟨⟨Eb, Unit, real',
    ((A.withInput ψ hψ).circuit.inState ⊗ₖ r.env) ⊗ₖ (1 : Matrix Unit Unit ℂ), ?_, ?_⟩, ?_⟩
  · exact ((posSemidef_vecMulVec_self_star _).kronecker r.env_psd).kronecker PosSemidef.one
  · rw [trace_kronecker, trace_kronecker, (A.withInput ψ hψ).circuit.inState_trace, r.env_trace]
    simp
  · change real'.toViewRealization.outRef Unit _ = _
    rw [CMCircuit.ViewRealization.outRef_eq_outFrom, partialTraceRight_kronecker]
    simp only [trace_one, Fintype.card_unit, Nat.cast_one, one_smul]
    exact r.toViewRealization.outFrom_inState

/-- **Realizations do not depend on the input of a circuit that resets first**: a realization
with block-local faults of the circuit run on the pure input `ψ` has the outcome distribution of
a realization of the circuit on its own input, with the same fault path. -/
theorem QSpec.exists_real_withInput {A : QSpec Q n Out} (h : A.ResetFirst)
    (ψ : (Q → F2) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    {F : Finset (Fin (n + 2))}
    (r : (A.withInput ψ hψ).circuit.ViewLocalRealization (A.withInput ψ hψ).layout.blk Eb F) :
    ∃ r' : A.circuit.AnyViewRealization A.layout.blk F,
      r'.real.toViewRealization.out = r.toViewRealization.out := by
  obtain ⟨r₁, h₁⟩ := QSpec.exists_joint_withInput A ψ hψ r
  obtain ⟨r₂, h₂⟩ := QSpec.exists_real_joint h r₁
  exact ⟨r₂, h₂.trans h₁⟩

variable [Fintype Out]

/-- **The noisy circuit started from arbitrary joint states**: the realizations with block-local
faults seeing the selected gate of a circuit that resets every qubit before using it, the
register, the environments of the qubits and a reference no location acts on starting in an
arbitrary density matrix. -/
noncomputable def QSpec.noisyJoint (A : QSpec Q n Out) (h : A.ResetFirst) :
    NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out where
  Real F := A.circuit.JointRealization A.layout.blk F
  out r := r.out
  ideal := A.circuit.ideal
  isProbDist_out r := by
    obtain ⟨r', hr'⟩ := QSpec.exists_real_joint h r
    rw [← hr']
    exact r'.real.toViewRealization.isProbDist_out
  isProbDist_ideal := A.circuit.isProbDist_ideal
  out_empty r := by
    obtain ⟨r', hr'⟩ := QSpec.exists_real_joint h r
    rw [← hr']
    exact r'.real.toViewRealization.out_eq_ideal_of_empty

/-- **The noise on arbitrary joint initial states of a circuit that resets first is block-local
noise of the circuit**, with the same fault path. -/
theorem QSpec.noisyJoint_realizedIn {A : QSpec Q n Out} (h : A.ResetFirst) :
    (A.noisyJoint h).RealizedIn (A.circuit.noisyViewAny A.layout.blk) :=
  fun _ r => QSpec.exists_real_joint h r

/-- **The runs on a pure input are in the class of the runs from joint states**, with the same
fault path. -/
theorem QSpec.withInput_realizedIn_noisyJoint {A : QSpec Q n Out} (h : A.ResetFirst)
    (ψ : (Q → F2) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    ((A.withInput ψ hψ).circuit.noisyViewAny (A.withInput ψ hψ).layout.blk).RealizedIn
      (A.noisyJoint h) :=
  fun F r =>
    let ri : (A.withInput ψ hψ).circuit.AnyViewRealization (A.withInput ψ hψ).layout.blk F := r
    QSpec.exists_joint_withInput A ψ hψ ri.real

/-- **Adversarial noise does not depend on the initial state of a circuit that resets first**:
noise on the circuit started from arbitrary joint states of the register, the environments and
a reference has the outcome distribution of noise with the same rates on the circuit run on its
own input. -/
theorem QSpec.exists_advNoise_joint {A : QSpec Q n Out} (h : A.ResetFirst) {I : Type}
    [Fintype I] (ν : AdvNoise (A.noisyJoint h) I) :
    ∃ ν' : AdvNoise (A.circuit.noisyViewAny A.layout.blk) I,
      ν'.out = ν.out ∧ ν'.rate = ν.rate :=
  (QSpec.noisyJoint_realizedIn h).exists_advNoise ν

/-- **Noise on the runs on a pure input is noise on the runs from joint states**: adversarial
noise on the circuit run on the pure input `ψ` has the outcome distribution of noise with the
same rates on the circuit started from arbitrary joint states. -/
theorem QSpec.exists_advNoise_joint_of_withInput {A : QSpec Q n Out} (h : A.ResetFirst)
    (ψ : (Q → F2) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) {I : Type} [Fintype I]
    (ν : AdvNoise ((A.withInput ψ hψ).circuit.noisyViewAny (A.withInput ψ hψ).layout.blk) I) :
    ∃ ν' : AdvNoise (A.noisyJoint h) I, ν'.out = ν.out ∧ ν'.rate = ν.rate :=
  (QSpec.withInput_realizedIn_noisyJoint h ψ hψ).exists_advNoise ν

/-- **Adversarial noise does not depend on the input of a circuit that resets first**: noise on
the circuit run on the pure input `ψ` has the outcome distribution of noise with the same rates
on the circuit run on its own input. -/
theorem QSpec.exists_advNoise_withInput {A : QSpec Q n Out} (h : A.ResetFirst)
    (ψ : (Q → F2) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) {I : Type} [Fintype I]
    (ν : AdvNoise ((A.withInput ψ hψ).circuit.noisyViewAny (A.withInput ψ hψ).layout.blk) I) :
    ∃ ν' : AdvNoise (A.circuit.noisyViewAny A.layout.blk) I,
      ν'.out = ν.out ∧ ν'.rate = ν.rate :=
  ((QSpec.withInput_realizedIn_noisyJoint h ψ hψ).trans
    (QSpec.noisyJoint_realizedIn h)).exists_advNoise ν

end MemTower

end HilbertMB
