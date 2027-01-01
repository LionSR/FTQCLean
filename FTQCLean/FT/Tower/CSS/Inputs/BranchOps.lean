/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Circuits.CSSInputRelabel
import FTQCLean.FT.Tower.CSS.Inputs.SigmaTensorOutTrace
import FTQCLean.FT.Tower.CSS.Inputs.TowerOutState
import FTQCLean.FT.Tower.Unencode.PreparesStep

/-!
# The Born rule of a CSS circuit after independent branch operators on blocks

Gottesman (`arXiv:1310.2984v3`, Section 2, lines 95–125) has one circuit acting on one register
of qubits, from the all-zero state. The towers of Sections 6–7 run on disjoint blocks of that
register, and each leaves, at a record of its own, the unnormalized state `∑_j A_j ρ₀ A_j†` of
the branches `j` with that record. This file shows that a CSS circuit fed with the tensor product
of such states, placed on some qubits of the register with the other qubits in `|0⟩`, has the
Born-rule record distribution of the joint operators `K_m (⊗_i A_i(j_i) ⊗ 1)` acting on
`|0…0⟩`, summed over the joint branches `(j, m)` with the given records
(`CSSInput.recDistI_outExt_sigmaTensor_branches`): the branch operators of the blocks and the
Kraus operators of the circuit compose as operators on one register.

A circuit with designated output qubits has such a description, its branch operators being the
noisy Kraus operators of its branches (`FTQCLean.Tower.OutCirc.Branches.ofCirc`).

## Main definitions

* `FTQCLean.Tower.OutCirc.Branches`: branch operators on the qubits of a circuit with output
  qubits, with their records, as functions of the faults.
* `FTQCLean.Tower.OutCirc.Branches.state`, `FTQCLean.Tower.OutCirc.Branches.Realizes`: the state
  of the branches with a given record, and the statement that a family of outputs is its partial
  trace onto the output qubits.
* `FTQCLean.Tower.OutCirc.Branches.ofCirc`: the branches of the noisy circuit itself.

## Main statements

* `CSSInput.mul_ρ₀_mul_conjTranspose_apply`, `CSSInput.sigmaTensor_sum_conj_ρ₀`,
  `CSSInput.outExt_conj_ρ₀`: the algebra of pure branch states on blocks and on a register.
* `CSSInput.recDistI_smul_of_im`: the Born law is homogeneous for real scalars.
* `CSSInput.recDistI_outExt_sigmaTensor_branches`: the Born law of a CSS circuit on the tensor
  product of the branch states of blocks is the Born rule of the joint operators.
* `FTQCLean.Tower.OutCirc.Branches.im_trace_eq_zero`: the trace of a realized output is real.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Section 2, lines 95–125, and
Sections 6–7.
-/

open Matrix Finset CSSTower FTQCLean.Tower

namespace CSSInput

/-! ### Pure branch states -/

section Pure

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **An entry of a pure branch state**: `(K ρ₀ K†) u v = K u 0 · conj (K v 0)`, with
`ρ₀ = |0…0⟩⟨0…0|`. -/
theorem mul_ρ₀_mul_conjTranspose_apply (K : Matrix (Q → F2) (Q → F2) ℂ) (u v : Q → F2) :
    (K * (Matrix.pureProj (Pi.single 0 1) : Matrix (Q → F2) (Q → F2) ℂ) * Kᴴ) u v
      = K u 0 * star (K v 0) := by
  simp [Matrix.mul_apply, Matrix.pureProj, vecMulVec_apply, Pi.single_apply]

/-- The trace of a pure branch state is real. -/
theorem im_trace_mul_ρ₀_mul_conjTranspose (K : Matrix (Q → F2) (Q → F2) ℂ) :
    (K * (Matrix.pureProj (Pi.single 0 1) : Matrix (Q → F2) (Q → F2) ℂ) * Kᴴ).trace.im = 0 := by
  rw [Matrix.trace, Complex.im_sum]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [diag_apply, mul_ρ₀_mul_conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_im]

variable {O : Type} [Fintype O] [DecidableEq O] (out : O ↪ Q)

omit [DecidableEq O] in
/-- **The extension by `|0⟩` is additive over finite sums.** -/
theorem outExt_sum {ι : Type} (s : Finset ι) (σ : ι → Matrix (O → F2) (O → F2) ℂ) :
    outExt out (∑ a ∈ s, σ a) = ∑ a ∈ s, outExt out (σ a) := by
  ext u v
  simp only [outExt, Matrix.of_apply, Matrix.sum_apply]
  split_ifs <;> simp

/-- **A pure branch state extended by `|0⟩` is the branch state of the placed operator**:
`(K ρ₀ K†) ⊗ |0…0⟩⟨0…0| = (K ⊗ 1) ρ₀ (K ⊗ 1)†`. -/
theorem outExt_conj_ρ₀ (K : Matrix (O → F2) (O → F2) ℂ) :
    outExt out (K * (Matrix.pureProj (Pi.single 0 1)) * Kᴴ) =
      ManyBody.placeAlong (X := fun _ => F2) out K * (Matrix.pureProj (Pi.single 0 1)) *
        (ManyBody.placeAlong (X := fun _ => F2) out K)ᴴ := by
  ext u v
  rw [mul_ρ₀_mul_conjTranspose_apply, outExt, Matrix.of_apply, mul_ρ₀_mul_conjTranspose_apply,
    ManyBody.placeAlong_apply, ManyBody.placeAlong_apply]
  have hc : ∀ w : Q → F2, ((∀ r : OutRest out, w r.val = 0) ↔
      ∀ q, (∀ o, out o ≠ q) → w q = (0 : Q → F2) q) :=
    fun w => ⟨fun h q hq => h ⟨q, hq⟩, fun h r => h r.val r.property⟩
  simp only [hc, Pi.zero_apply]
  split_ifs <;> first | rfl | simp_all

end Pure

/-! ### Tensor products of branch states -/

section Sigma

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ι → Type} [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (B i)]

/-- **The tensor product of sums of branch states** is the sum, over the joint choices of a
branch in every block, of the branch states of the tensor products of the branch operators. -/
theorem sigmaTensor_sum_conj_ρ₀ {J : ι → Type} (A : ∀ i, J i → Matrix (B i → F2) (B i → F2) ℂ)
    (S : ∀ i, Finset (J i)) :
    sigmaTensor (fun i => ∑ a ∈ S i, A i a * (Matrix.pureProj (Pi.single 0 1)) * (A i a)ᴴ) =
      ∑ a ∈ Fintype.piFinset S, sigmaTensor (fun i => A i (a i))
        * (Matrix.pureProj (Pi.single 0 1)) *
        (sigmaTensor fun i => A i (a i))ᴴ := by
  ext u v
  have h : ∀ (M : ∀ i, Matrix (B i → F2) (B i → F2) ℂ) (u v : (Σ i, B i) → F2),
      sigmaTensor M u v = ∏ i, M i (fun q => u ⟨i, q⟩) fun q => v ⟨i, q⟩ := fun _ _ _ => rfl
  simp only [h, Matrix.sum_apply, mul_ρ₀_mul_conjTranspose_apply]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_mul_distrib, star_prod]
  rfl

end Sigma

/-! ### The Born rule of the joint operators -/

section Born

variable {Out : Type} (C : Circuit Out)

/-- **The Born law is homogeneous for real scalars**: for `c` with zero imaginary part,
the record distribution on `c ρ` is `Re c` times that on `ρ`. -/
theorem recDistI_smul_of_im {c : ℂ} (hc : c.im = 0) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ)
    (F : C.L → Fault) (r : C.L → Bool) :
    recDistI C (c • ρ) F r = c.re * recDistI C ρ F r := by
  unfold recDistI
  have e : (∑ m, if C.qrecord F m = r then C.krausOf F m * (c • ρ) * (C.krausOf F m)ᴴ else 0) =
      c • ∑ m, if C.qrecord F m = r then C.krausOf F m * ρ * (C.krausOf F m)ᴴ else 0 := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  rw [e, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, hc, zero_mul, sub_zero]

/-- **The Born law on a sum of branch states** is the sum, over the branches `a` and the
branches `m` of the circuit with record `r`, of the squared norms `tr (K_m M_a ρ₀ (K_m M_a)†)`
of the joint operators. -/
theorem recDistI_sum_conj_ρ₀ {α : Type} (s : Finset α) (M : α → Matrix (C.Q → F2) (C.Q → F2) ℂ)
    (F : C.L → Fault) (r : C.L → Bool) :
    recDistI C (∑ a ∈ s, M a * (Matrix.pureProj (Pi.single 0 1)) * (M a)ᴴ) F r =
      ∑ a ∈ s, ∑ m, if C.qrecord F m = r then
        (trace (C.krausOf F m * M a * (Matrix.pureProj (Pi.single 0 1)) * (C.krausOf F m
          * M a)ᴴ)).re else 0 := by
  unfold recDistI
  rw [Finset.sum_comm]
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  rw [Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs
  · rw [Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · simp

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ι → Type} [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (B i)]

/-- **The Born rule of the joint operators** (Gottesman `arXiv:1310.2984v3`, Section 2,
lines 95–125: one circuit on one register, from the all-zero state; Sections 6–7: towers on
disjoint qubits). Let every block `i` be in the state `∑_{a ∈ S i} A_i(a) ρ₀ A_i(a)†` of its
branches `a ∈ S i`, and let the tensor product of these states be placed along `e` on the qubits
of a CSS circuit `C`, its other qubits in `|0⟩`. The Born-rule probability of the record `r` of
`C` is the sum, over the joint choices `a` of a branch in every block and the branches `m` of `C`
with record `r`, of the squared norm `tr (J ρ₀ J†)` of the joint operator
`J = K_m (⊗_i A_i(a_i) ⊗ 1)` on the qubits of `C`. -/
theorem recDistI_outExt_sigmaTensor_branches (e : (Σ i, B i) ↪ C.Q) {J : ι → Type}
    (A : ∀ i, J i → Matrix (B i → F2) (B i → F2) ℂ) (S : ∀ i, Finset (J i)) (F : C.L → Fault)
    (r : C.L → Bool) :
    recDistI C (outExt e (sigmaTensor fun i => ∑ a ∈ S i, A i a * (Matrix.pureProj (Pi.single 0 1))
      * (A i a)ᴴ)) F r =
      ∑ a ∈ Fintype.piFinset S, ∑ m, if C.qrecord F m = r then
        (trace (C.krausOf F m *
            ManyBody.placeAlong (X := fun _ => F2) e (sigmaTensor fun i => A i (a i)) *
              (Matrix.pureProj (Pi.single 0 1)) *
          (C.krausOf F m *
            ManyBody.placeAlong (X := fun _ => F2) e (sigmaTensor fun i => A i (a i)))ᴴ)).re
        else 0 := by
  rw [sigmaTensor_sum_conj_ρ₀, outExt_sum]
  simp only [outExt_conj_ρ₀]
  exact recDistI_sum_conj_ρ₀ C _ _ F r

end Born

end CSSInput

namespace FTQCLean.Tower.OutCirc

variable {Out O : Type} [Fintype O] [DecidableEq O] (X : OutCirc Out O)

/-- **Branch operators of a circuit with output qubits** (Gottesman `arXiv:1310.2984v3`,
Section 2, lines 95–125: a circuit acts on its qubits from the all-zero state, every outcome
labelling a branch): for faults `F` at the locations, a finite set `J` of branches, the operator
`op F j` of the branch `j` on all the qubits of the circuit, and its record `record F j`. -/
structure Branches where
  /-- The branches. -/
  J : Type
  /-- There are finitely many branches. -/
  [fintype : Fintype J]
  /-- Branches can be compared. -/
  [decEq : DecidableEq J]
  /-- The operator of a branch on all the qubits of the circuit, for the faults `F`. -/
  op : (X.circ.Loc → Symp X.circ.Q F2) → J → Matrix (X.circ.Q → F2) (X.circ.Q → F2) ℂ
  /-- The record of a branch, for the faults `F`. -/
  record : (X.circ.Loc → Symp X.circ.Q F2) → J → X.circ.Loc → F2

attribute [instance] Branches.fintype Branches.decEq

namespace Branches

variable {X} (R : X.Branches)

/-- **The state of the branches with a record**: with faults `F`, the sum of the unnormalized
states `A_j ρ₀ A_j†` of the branches `j` with record `s'`. -/
noncomputable def state (F : X.circ.Loc → Symp X.circ.Q F2) (s' : X.circ.Loc → F2) :
    Matrix (X.circ.Q → F2) (X.circ.Q → F2) ℂ :=
  ∑ j with R.record F j = s', R.op F j * (Matrix.pureProj (Pi.single 0 1)) * (R.op F j)ᴴ

/-- **The branches realize a family of outputs**: at all faults `F` and records `s'`, the output
`outs F s'` is the partial trace of the state of the branches with record `s'` onto the output
qubits. -/
def Realizes (outs : (X.circ.Loc → Symp X.circ.Q F2) → (X.circ.Loc → F2) →
    Matrix (O → F2) (O → F2) ℂ) : Prop :=
  ∀ F s', outs F s' = outTrace X.out (R.state F s')

/-- **The trace of a realized output is real.** -/
theorem im_trace_eq_zero {outs : (X.circ.Loc → Symp X.circ.Q F2) → (X.circ.Loc → F2) →
    Matrix (O → F2) (O → F2) ℂ} (h : R.Realizes outs) (F : X.circ.Loc → Symp X.circ.Q F2)
    (s' : X.circ.Loc → F2) : (outs F s').trace.im = 0 := by
  rw [h, Noiseless.trace_outTrace, state, Matrix.trace_sum, Complex.im_sum]
  exact Finset.sum_eq_zero fun j _ => CSSInput.im_trace_mul_ρ₀_mul_conjTranspose _

variable (X) in
open FTQCLean.Semantics in
/-- **The branches of the noisy circuit**: the raw measurement readouts `r` of the faulted
circuit, with the noisy Kraus operators of the branches with readout `r` and their records per
location. They realize the output state of the circuit (`OutCirc.realizes_ofCirc`). -/
noncomputable def ofCirc : X.Branches where
  J := Fin X.circ.frag.flat.numMeas → F2
  op F r := (FlatCircuit.toFaultedQICCircuit X.circ.frag.flat (X.circ.frag.stepFault F)).kraus
    StabGate.ev ((FlatCircuit.rawFaultedReadoutEquiv _ _).symm r)
  record _ r := X.circ.frag.locRecord r

end Branches

omit [DecidableEq O] in
open FTQCLean.Semantics in
/-- **The branches of the noisy circuit realize its output state** (`OutCirc.towerOut`,
`OutCirc.branchState`): the branches of the faulted circuit are reindexed by their raw
readouts. -/
theorem realizes_ofCirc : (Branches.ofCirc X).Realizes X.towerOut := by
  intro F s'
  rw [towerOut, branchState, Branches.state, sum_filter, sum_filter]
  refine congrArg (outTrace X.out)
    (Fintype.sum_equiv (M := Matrix (X.circ.Q → F2) (X.circ.Q → F2) ℂ)
    (FlatCircuit.rawFaultedReadoutEquiv _ (X.circ.frag.stepFault F)) _ _ fun p => ?_)
  simp only [Branches.ofCirc, ← FlatCircuit.rawFaultedReadoutEquiv_apply,
    Equiv.symm_apply_apply]

end FTQCLean.Tower.OutCirc
