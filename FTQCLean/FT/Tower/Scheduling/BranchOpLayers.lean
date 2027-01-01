/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Inputs.BranchOps
import FTQCLean.FT.Tower.Scheduling.SchedLayers

/-!
# The branch operators of a tower as products over its time steps

In Gottesman's basic model every location takes one time step, and the gates of one time step
act in parallel on disjoint qubits (`arXiv:1310.2984v3`, `References/arXiv/1310.2984/src/main.tex`,
l.95 and l.111). A tower with output qubits has as its branches the raw readouts of its faulted
circuit (`FTQCLean.Tower.OutCirc.Branches.ofCirc`), the operator of a branch being the Kraus
operator of the faulted circuit. This file writes that operator, branch by branch, as the Pauli
operator of the final error times the product, in time order, of the ideal operators of the time
steps of a schedule of the tower (`FTQCLean.Tower.Frag.Sched.layerOp`) at the record of the
branch corrected by the flip of the faults
(`FTQCLean.Tower.OutCirc.Branches.op_ofCirc_eq_prod_layerOp`). The faults of the tower enter
through the flip of the record and the final error, not as operators of a time step.

It then places such products on a register: the tensor product over blocks of the products of
the time steps of the blocks is the product, in time order, of the tensor products of the time
steps (`CSSInput.placeAlong_sigmaTensor_mul_prod`), placed along any injection of the qubits of
the blocks.

## Main statements

* `FTQCLean.Tower.Frag.branchOp_eq_locOp`: the ideal branch operator of a raw readout is the
  operator of its record per location.
* `FTQCLean.Tower.Frag.Sched.locOp_eq_prod_layerOp_of_le`: the operator of a record is the
  product of the operators of the time steps up to any bound past the schedule.
* `FTQCLean.Tower.OutCirc.Branches.op_ofCirc_eq_prod_layerOp`: the operator of a branch of a
  tower is the final error times the product of its time steps.
* `CSSInput.sigmaTensor_mul`, `CSSInput.sigmaTensor_one`: the tensor product over blocks is
  multiplicative.
* `CSSInput.placeAlong_sigmaTensor_mul_prod`: placed tensor products of products over time steps.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, l.95 (every location takes one
time step), l.111 (gates in parallel) and Sections 6–7 (the towers run on disjoint qubits).
-/

open Finset Matrix

namespace FTQCLean.Tower

namespace Noiseless

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The branch operator of a flat circuit per position reads its outcomes only at the positions
of the circuit. -/
theorem posOp_congr (c : _root_.FlatCircuit Q) {u u' : ℕ → F2}
    (h : ∀ n < c.length, u n = u' n) : posOp c u = posOp c u' := by
  induction c generalizing u u' with
  | nil => rfl
  | cons i c ih =>
    simp only [posOp]
    rw [ih fun n hn => h (n + 1) (by simp [hn]), h 0 (by simp)]

/-- **The branch operator of a raw readout is the branch operator per position of its record**:
`FlatCircuit.branchOp c r` is `posOp c` at the outcomes per position of `r`. -/
theorem branchOp_eq_posOp_posRecord (c : _root_.FlatCircuit Q)
    (r : Fin (_root_.FlatCircuit.numMeas c) → F2) :
    _root_.FlatCircuit.branchOp c r = posOp c (posRecord c r) := by
  induction c with
  | nil => rfl
  | cons i c ih =>
    cases i with
    | gate g =>
      have h1 : (fun n => posRecord (.gate g :: c) r (n + 1)) = posRecord c r :=
        funext (posRecord_gate_succ g c r)
      have h0 : posRecord (.gate g :: c) r 0 = 0 := posRecord_gate_zero g c r
      simp only [_root_.FlatCircuit.branchOp, posOp, instrMat]
      rw [h1, h0]
      simp only [↓reduceIte]
      exact congrArg (· * g.toMatrix) (ih r)
    | mpp P =>
      have h1 : (fun n => posRecord (.mpp P :: c) r (n + 1)) =
          posRecord c (fun m : Fin (_root_.FlatCircuit.numMeas c) => r m.succ) :=
        funext (posRecord_mpp_succ P c r)
      have h0 : posRecord (.mpp P :: c) r 0 = r (0 : Fin (_root_.FlatCircuit.numMeas c + 1)) :=
        posRecord_mpp_zero P c r
      simp only [_root_.FlatCircuit.branchOp, posOp, instrMat]
      rw [h1, h0]
      exact congrArg (· * _) (ih _)

end Noiseless

namespace Frag

variable {Q : Type} [Fintype Q] [DecidableEq Q] (P : Frag Q)

/-- **The ideal branch operator of a raw readout is the operator of its record per location**:
the branch operator of the flat circuit of a fragment at the readout `r` is the sequential
operator `P.locOp` at the record `P.locRecord r`. -/
theorem branchOp_eq_locOp (r : Fin (_root_.FlatCircuit.numMeas P.flat) → F2) :
    _root_.FlatCircuit.branchOp P.flat r = P.locOp (P.locRecord r) := by
  rw [Noiseless.branchOp_eq_posOp_posRecord, locOp_eq_posOp]
  exact Noiseless.posOp_congr _ ((P.locRecord_eq_iff r _).1 rfl)

/-- **The operator of a record is the product over the time steps up to any bound** past the
schedule (Gottesman `arXiv:1310.2984v3`, l.95 and l.111): for a schedule `σ` started at the time
step `k` of a clock and `k + σ.depth ≤ n`, the sequential operator `P.locOp s` is the product of
the operators of the time steps `0, 1, …, n - 1` of the clock, the first rightmost. -/
theorem Sched.locOp_eq_prod_layerOp_of_le (σ : P.Sched) (k : ℕ) (s : P.Loc → F2) {n : ℕ}
    (hn : k + σ.depth ≤ n) :
    P.locOp s = ((List.range n).map (σ.layerOp k s)).reverse.prod := by
  rw [← locOp_withOrder (hn := σ.nodup_layeredOrder) (hm := σ.mem_layeredOrder)
    σ.reorders_layered s]
  unfold Sched.layerOp
  exact prod_reverse_map_eq_layerProd σ.nodup_layeredOrder
    (fun a => iff_of_true (σ.mem_layeredOrder a) (mem_univ a))
    (σ.pairwise_layeredOrder.imp (Nat.add_le_add_left · k))
    fun a _ => (Nat.add_lt_add_left (σ.time_lt_depth a) k).trans_le hn

end Frag

namespace OutCirc.Branches

variable {Out O : Type} [Fintype O] [DecidableEq O] (X : OutCirc Out O)

omit [Fintype O] [DecidableEq O] in
/-- **The operator of a branch of a tower is its final error times the product of its time
steps** (Gottesman `arXiv:1310.2984v3`, l.95 and l.111; Delfosse–Paetznick `arXiv:2304.05943`,
Proposition 1, through `FlatCircuit.toFaultedQICCircuit_kraus_eq`): for faults `F`, a schedule
`σ` of the circuit started at the time step `k` of a clock and `k + σ.depth ≤ n`, the operator of
the branch `r` of the faulted circuit (`OutCirc.Branches.ofCirc`) is the Pauli operator of the
final error times the product of the ideal operators of the time steps `0, 1, …, n - 1`
(`Frag.Sched.layerOp`), the first rightmost, at the record of the branch plus the flip of the
faults. -/
theorem op_ofCirc_eq_prod_layerOp (F : X.circ.Loc → Symp X.circ.Q F2)
    (r : Fin X.circ.frag.flat.numMeas → F2) (σ : X.circ.frag.Sched) (k : ℕ) {n : ℕ}
    (hn : k + σ.depth ≤ n) :
    (ofCirc X).op F r =
      Pauli.toMatrix (X.circ.frag.flat.cumErr (X.circ.frag.stepFault F) (Fin.last _)) *
        ((List.range n).map
          (σ.layerOp k ((ofCirc X).record F r + X.circ.frag.flip F))).reverse.prod := by
  simp only [ofCirc]
  have hr : FlatCircuit.rawFaultedReadout X.circ.frag.flat (X.circ.frag.stepFault F)
      ((FlatCircuit.rawFaultedReadoutEquiv _ (X.circ.frag.stepFault F)).symm r) = r := by
    rw [← FlatCircuit.rawFaultedReadoutEquiv_apply, Equiv.apply_symm_apply]
  rw [FlatCircuit.toFaultedQICCircuit_kraus_eq, hr]
  rw [Frag.branchOp_eq_locOp, Frag.locRecord_add,
    σ.locOp_eq_prod_layerOp_of_le X.circ.frag k _ hn]
  rfl

end OutCirc.Branches

end FTQCLean.Tower

namespace CSSInput

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ι → Type} [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (B i)]

/-- **The tensor product over blocks is multiplicative**: `⊗_i (A_i B_i) = (⊗_i A_i)(⊗_i B_i)`. -/
theorem sigmaTensor_mul (A C : ∀ i, Matrix (B i → F2) (B i → F2) ℂ) :
    sigmaTensor (fun i => A i * C i) = sigmaTensor A * sigmaTensor C := by
  ext u v
  simp only [sigmaTensor, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine (Fintype.sum_equiv (Equiv.piCurry fun _ _ => F2) _ _ fun w => ?_).symm
  rw [← Finset.prod_mul_distrib]
  rfl

omit [DecidableEq ι] [∀ i, DecidableEq (B i)] in
/-- **The tensor product of identities is the identity.** -/
theorem sigmaTensor_one :
    sigmaTensor (fun i => (1 : Matrix (B i → F2) (B i → F2) ℂ)) = 1 := by
  ext u v
  simp only [sigmaTensor, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.prod_ite_zero, Finset.prod_const_one]
  refine if_congr ⟨fun h => funext fun q => congrFun (h q.1) q.2,
    fun h i => funext fun q => congrFun h ⟨i, q⟩⟩ rfl rfl

/-- The tensor product over blocks of products over the time steps `0, …, n - 1`, the first
rightmost, is the product of the tensor products of the time steps. -/
theorem sigmaTensor_prod_range (L : ∀ i, ℕ → Matrix (B i → F2) (B i → F2) ℂ) (n : ℕ) :
    sigmaTensor (fun i => ((List.range n).map (L i)).reverse.prod) =
      ((List.range n).map fun u => sigmaTensor fun i => L i u).reverse.prod := by
  induction n with
  | zero => simpa using sigmaTensor_one
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.prod_cons, List.singleton_append]
    rw [sigmaTensor_mul, ih]

omit [DecidableEq ι] in
/-- **Placed tensor products of products over time steps** (Gottesman `arXiv:1310.2984v3`, l.95
and l.111; Sections 6–7: blocks on disjoint qubits): along an injection `e` of the qubits of the
blocks into a register, the placed tensor product of the operators `W_i · ∏_{u<n} L_i(u)`, the
first time step rightmost, is the placed tensor product of the `W_i` times the product over the
time steps `u = 0, …, n - 1`, the first rightmost, of the placed tensor products of the
`L_i(u)`. -/
theorem placeAlong_sigmaTensor_mul_prod {R : Type} [Fintype R] [DecidableEq R]
    (e : (Σ i, B i) ↪ R) (W : ∀ i, Matrix (B i → F2) (B i → F2) ℂ)
    (L : ∀ i, ℕ → Matrix (B i → F2) (B i → F2) ℂ) (n : ℕ) :
    ManyBody.placeAlong (X := fun _ => F2) e
        (sigmaTensor fun i => W i * ((List.range n).map (L i)).reverse.prod) =
      ManyBody.placeAlong (X := fun _ => F2) e (sigmaTensor W) *
        ((List.range n).map fun u =>
          ManyBody.placeAlong (X := fun _ => F2) e (sigmaTensor fun i => L i u)).reverse.prod := by
  classical
  rw [sigmaTensor_mul, sigmaTensor_prod_range, ManyBody.placeAlong_mul]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.prod_cons, List.singleton_append]
    rw [ManyBody.placeAlong_mul, ih]

end CSSInput
