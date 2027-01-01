/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Scheduling.Layers
import FTQCLean.FT.Tower.Scheduling.SchedOrder
import FTQCLean.FT.Tower.Unencode.Prepares
import FTQCLean.FT.Tower.CSS.Inputs.TowerOutState

/-!
# The branch operator of a time step of a scheduled fragment

In Gottesman's basic model every location takes one time step, and the gates of one time step act
in parallel on disjoint qubits (`arXiv:1310.2984v3`, `References/arXiv/1310.2984/src/main.tex`,
l.95 and l.111). A schedule `σ` of a fragment `P` (`Frag.Sched`) gives every location a time step,
two distinct locations of one time step acting on disjoint qubits
(`Frag.Sched.disjoint_of_time_eq`), so that their branch operators commute
(`Op.commute_locMat_of_disjoint`).

For a record `s` per location and a start `k` of the schedule on a clock (a location `l` at the
time step `k + σ.time l`; `k = 0` for the schedule's own time steps, `k` the start of a tower on
the clock of a protocol), the branch operator of the time step `u` of the clock
(`FTQCLean.Tower.Frag.Sched.layerOp`) is the product of the branch operators of the locations at
`u`, as a product over a finite set (`FTQCLean.Tower.layerProd`): no order of the locations of the
time step enters it, and it equals the product along every listing of these locations
(`FTQCLean.Tower.Frag.Sched.layerOp_eq_prod`). The branch operator of the fragment, defined
sequentially along its order, is the product of the branch operators of the time steps
`0, 1, …, k + depth - 1`, the first rightmost (`FTQCLean.Tower.Frag.Sched.locOp_eq_prod_layerOp`).
Through the existing identities for the state of a record (`Frag.recState_eq_vecMulVec`), the
ideal record law (`Frag.recLaw_eq_vecNormSq`) and the faulted output state of a circuit with output
qubits (`OutCirc.towerOut_eq`), these three are written from the operators of the time steps and
the final Pauli error alone.

What this gives: the ideal branch operators, the record law and the faulted output of every tower
on a schedule are products over its time steps of operators defined without an order. What it
does not give: the faults are fixed Pauli operators, entering through the flip of the record and
the final error (`OutCirc.towerOut_eq`), not operators of a time step; and the statements concern
one fragment, not a joint circuit of the towers and the engine that consumes their outputs.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, l.95 (every location takes one
time step) and l.111 (gates in parallel, no qubit in more than one gate at a time).

## Main definitions

* `FTQCLean.Tower.Frag.Sched.layerOp`: the branch operator of a time step of a schedule started
  at a given time step.

## Main statements

* `FTQCLean.Tower.Frag.Sched.layerOp_eq_prod`: the branch operator of a time step is the product
  along every listing of its locations.
* `FTQCLean.Tower.Frag.Sched.locOp_eq_prod_layerOp`: the branch operator of the fragment is the
  product of the branch operators of its time steps.
* `FTQCLean.Tower.Frag.Sched.recState_eq_layerOp`, `FTQCLean.Tower.Frag.Sched.recLaw_eq_layerOp`:
  the state of a record and the ideal record law from the time steps.
* `FTQCLean.Tower.Frag.Sched.towerOut_eq_layerOp`: the faulted output state of a circuit with
  output qubits from the time steps and the final error.
-/

open Finset Matrix

namespace FTQCLean.Tower.Frag.Sched

variable {Q : Type} [Fintype Q] [DecidableEq Q] {P : Frag Q} (σ : P.Sched)

/-- **The branch operator of a time step** (Gottesman `arXiv:1310.2984v3`, l.95 and l.111): for a
record `s` per location, with the schedule `σ` started at the time step `k` of a clock (a location
`l` at the time step `k + σ.time l`), the product of the branch operators of the locations at the
time step `u` of the clock, as a product over a finite set. Distinct locations of one time step
act on disjoint qubits, so their branch operators commute; no order of the locations enters. The
schedule's own time steps are the case `k = 0`. -/
noncomputable def layerOp (k : ℕ) (s : P.Loc → F2) (u : ℕ) : Matrix (Q → F2) (Q → F2) ℂ :=
  layerProd univ (fun l => k + σ.time l) (fun l => Noiseless.instrMat (P.op l).instr (s l))
    (fun l _ l' _ hne ht => (P.op l).commute_locMat_of_disjoint (P.op l')
      (disjoint_of_time_eq hne (Nat.add_left_cancel ht)) (s l) (s l')) u

/-- **The branch operator of a time step is the product along every listing of its locations**:
for a list `l` without repetition of the locations at the time step `u` of the clock on which
`σ` starts at `k`, in any order. -/
theorem layerOp_eq_prod (k : ℕ) (s : P.Loc → F2) {u : ℕ} {l : List P.Loc} (hl : l.Nodup)
    (hm : ∀ a, a ∈ l ↔ k + σ.time a = u) :
    σ.layerOp k s u = (l.map fun a => Noiseless.instrMat (P.op a).instr (s a)).prod :=
  layerProd_eq_prod hl fun a => by simp [hm]

/-- **The branch operator of a fragment is the product over its time steps** (Gottesman
`arXiv:1310.2984v3`, l.95 and l.111): for every schedule `σ` started at the time step `k` of a
clock and every record `s`, the sequential branch operator `P.locOp s` is the product of the
branch operators of the time steps `0, 1, …, k + σ.depth - 1` of the clock, the first rightmost
(those before `k` are empty products). -/
theorem locOp_eq_prod_layerOp (k : ℕ) (s : P.Loc → F2) :
    P.locOp s = ((List.range (k + σ.depth)).map (σ.layerOp k s)).reverse.prod := by
  rw [← locOp_withOrder (hn := σ.nodup_layeredOrder) (hm := σ.mem_layeredOrder)
    σ.reorders_layered s]
  unfold layerOp
  exact prod_reverse_map_eq_layerProd σ.nodup_layeredOrder
    (fun a => iff_of_true (σ.mem_layeredOrder a) (mem_univ a))
    (σ.pairwise_layeredOrder.imp (Nat.add_le_add_left · k))
    fun a _ => Nat.add_lt_add_left (σ.time_lt_depth a) k

/-- **The state of a record from the time steps**: the branch operator of the time steps of the
clock on which `σ` starts at `k`, composed in time order, applied to `|0…0⟩`, as a pure state. -/
theorem recState_eq_layerOp (k : ℕ) (s : P.Loc → F2) :
    P.recState s =
      vecMulVec (((List.range (k + σ.depth)).map (σ.layerOp k s)).reverse.prod *ᵥ Pi.single 0 1)
        (star (((List.range (k + σ.depth)).map (σ.layerOp k s)).reverse.prod *ᵥ
          Pi.single 0 1)) := by
  rw [recState_eq_vecMulVec, σ.locOp_eq_prod_layerOp k]

/-- **The ideal record law from the time steps**: the probability of the record `s` per location
is the squared norm of the product of the branch operators of the time steps of the clock on
which `σ` starts at `k`, applied to `|0…0⟩`. -/
theorem recLaw_eq_layerOp (k : ℕ) (s : P.Loc → F2) :
    P.recLaw s = vecNormSq (((List.range (k + σ.depth)).map (σ.layerOp k s)).reverse.prod
        *ᵥ
      Pi.single 0 1) := by
  rw [recLaw_eq_vecNormSq, σ.locOp_eq_prod_layerOp k]

/-- **The faulted output state of a circuit with output qubits from the time steps** (Gottesman
`arXiv:1310.2984v3`, l.95 and l.111; Delfosse–Paetznick `arXiv:2304.05943`, Proposition 1,
through `OutCirc.towerOut_eq`): for a schedule `σ` of its circuit started at the time step `k` of
a clock, faults `F` and a noisy record `s'`, the output state is the pure state of the product of
the branch operators of the time steps of the clock at the record `s' + flip F`, traced onto the
output qubits and conjugated by the Pauli operator of the final error on the output qubits. -/
theorem towerOut_eq_layerOp {Out O : Type} [Fintype O] [DecidableEq O] (X : OutCirc Out O)
    (σ : X.circ.frag.Sched) (k : ℕ) (F : X.circ.Loc → Symp X.circ.Q F2)
    (s' : X.circ.Loc → F2) :
    X.towerOut F s' =
      Pauli.toMatrix (GenPauli.ofSymp (Symp.comap X.out (X.circ.frag.outFrame 0 F)) : Pauli O) *
        outTrace X.out (vecMulVec
          (((List.range (k + σ.depth)).map (σ.layerOp k (s' + X.circ.frag.flip F))).reverse.prod
            *ᵥ Pi.single 0 1)
          (star (((List.range (k + σ.depth)).map
            (σ.layerOp k (s' + X.circ.frag.flip F))).reverse.prod *ᵥ Pi.single 0 1))) *
        (Pauli.toMatrix
          (GenPauli.ofSymp (Symp.comap X.out (X.circ.frag.outFrame 0 F)) : Pauli O))ᴴ := by
  rw [X.towerOut_eq, σ.recState_eq_layerOp k]

end FTQCLean.Tower.Frag.Sched
