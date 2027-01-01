/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Scheduling.Layers
import FTQCLean.FT.Tower.SingleShotEngine.Clock.LayeredBases

/-!
# The run of a time step of the engine

In Gottesman's basic model every location takes one time step, and the gates of one time step act
in parallel on disjoint qubits (`arXiv:1310.2984v3`, `References/arXiv/1310.2984/src/main.tex`,
l.95 and l.111). The engine sorted by the clock, `Spec.layeredJ P₀`, has the record and the Born
probabilities of the records of the sequential engine `Spec.circJ`, under every choice of bases
(`Spec.grecord_rebase_layeredJ`, `Spec.recDistI_rebase_layeredJ`); with the engine starting at a
positive round `P₀` of the clock, distinct operations of one time step act on disjoint names
(`Spec.disjoint_of_mem_layeredJ`).

The engine is read in two pictures by the run `CSSTower.run`, a left fold of the steps of its
operations (`CSSTower.step`). This file takes every step as a map of the states of a picture
(`CSSTower.stepMap`). Steps of distinct operations of one time step commute
(`CSSTower.step_comm_of_disjoint`), so the run of the time step `u`
(`SingleShotBlocks.Phys.Spec.layerRun`) is defined as a composition over a finite set
(`FTQCLean.Tower.layerProd`), with no order of the operations of the time step. It is the run of
the operations of the time step in the order of the layered program
(`SingleShotBlocks.Phys.Spec.run_layerJ_eq_layerRun`), and the run of the engine is the
composition of the runs of the time steps `0, 1, …, n - 1`, the first applied first, once every
time step is below `n` (`SingleShotBlocks.Phys.Spec.run_circJ_eq_layers`). The record of the
engine under any bases (`SingleShotBlocks.Phys.Spec.grecord_rebase_circJ_eq_layerRecord`) and the
Born probability of every record on every input
(`SingleShotBlocks.Phys.Spec.recDistI_rebase_circJ_eq_layers`) are therefore those of the
composition of the time steps.

What this gives: the record of the engine and the Born law it determines (through
`CSSInput.recDistI_eq`, the expansion of the input in Pauli products) are computed from runs of
time steps defined without an order. What it does not give: the time steps act on the two-bit
states of the pictures, not as Kraus operators of the engine on its qubits; the measurements of
the slot towers are outside the engine; and there is no joint circuit of the towers and the
engine on one register.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, l.95 (every location takes one
time step) and l.111 (gates in parallel, no qubit in more than one gate at a time).

## Main definitions

* `CSSTower.stepMap`: the step of one operation as a map of the states of a picture.
* `SingleShotBlocks.Phys.Spec.layeredSet`, `SingleShotBlocks.Phys.Spec.layerDepth`: the
  operations of the layered engine as a finite set, and its number of time steps.
* `SingleShotBlocks.Phys.Spec.layerRun`: the run of one time step of the layered engine.
* `SingleShotBlocks.Phys.Spec.layerRecord`: the record of the composition of the time steps.

## Main statements

* `SingleShotBlocks.Phys.Spec.run_layerJ_eq_layerRun`: the run of the operations of one time
  step, in the order of the layered program, is the run of the time step.
* `SingleShotBlocks.Phys.Spec.run_layeredJ_eq_layers`,
  `SingleShotBlocks.Phys.Spec.run_circJ_eq_layers`: the run of the engine is the composition of
  the runs of its time steps.
* `SingleShotBlocks.Phys.Spec.grecord_rebase_circJ_eq_layerRecord`,
  `SingleShotBlocks.Phys.Spec.recDistI_rebase_circJ_eq_layers`: under any bases, the record and
  the Born probabilities of the records of the engine from its time steps.
-/

open Finset CSSTower

namespace CSSTower

variable {R L : Type} [DecidableEq R] [DecidableEq L]

/-- **The step of one operation as a map of the states of a picture**, with the bases `β`, the
faults `F` and the tape `ω`: the map that `CSSTower.run` applies at the operation `x`. -/
def stepMap (β : L → Bool) (F : L → PF) (ω : L → Bool) (x : L × Op R) : Function.End (PSt R L) :=
  fun s => step (β x.1) x.1 x.2 (F x.1) (ω x.1) s

/-- **Steps of operations with distinct labels on disjoint qubits commute as maps**
(`CSSTower.step_comm_of_disjoint`). -/
theorem commute_stepMap (β : L → Bool) (F : L → PF) (ω : L → Bool) {x y : L × Op R}
    (hl : x.1 ≠ y.1) (hd : x.2.supp.Disjoint y.2.supp) :
    Commute (stepMap β F ω x) (stepMap β F ω y) :=
  funext fun s => step_comm_of_disjoint _ _ hl hd _ _ _ _ s

end CSSTower

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]
  (E : Spec B T Nt Ni Q CX CZ) {Out : Type}

/-- **The operations of the layered engine as a finite set**: its program, which has no repeated
operation since its labels are distinct. -/
noncomputable def layeredSet (P₀ : ℕ) (rdo : (E.Lab → Bool) → Out) : Finset (E.labsJ × Op E.Name) :=
  ⟨Multiset.ofList (α := E.labsJ × Op E.Name) (E.layeredJ P₀ rdo).prog,
    (E.layeredJ P₀ rdo).nodup.of_map _⟩

/-- An operation is in the finite set of the layered engine iff it is in its program. -/
theorem mem_layeredSet {P₀ : ℕ} {rdo : (E.Lab → Bool) → Out} {x : E.labsJ × Op E.Name} :
    x ∈ E.layeredSet P₀ rdo ↔ x ∈ (E.layeredJ P₀ rdo).prog :=
  Finset.mem_mk.trans Multiset.mem_coe

/-- Distinct operations of one time step of the layered engine have commuting steps, for
`0 < P₀`: their labels are distinct and their names disjoint. -/
theorem commute_stepMap_layeredJ {P₀ : ℕ} (hP₀ : 0 < P₀) (rdo : (E.Lab → Bool) → Out)
    (β : E.labsJ → Bool) (F : E.labsJ → PF) (ω : E.labsJ → Bool) :
    ∀ x ∈ E.layeredSet P₀ rdo, ∀ y ∈ E.layeredSet P₀ rdo, x ≠ y →
      E.clockTime P₀ x.1.val = E.clockTime P₀ y.1.val →
        Commute (stepMap β F ω x) (stepMap β F ω y) := fun x hx y hy hxy ht => by
  rw [mem_layeredSet] at hx hy
  exact commute_stepMap β F ω
    (fun he => hxy (List.inj_on_of_nodup_map (E.layeredJ P₀ rdo).nodup hx hy he))
    (E.disjoint_of_mem_layeredJ hP₀ hx hy hxy ht)

/-- **The number of time steps of the layered engine**: one more than the last time step of an
operation of its program on the clock `Spec.clockTime P₀`. -/
noncomputable def layerDepth (P₀ : ℕ) (rdo : (E.Lab → Bool) → Out) : ℕ :=
  (E.layeredSet P₀ rdo).sup fun x => E.clockTime P₀ x.1.val + 1

/-- Every operation of the layered engine is at a time step below its number of time steps. -/
theorem clockTime_lt_layerDepth {P₀ : ℕ} {rdo : (E.Lab → Bool) → Out}
    {x : E.labsJ × Op E.Name} (hx : x ∈ (E.layeredJ P₀ rdo).prog) :
    E.clockTime P₀ x.1.val < E.layerDepth P₀ rdo :=
  Nat.lt_of_succ_le
    (Finset.le_sup (f := fun x : E.labsJ × Op E.Name => E.clockTime P₀ x.1.val + 1)
      (E.mem_layeredSet.2 hx))

/-- **The run of one time step of the layered engine** (Gottesman `arXiv:1310.2984v3`, l.95 and
l.111): with the engine starting at a positive round `P₀` of the clock, the composition of the
steps of the operations of the layered engine at the time step `u` of `Spec.clockTime P₀`, with
the bases `β`, the faults `F` and the tape `ω`, as a composition over a finite set: distinct
operations of one time step act on disjoint names, and no order of them enters. -/
noncomputable def layerRun {P₀ : ℕ} (hP₀ : 0 < P₀) (rdo : (E.Lab → Bool) → Out)
    (β : E.labsJ → Bool) (F : E.labsJ → PF) (ω : E.labsJ → Bool) (u : ℕ) :
    Function.End (PSt E.Name E.labsJ) :=
  FTQCLean.Tower.layerProd (E.layeredSet P₀ rdo) (fun x => E.clockTime P₀ x.1.val)
    (stepMap β F ω) (E.commute_stepMap_layeredJ hP₀ rdo β F ω) u

/-- **The run of the operations of one time step is the run of the time step**: the operations
of the layered engine at the time step `u`, in the order of the layered program
(`Spec.layerJ`), have the run `Spec.layerRun`; by `Spec.run_layerJ_eq_of_perm`, so has every
permutation of them. -/
theorem run_layerJ_eq_layerRun {P₀ : ℕ} (hP₀ : 0 < P₀) (rdo : (E.Lab → Bool) → Out) (u : ℕ)
    (β : E.labsJ → Bool) (F : E.labsJ → PF) (ω : E.labsJ → Bool) (s : PSt E.Name E.labsJ) :
    run β (E.layerJ P₀ rdo u) F ω s = E.layerRun hP₀ rdo β F ω u s := by
  have hnd : (E.layerJ P₀ rdo u).Nodup :=
    ((E.layeredJ P₀ rdo).nodup.sublist (List.filter_sublist.map Prod.fst)).of_map _
  refine (List.foldl_eq_prod_reverse_map (stepMap β F ω) _ s).trans ?_
  rw [layerRun, FTQCLean.Tower.layerProd_eq_prod (List.nodup_reverse.2 hnd) fun _ =>
    List.mem_reverse.trans (List.mem_filter.trans (and_congr E.mem_layeredSet.symm
      decide_eq_true_iff)), List.map_reverse]

/-- **The run of the layered engine is the composition of its time steps** (Gottesman
`arXiv:1310.2984v3`, l.95 and l.111): with the engine starting at a positive round `P₀` of the
clock and every operation at a time step below `n`, the run of the layered program is the
composition of the runs of the time steps `0, 1, …, n - 1`, the first applied first, for all
bases, faults, tapes and initial states. -/
theorem run_layeredJ_eq_layers {P₀ : ℕ} (hP₀ : 0 < P₀) (rdo : (E.Lab → Bool) → Out) {n : ℕ}
    (hn : ∀ x ∈ (E.layeredJ P₀ rdo).prog, E.clockTime P₀ x.1.val < n) (β : E.labsJ → Bool)
    (F : E.labsJ → PF) (ω : E.labsJ → Bool) (s : PSt E.Name E.labsJ) :
    run β (E.layeredJ P₀ rdo).prog F ω s =
      ((List.range n).map (E.layerRun hP₀ rdo β F ω)).reverse.prod s := by
  exact FTQCLean.Tower.foldl_eq_layerProd (f := stepMap β F ω)
    (hc := E.commute_stepMap_layeredJ hP₀ rdo β F ω) (E.layeredJ P₀ rdo).nodup.of_map
    (fun _ => E.mem_layeredSet.symm) (E.pairwise_layeredJ_clockTime P₀ rdo) hn s

/-- **The run of the engine is the composition of its time steps**: the run of the sequential
engine `Spec.circJ` is that of the layered engine (`Spec.run_layeredJ`), hence the composition of
the runs of the time steps `0, 1, …, n - 1`. -/
theorem run_circJ_eq_layers {P₀ : ℕ} (hP₀ : 0 < P₀) (rdo : (E.Lab → Bool) → Out) {n : ℕ}
    (hn : ∀ x ∈ (E.layeredJ P₀ rdo).prog, E.clockTime P₀ x.1.val < n) (β : E.labsJ → Bool)
    (F : E.labsJ → PF) (ω : E.labsJ → Bool) (s : PSt E.Name E.labsJ) :
    run β (E.circJ rdo).prog F ω s =
      ((List.range n).map (E.layerRun hP₀ rdo β F ω)).reverse.prod s :=
  (E.run_layeredJ P₀ rdo β F ω s).symm.trans (E.run_layeredJ_eq_layers hP₀ rdo hn β F ω s)

/-- **The record of the composition of the time steps**, with the bases `b`, the faults `F` and
the tape `ω`, from the input point `(x₀, z₀)`: the record of a label measured in the `X` basis
is read from the `Z` picture (bases `!b`, the second components of the faults), the others from
the `X` picture (bases `b`, the first components), each picture run as the composition of the
runs `Spec.layerRun` of the time steps `0, 1, …, n - 1`; as `CSSInput.grec`. -/
noncomputable def layerRecord {P₀ : ℕ} (hP₀ : 0 < P₀) (rdo : (E.Lab → Bool) → Out) (n : ℕ)
    (b : E.labsJ → Bool) (x₀ z₀ : E.Name → Bool) (F : E.labsJ → Fault) (ω : E.labsJ → Bool)
    (l : E.labsJ) : Bool :=
  if b l then
    (((List.range n).map (E.layerRun hP₀ rdo (fun l => !b l) (fun l => (F l).2) ω)).reverse.prod
      ⟨z₀, 0⟩).r l
  else
    (((List.range n).map (E.layerRun hP₀ rdo b (fun l => (F l).1) ω)).reverse.prod
      ⟨x₀, 0⟩).r l

/-- **Under any bases the record of the engine is the record of the composition of its time
steps** (Gottesman `arXiv:1310.2984v3`, l.95 and l.111): for `0 < P₀` and every operation at a
time step below `n`, the record of `Spec.circJ` rebased to the bases `b`, from every input
point and for every fault pattern and tape, is `Spec.layerRecord`. With
`Spec.grecord_rebase_layeredJ` the same holds for the layered engine. -/
theorem grecord_rebase_circJ_eq_layerRecord {P₀ : ℕ} (hP₀ : 0 < P₀)
    (rdo : (E.Lab → Bool) → Out) {n : ℕ}
    (hn : ∀ x ∈ (E.layeredJ P₀ rdo).prog, E.clockTime P₀ x.1.val < n) (b : E.labsJ → Bool)
    (x₀ z₀ : E.Name → Bool) (F : E.labsJ → Fault) (ω : E.labsJ → Bool) :
    CSSInput.grecord (CSSInput.rebase (E.circJ rdo) b) x₀ z₀ F ω =
      E.layerRecord hP₀ rdo n b x₀ z₀ F ω := by
  funext l
  simp only [CSSInput.grecord, CSSInput.grec, CSSInput.grun, layerRecord]
  split_ifs
  · exact congrArg (fun s => s.r l) (E.run_circJ_eq_layers hP₀ rdo hn _ _ _ _)
  · exact congrArg (fun s => s.r l) (E.run_circJ_eq_layers hP₀ rdo hn _ _ _ _)

/-- **Under any bases the Born probabilities of the records of the engine come from its time
steps** (Gottesman `arXiv:1310.2984v3`, l.95 and l.111; through `CSSInput.recDistI_eq`): for
`0 < P₀` and every operation at a time step below `n`, the Born probability of the record `r` of
`Spec.circJ` rebased to the bases `b` on the input `ρ` with the faults `F` is the real part of
the sum over the input points `(x, z)` of the Pauli coefficient of `ρ` times the probability over
the tape that the record of the composition of the time steps (`Spec.layerRecord`) is `r`. With
`Spec.recDistI_rebase_layeredJ` the same holds for the layered engine. -/
theorem recDistI_rebase_circJ_eq_layers {P₀ : ℕ} (hP₀ : 0 < P₀) (rdo : (E.Lab → Bool) → Out)
    {n : ℕ} (hn : ∀ x ∈ (E.layeredJ P₀ rdo).prog, E.clockTime P₀ x.1.val < n)
    (b : E.labsJ → Bool) (ρ : Matrix (E.Name → F2) (E.Name → F2) ℂ) (F : E.labsJ → Fault)
    (r : E.labsJ → Bool) :
    CSSInput.recDistI (CSSInput.rebase (E.circJ rdo) b) ρ F r =
      (∑ x : (E.circJ rdo).Q → Bool, ∑ z : (E.circJ rdo).Q → Bool, CSSInput.ppCoef ρ x z *
        (lawOf (fun ω => E.layerRecord hP₀ rdo n b x z F ω) r : ℂ)).re := by
  refine (CSSInput.recDistI_eq (CSSInput.rebase (E.circJ rdo) b) ρ F r).trans
    (congrArg Complex.re (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_))
  exact congrArg (fun g => CSSInput.ppCoef ρ x z * (lawOf g r : ℂ))
    (funext fun ω => E.grecord_rebase_circJ_eq_layerRecord hP₀ rdo hn b x z F ω)

end SingleShotBlocks.Phys.Spec
