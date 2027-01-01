/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SingleShotEngine.Clock.Layered

/-!
# The layered engine under any bases, and its time steps

Gottesman (`arXiv:1310.2984v3`, line 95 of the source) works in the basic model in which a
circuit proceeds in time steps, the gates of one time step acting in parallel on disjoint qubits.
The engine sorted by the clock, `Spec.layeredJ`, has the record and the Born-rule outcome
distribution of the sequential engine `Spec.circJ`
(`FTQCLean.FT.Tower.SingleShotEngine.Clock.Layered`). The laws of the protocol read the engine with
the final bases of a branch, that is through `CSSInput.rebase`. This file shows that the identities
survive every change of bases: replacing the bases commutes with permuting the program
(`Circuit.rebase_withProg`, by definition), and the run of the layered program is the run of
`Spec.circJ` for all bases.

It then reads the layered program as a sequence of time steps. The operations of the layered
engine at the time step `u` form the list `Spec.layerJ P₀ rdo u`. The layered program is the
concatenation of these lists over the time steps `0, 1, …, n - 1` once every time step is below
`n` (`Spec.layeredJ_prog_eq_flatMap`). For `0 < P₀` the operations of one time step act on
disjoint names, so the run of one time step does not depend on the order of its operations
(`Spec.run_layerJ_eq_of_perm`).

## Main statements

* `CSSTower.Circuit.rebase_withProg`: rebasing commutes with permuting the program.
* `CSSTower.Circuit.recDistI_withProg`: a permuted program with the same run has the same Born
  probability of every record on every input.
* `SingleShotBlocks.Phys.Spec.grecord_rebase_layeredJ`,
  `SingleShotBlocks.Phys.Spec.recDistI_rebase_layeredJ`,
  `SingleShotBlocks.Phys.Spec.bornLawI_rebase_layeredJ`: under any bases, the layered engine has
  the record, the Born probabilities of the records and the Born-rule outcome distribution of
  `Spec.circJ`.
* `SingleShotBlocks.Phys.Spec.disjoint_of_mem_rebase_layeredJ`: under any bases, distinct
  operations at one time step act on disjoint names (for `0 < P₀`).
* `SingleShotBlocks.Phys.Spec.layeredJ_prog_eq_flatMap`: the layered program is the
  concatenation of its time steps.
* `SingleShotBlocks.Phys.Spec.run_layerJ_eq_of_perm`: the run of one time step does not depend on
  the order of its operations (for `0 < P₀`).

## Not covered

The layered program is read one operation at a time, and the statements above say only that
inside one time step the order does not matter. The run of one time step as a composition of the
steps of its operations defined without an order, and the run of the engine as the composition of
the runs of its time steps, are in `FTQCLean/FT/Tower/SingleShotEngine/Clock/Layers.lean`
(`SingleShotBlocks.Phys.Spec.layerRun`, `SingleShotBlocks.Phys.Spec.run_circJ_eq_layers`); they
act on the states of the two pictures of the run. The Kraus operator of a branch of the engine
folded onto the clock as the product of the Kraus operators of its time steps is in
`FTQCLean/FT/Tower/SingleShotEngine/Clock/KrausLayers.lean`
(`SingleShotBlocks.Phys.Spec.krausOf_fold_eq_prod_engineLayer`). There is no single circuit of
the whole protocol, towers and engine together: the clock orders the program, and the laws are
those of `Spec.circJ`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, line 95 (the basic model: gates
of one time step in parallel on disjoint qubits) and Sections 5–7.
-/

open Finset CSSTower CSSTower.BlockProg

namespace CSSTower.Circuit

variable {Out : Type} (C : Circuit Out) {P : List (C.L × Op C.Q)} (h : C.prog.Perm P)

/-- **Rebasing commutes with permuting the program**: the circuit `C` with the program `P` and
the bases `b` is the same whichever change is made first. -/
theorem rebase_withProg (b : C.L → Bool) :
    CSSInput.rebase (C.withProg P h) b = (CSSInput.rebase C b).withProg P h :=
  rfl

/-- **A permuted program with the same run has the same Born probability of every record** on
every input, for every fault pattern. -/
theorem recDistI_withProg
    (hrun : ∀ (β : C.L → Bool) (F : C.L → PF) (ω : C.L → Bool) (s : PSt C.Q C.L),
      run β P F ω s = run β C.prog F ω s)
    (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault) (r : C.L → Bool) :
    CSSInput.recDistI (C.withProg P h) ρ F r = CSSInput.recDistI C ρ F r := by
  rw [CSSInput.recDistI_eq, CSSInput.recDistI_eq]
  simp only [C.grecord_withProg h hrun]

end CSSTower.Circuit

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]
  (E : Spec B T Nt Ni Q CX CZ) {Out : Type}

/-! ### The layered engine under any bases -/

/-- **Under any bases the layered engine has the record of `Spec.circJ`**, from every input
point and for every fault pattern and tape. -/
theorem grecord_rebase_layeredJ (P₀ : ℕ) (rdo : (E.Lab → Bool) → Out) (b : E.labsJ → Bool)
    (x₀ z₀ : E.Name → Bool) (F : E.labsJ → Fault) (ω : E.labsJ → Bool) :
    CSSInput.grecord (CSSInput.rebase (E.layeredJ P₀ rdo) b) x₀ z₀ F ω =
      CSSInput.grecord (CSSInput.rebase (E.circJ rdo) b) x₀ z₀ F ω :=
  (CSSInput.rebase (E.circJ rdo) b).grecord_withProg (List.perm_insertionSort _ _).symm
    (E.run_layeredJ P₀ rdo) x₀ z₀ F ω

/-- **Under any bases the layered engine has the Born probabilities of the records of
`Spec.circJ`**, on every input and for every fault pattern. -/
theorem recDistI_rebase_layeredJ (P₀ : ℕ) (rdo : (E.Lab → Bool) → Out) (b : E.labsJ → Bool)
    (ρ : Matrix (E.Name → F2) (E.Name → F2) ℂ) (F : E.labsJ → Fault) (r : E.labsJ → Bool) :
    CSSInput.recDistI (CSSInput.rebase (E.layeredJ P₀ rdo) b) ρ F r =
      CSSInput.recDistI (CSSInput.rebase (E.circJ rdo) b) ρ F r :=
  (CSSInput.rebase (E.circJ rdo) b).recDistI_withProg (List.perm_insertionSort _ _).symm
    (E.run_layeredJ P₀ rdo) ρ F r

/-- **Under any bases the layered engine has the Born-rule outcome distribution of
`Spec.circJ`**, on every input and for every fault pattern. -/
theorem bornLawI_rebase_layeredJ [DecidableEq Out] (P₀ : ℕ) (rdo : (E.Lab → Bool) → Out)
    (b : E.labsJ → Bool) (ρ : Matrix (E.Name → F2) (E.Name → F2) ℂ) (F : E.labsJ → Fault)
    (x : Out) :
    CSSInput.bornLawI (CSSInput.rebase (E.layeredJ P₀ rdo) b) ρ F x =
      CSSInput.bornLawI (CSSInput.rebase (E.circJ rdo) b) ρ F x :=
  (CSSInput.rebase (E.circJ rdo) b).bornLawI_withProg (List.perm_insertionSort _ _).symm
    (E.run_layeredJ P₀ rdo) ρ F x

/-- **Under any bases, operations at one time step of the layered engine act on disjoint names**
(Gottesman `arXiv:1310.2984v3`, line 95): rebasing does not change the program. -/
theorem disjoint_of_mem_rebase_layeredJ {P₀ : ℕ} (hP₀ : 0 < P₀) {rdo : (E.Lab → Bool) → Out}
    (b : E.labsJ → Bool) {x y : E.labsJ × Op E.Name}
    (hx : x ∈ (CSSInput.rebase (E.layeredJ P₀ rdo) b).prog)
    (hy : y ∈ (CSSInput.rebase (E.layeredJ P₀ rdo) b).prog) (hxy : x ≠ y)
    (ht : E.clockTime P₀ x.1.val = E.clockTime P₀ y.1.val) : x.2.supp.Disjoint y.2.supp :=
  E.disjoint_of_mem_layeredJ hP₀ hx hy hxy ht

/-! ### The time steps of the layered engine -/

/-- **The operations of the layered engine at the time step `u`** of the clock
`Spec.clockTime P₀`, in the order of the layered program. -/
noncomputable def layerJ (P₀ : ℕ) (rdo : (E.Lab → Bool) → Out) (u : ℕ) :
    List (E.labsJ × Op E.Name) :=
  (E.layeredJ P₀ rdo).prog.filter fun x => E.clockTime P₀ x.1.val = u

/-- **The layered program is the concatenation of its time steps**: when every operation of the
layered engine is at a time step below `n`, its program is the list of the operations at the time
step `0`, then those at the time step `1`, and so on up to `n - 1`. -/
theorem layeredJ_prog_eq_flatMap (P₀ : ℕ) (rdo : (E.Lab → Bool) → Out) (n : ℕ)
    (hn : ∀ x ∈ (E.layeredJ P₀ rdo).prog, E.clockTime P₀ x.1.val < n) :
    (E.layeredJ P₀ rdo).prog = (List.range n).flatMap (E.layerJ P₀ rdo) := by
  refine ((List.filter_eq_self (p := fun x => decide (E.clockTime P₀ x.1.val < n))).mpr
    fun x hx => decide_eq_true (hn x hx)).symm.trans ?_
  exact (List.flatMap_range_filter _ (E.pairwise_layeredJ_clockTime P₀ rdo) n).symm

/-- **The run of one time step does not depend on the order of its operations** (Gottesman
`arXiv:1310.2984v3`, line 95): with the engine starting at a positive round `P₀` of the clock,
the distinct operations of one time step act on disjoint names, so every permutation of the
operations of the time step `u` has the same run, for all bases, faults, tapes and initial
states. -/
theorem run_layerJ_eq_of_perm {P₀ : ℕ} (hP₀ : 0 < P₀) (rdo : (E.Lab → Bool) → Out) (u : ℕ)
    {P' : List (E.labsJ × Op E.Name)} (hp : (E.layerJ P₀ rdo u).Perm P') (β : E.labsJ → Bool)
    (F : E.labsJ → PF) (ω : E.labsJ → Bool) (s : PSt E.Name E.labsJ) :
    run β P' F ω s = run β (E.layerJ P₀ rdo u) F ω s := by
  have hnd : ((E.layerJ P₀ rdo u).map Prod.fst).Nodup :=
    (E.layeredJ P₀ rdo).nodup.sublist (List.filter_sublist.map Prod.fst)
  refine (run_eq_of_perm β F ω hp hnd (fun x y hxy _ => ?_) s).symm
  have hx : x ∈ E.layerJ P₀ rdo u := hxy.subset (by simp)
  have hy : y ∈ E.layerJ P₀ rdo u := hxy.subset (by simp)
  have hne : x ≠ y := fun he => by
    subst he
    simpa using hnd.sublist (hxy.map Prod.fst)
  obtain ⟨hx₁, hx₂⟩ := List.mem_filter.1 hx
  obtain ⟨hy₁, hy₂⟩ := List.mem_filter.1 hy
  exact E.disjoint_of_mem_layeredJ hP₀ hx₁ hy₁ hne
    ((of_decide_eq_true hx₂).trans (of_decide_eq_true hy₂).symm)

end SingleShotBlocks.Phys.Spec
