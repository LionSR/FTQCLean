/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhysClockSchedProtocol
import FTQCLean.FT.Tower.CSSReorder

/-!
# The engine run layer by layer on the clock

Gottesman (`arXiv:1310.2984v3`, line 95 of the source) works in the basic model in which a
circuit proceeds in time steps, the gates of one time step acting in parallel on disjoint qubits.
The circuit `Spec.circJ` of the engine with the pairs as inputs reads its program `Spec.progJ`
sequentially. This file reads it layer by layer on the clock `Spec.clockTime P₀`: the program is
sorted by time step (stable insertion sort, ties in program order), and the sorted circuit
`Spec.layeredJ` has the same record as `Spec.circJ`, from every input point and for every fault
pattern and tape, hence the same outcome, the same noisy circuit and the same Born-rule outcome
distribution on every input.

The layered program consists of the following time steps.
* Time step `0`: the initial preparations of the data qubits in `|0⟩` (labels `Spec.l0`), the
  only operations of `Spec.progJ` without a counted label (`Spec.eq_l0_of_mem_progJ`). They are
  not locations of the protocol clocks; `Spec.clockTime` puts them at `0`.
* Time step `(P₀ + t) (s S₀ + 2) + o`: the counted operations of round `t` at offset `o` (the
  read-outs at `0`, the gate step at `1`, the extraction steps at `2, …, s S₀ + 1`), and the final
  read-outs at `(P₀ + T) (s S₀ + 2)`; with `P₀ = period` these are the time steps of
  `CSSProtocol.layout` and `CSSProtocol.menuLayout`
  (`SingleShotCSS.CSSProtocol.layout_time_eq_clockTime`).

When `0 < P₀` (as for the protocol, `P₀ = period ≥ 4`) the counted operations are at time steps
`P₀ (s S₀ + 2)` or later, so the initial preparations share no time step with a counted operation,
and two distinct operations at one time step act on disjoint names
(`Spec.disjoint_of_mem_layeredJ`). For `P₀ = 0` the statement is not claimed: the read-outs of
the round boundary `0`, if any, would share the time step `0` with the initial preparations.
The layered program is a list sorted by time step, not a list of layers; its time steps are those
of the clock, not consecutive. The encoding networks and injection waits of the pairs are not
operations of this circuit: the pairs are its inputs (`Spec.outcome_circ_eq_layeredJ`).

## Main statements

* `CSSTower.Circuit.withProg`: a circuit with its program replaced by a permutation of it.
* `CSSTower.Circuit.grecord_withProg`, `Circuit.record_withProg`, `Circuit.outcome_withProg`,
  `Circuit.noisy_withProg`, `Circuit.bornLawI_withProg`: a permutation with the same run has the
  same record, outcome, noisy circuit and Born-rule outcome distribution.
* `SingleShotBlocks.Phys.Spec.layeredJ`: `Spec.circJ` with its program sorted by clock time.
* `SingleShotBlocks.Phys.Spec.grecord_layeredJ` and its corollaries: the same record as
  `Spec.circJ`.
* `SingleShotBlocks.Phys.Spec.pairwise_layeredJ_clockTime`: the layered program is sorted by
  clock time.
* `SingleShotBlocks.Phys.Spec.disjoint_of_mem_layeredJ`: operations at one time step act on
  disjoint names.

## Not covered

The locations of the towers (scheduled by `SingleShotSpace.windowLayout`), and the classical
computation of the protocol (decoding, the choice of corrections and of bases), which has no time
step on the clock.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, line 95 (the basic model: gates
of one time step in parallel on disjoint qubits) and Sections 5–7.
-/

open Finset CSSTower CSSTower.BlockProg

namespace CSSTower.Circuit

variable {Out : Type}

/-- **A circuit with a permuted program**: the circuit `C` with its program replaced by a
permutation `P` of it; qubits, labels, bases and read-out unchanged. -/
abbrev withProg (C : Circuit Out) (P : List (C.L × Op C.Q)) (h : C.prog.Perm P) : Circuit Out where
  Q := C.Q
  L := C.L
  prog := P
  nodup := (h.map Prod.fst).nodup_iff.1 C.nodup
  complete l := (h.map Prod.fst).mem_iff.1 (C.complete l)
  basis := C.basis
  readout := C.readout

variable (C : Circuit Out) {P : List (C.L × Op C.Q)} (h : C.prog.Perm P)
  (hrun : ∀ (β : C.L → Bool) (F : C.L → PF) (ω : C.L → Bool) (s : PSt C.Q C.L),
    run β P F ω s = run β C.prog F ω s)
include hrun

/-- **A permuted program with the same run has the same record from every input point**, for
every fault pattern and tape. -/
theorem grecord_withProg (x₀ z₀ : C.Q → Bool) (F : C.L → Fault) (ω : C.L → Bool) :
    CSSInput.grecord (C.withProg P h) x₀ z₀ F ω = CSSInput.grecord C x₀ z₀ F ω := by
  funext l
  simp only [CSSInput.grecord, CSSInput.grec, CSSInput.grun, withProg, hrun]

/-- **A permuted program with the same run has the same record**, for every fault pattern and
tape. -/
theorem record_withProg (F : C.L → Fault) (ω : C.L → Bool) :
    (C.withProg P h).record F ω = C.record F ω := by
  funext l
  simp only [record, xRun, zRun, withProg, hrun]

/-- **A permuted program with the same run has the same outcome**, for every fault pattern and
tape. -/
theorem outcome_withProg (F : C.L → Fault) (ω : C.L → Bool) :
    (C.withProg P h).outcome F ω = C.outcome F ω :=
  congrArg C.readout (C.record_withProg h hrun F ω)

/-- **A permuted program with the same run is the same noisy circuit**: the same outcome
distribution for every realization of every fault path, and the same ideal distribution. -/
theorem noisy_withProg [Fintype Out] [DecidableEq Out] : noisy (C.withProg P h) = noisy C := by
  have e : (C.withProg P h).outcome = C.outcome :=
    funext fun F => funext fun ω => C.outcome_withProg h hrun F ω
  unfold noisy
  simp only [e]

/-- **A permuted program with the same run has the same Born-rule outcome distribution** on
every input, for every fault pattern. -/
theorem bornLawI_withProg [DecidableEq Out] (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ)
    (F : C.L → Fault) (x : Out) :
    CSSInput.bornLawI (C.withProg P h) ρ F x = CSSInput.bornLawI C ρ F x := by
  have e : ∀ r, CSSInput.recDistI (C.withProg P h) ρ F r = CSSInput.recDistI C ρ F r :=
    fun r => by
      rw [CSSInput.recDistI_eq, CSSInput.recDistI_eq]
      simp only [C.grecord_withProg h hrun]
  simp only [CSSInput.bornLawI, e]

end CSSTower.Circuit

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]
  (E : Spec B T Nt Ni Q CX CZ) {Out : Type}

/-- **The engine layer by layer on the clock**: the circuit `Spec.circJ` with its program sorted
by the clock time `Spec.clockTime P₀` of the labels, ties in program order. Its time step `0`
holds the initial preparations; the counted operations are at their time steps on the clock. -/
noncomputable abbrev layeredJ (P₀ : ℕ) (rdo : (E.Lab → Bool) → Out) : Circuit Out :=
  (E.circJ rdo).withProg
    ((E.circJ rdo).prog.insertionSort fun x y => E.clockTime P₀ x.1.val ≤ E.clockTime P₀ y.1.val)
    (List.perm_insertionSort _ _).symm

/-- The run of the layered program is the run of `Spec.circJ`: operations change their relative
order only between distinct time steps, and operations on a common name are in clock order
along `Spec.progJ` (`Spec.pairwise_progJ_clockTime`). -/
theorem run_layeredJ (P₀ : ℕ) (rdo : (E.Lab → Bool) → Out) (β : E.labsJ → Bool)
    (F : E.labsJ → PF) (ω : E.labsJ → Bool) (s : PSt E.Name E.labsJ) :
    run β (E.layeredJ P₀ rdo).prog F ω s = run β (E.circJ rdo).prog F ω s := by
  refine run_insertionSort_eq β F ω (fun l => E.clockTime P₀ l.val) (E.circJ rdo).nodup ?_ s
  refine (List.pairwise_pmap _).2 ((E.pairwise_progJ_clockTime P₀).imp fun h _ _ hd => ?_)
  refine (h ?_).1
  by_contra hn
  exact hd fun n h₁ h₂ => hn ⟨n, h₁, h₂⟩

/-- **The layered engine has the record of `Spec.circJ`**, from every input point and for every
fault pattern and tape. -/
theorem grecord_layeredJ (P₀ : ℕ) (rdo : (E.Lab → Bool) → Out) (x₀ z₀ : E.Name → Bool)
    (F : E.labsJ → Fault) (ω : E.labsJ → Bool) :
    CSSInput.grecord (E.layeredJ P₀ rdo) x₀ z₀ F ω = CSSInput.grecord (E.circJ rdo) x₀ z₀ F ω :=
  (E.circJ rdo).grecord_withProg _ (E.run_layeredJ P₀ rdo) x₀ z₀ F ω

/-- **The layered engine has the record of `Spec.circJ`** from the zero point. -/
theorem record_layeredJ (P₀ : ℕ) (rdo : (E.Lab → Bool) → Out) (F : E.labsJ → Fault)
    (ω : E.labsJ → Bool) : (E.layeredJ P₀ rdo).record F ω = (E.circJ rdo).record F ω :=
  (E.circJ rdo).record_withProg _ (E.run_layeredJ P₀ rdo) F ω

/-- **The layered engine is the noisy circuit of `Spec.circJ`.** -/
theorem noisy_layeredJ [Fintype Out] [DecidableEq Out] (P₀ : ℕ) (rdo : (E.Lab → Bool) → Out) :
    noisy (E.layeredJ P₀ rdo) = noisy (E.circJ rdo) :=
  (E.circJ rdo).noisy_withProg _ (E.run_layeredJ P₀ rdo)

/-- **The layered engine has the Born-rule outcome distribution of `Spec.circJ`** on every
input, for every fault pattern. -/
theorem bornLawI_layeredJ [DecidableEq Out] (P₀ : ℕ) (rdo : (E.Lab → Bool) → Out)
    (ρ : Matrix (E.Name → F2) (E.Name → F2) ℂ) (F : E.labsJ → Fault) (x : Out) :
    CSSInput.bornLawI (E.layeredJ P₀ rdo) ρ F x = CSSInput.bornLawI (E.circJ rdo) ρ F x :=
  (E.circJ rdo).bornLawI_withProg _ (E.run_layeredJ P₀ rdo) ρ F x

/-- **The outcome of the physical circuit is the outcome of the layered engine** run from the
point of the pairs (`Spec.pairX`, `Spec.pairZ`), for every fault pattern and tape on all
labels. -/
theorem outcome_circ_eq_layeredJ (P₀ : ℕ) (rdo : (E.Lab → Bool) → Out) (F : E.Lab → Fault)
    (ω : E.Lab → Bool) :
    (E.circ rdo).outcome (fun l => F l.val) (fun l => ω l.val) =
      (E.layeredJ P₀ rdo).readout (CSSInput.grecord (E.layeredJ P₀ rdo) (E.pairX F ω)
        (E.pairZ F ω) (fun l => F l.val) (fun l => ω l.val)) :=
  (E.outcome_circ_eq rdo F ω).trans
    (congrArg (E.circJ rdo).readout (E.grecord_layeredJ P₀ rdo _ _ _ _).symm)

/-- **The layered program is sorted by clock time.** -/
theorem pairwise_layeredJ_clockTime (P₀ : ℕ) (rdo : (E.Lab → Bool) → Out) :
    (E.layeredJ P₀ rdo).prog.Pairwise fun x y =>
      E.clockTime P₀ x.1.val ≤ E.clockTime P₀ y.1.val := by
  have : Std.Total fun x y : E.labsJ × Op E.Name =>
      E.clockTime P₀ x.1.val ≤ E.clockTime P₀ y.1.val := ⟨fun _ _ => le_total _ _⟩
  have : IsTrans (E.labsJ × Op E.Name) fun x y =>
      E.clockTime P₀ x.1.val ≤ E.clockTime P₀ y.1.val := ⟨fun _ _ _ => le_trans⟩
  exact List.pairwise_insertionSort _ _

/-- The operations of the layered program are those of `Spec.progJ`, on the labels of the
circuit. -/
theorem mem_progJ_of_mem_layeredJ {P₀ : ℕ} {rdo : (E.Lab → Bool) → Out}
    {x : E.labsJ × Op E.Name} (hx : x ∈ (E.layeredJ P₀ rdo).prog) : (x.1.val, x.2) ∈ E.progJ := by
  have hx' : x ∈ E.circProgJ := (List.perm_insertionSort _ _).mem_iff.1 hx
  obtain ⟨y, hy, rfl⟩ := List.mem_pmap.1 hx'
  exact hy

/-- **Operations at one time step of the layered engine act on disjoint names** (Gottesman
`arXiv:1310.2984v3`, line 95): with the engine starting at a positive round `P₀` of the clock,
two distinct operations of the layered program at the same time step act on disjoint names. -/
theorem disjoint_of_mem_layeredJ {P₀ : ℕ} (hP₀ : 0 < P₀) {rdo : (E.Lab → Bool) → Out}
    {x y : E.labsJ × Op E.Name} (hx : x ∈ (E.layeredJ P₀ rdo).prog)
    (hy : y ∈ (E.layeredJ P₀ rdo).prog) (hxy : x ≠ y)
    (ht : E.clockTime P₀ x.1.val = E.clockTime P₀ y.1.val) : x.2.supp.Disjoint y.2.supp :=
  E.disjoint_of_clockTime_eq hP₀ (E.mem_progJ_of_mem_layeredJ hx)
    (E.mem_progJ_of_mem_layeredJ hy) (fun he => hxy (by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
      exact Prod.ext (Subtype.ext h₁) h₂)) ht

end SingleShotBlocks.Phys.Spec
