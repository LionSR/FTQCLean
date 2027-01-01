/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSCircuit.SelectRoutedUnion
import FTQCLean.FT.ExRec.Hilbert.Memory.Trunc

/-!
# Dropping the last locations of a circuit with selected attempts

The circuit with classical control of a circuit with selected attempts
(`CSSTower.SelectCircuit.routedCM`) reads the records only, and a location that is not a
measurement keeps the records. So its last locations may be dropped, when none of them is a
measurement, without changing the outcome distribution under the noise of Definition 14.1 with
environment blocks: every realization is realized in the circuit of the first locations, with
the faults among them (`HilbertStrip.CMCircuit.noisyEnvAny_realizedDrop_trunc`).

In the tower of AGP's simulations with attempts (`AGP.Compile.towerSel`) the last locations of
every level are waits: the placeholders of the attempts, after which no location uses their
qubits.

## Main statements

* `CSSTower.SelectCircuit.upd_routedCM_of_ne_meas`: a location that is not a measurement keeps
  the records.
* `CSSTower.SelectCircuit.noisyEnvAny_realizedDrop_trunc_routedCM`: **the noise with environment
  blocks on the circuit is realized in the circuit of its first `n' + 2` locations**, when none
  of the others is a measurement.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 14.1; P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, §8.3.
-/

open Finset

namespace HilbertMB

namespace Kit

variable {Q L : Type} [DecidableEq L]

/-- **A location that is not a measurement keeps the records.** -/
theorem updOf_of_ne_meas (β : Bool) (l : L) (mv : Bool) (op : CSSTower.Op Q)
    (c : (shOf β mv op).Ov) (r : L → Bool) (h : ∀ q, op ≠ .meas q) : updOf β l mv op c r = r := by
  cases op with
  | prep _ => rfl
  | cnot _ _ _ => rfl
  | meas q => exact absurd rfl (h q)
  | wait _ => cases mv <;> rfl

end Kit

end HilbertMB

namespace CSSTower

namespace SelectCircuit

open HilbertStrip HilbertStrip.CMCircuit

variable {Out : Type} (D : SelectCircuit Out) (h2 : 2 ≤ D.prog.length)

/-- **A location that is not a measurement keeps the records** in the circuit with classical
control. -/
theorem upd_routedCM_of_ne_meas {j : Fin (D.prog.length - 2 + 2)}
    (hj : ∀ q, (D.locAt h2 j).2 ≠ .meas q) (m : D.L → Bool) (o : (D.routedCM h2).O j) :
    (D.routedCM h2).upd j m o = m :=
  HilbertMB.Kit.updOf_of_ne_meas _ _ _ _ _ _ hj

/-- The circuit with classical control reads the records only. -/
theorem read_routedCM (m : D.L → Bool) (x y : D.Q → F2) :
    (D.routedCM h2).read m x = (D.routedCM h2).read m y :=
  rfl

/-- The location number `j` is in the program after its first `n' + 2` locations when
`n' + 2 ≤ j`. -/
theorem locAt_mem_drop {n' : ℕ} {j : Fin (D.prog.length - 2 + 2)} (hj : n' + 2 ≤ j.val) :
    D.locAt h2 j ∈ D.prog.drop (n' + 2) := by
  have hlt := lt_length_of_two h2 j
  rw [List.mem_iff_getElem]
  refine ⟨j.val - (n' + 2), by rw [List.length_drop]; omega, ?_⟩
  rw [List.getElem_drop, locAt]
  congr 1
  omega

variable [Fintype Out] [DecidableEq Out]

/-- **The noise with environment blocks on the circuit with classical control is realized in the
circuit of its first `n' + 2` locations**, with the blocks of these locations and the faults
among them, when none of the other locations is a measurement. -/
theorem noisyEnvAny_realizedDrop_trunc_routedCM (blk : Fin (D.prog.length - 2 + 2) → Finset D.Q)
    (En : Finset D.Q) {n' : ℕ} (h : n' ≤ D.prog.length - 2)
    (hmeas : ∀ x ∈ D.prog.drop (n' + 2), ∀ q, x.2 ≠ .meas q) :
    ((D.routedCM h2).noisyEnvAny blk En).RealizedDrop
      (((D.routedCM h2).trunc n' h).noisyEnvAny (fun j => blk (truncEmb h j)) En)
      (truncEmb h) :=
  noisyEnvAny_realizedDrop_trunc _ blk En h
    (fun _ hj m o => D.upd_routedCM_of_ne_meas h2 (hmeas _ (D.locAt_mem_drop h2 hj)) m o)
    (D.read_routedCM h2)

end SelectCircuit

end CSSTower
