/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.Overhead.Count

/-!
# A menu of towers on the clock

In the basic model of Gottesman (`arXiv:1310.2984v3`, line 95 of the source) every location
takes one time step. The clock of `FTQCLean/FT/ConstantOverhead/HGP/Protocol.lean` runs a family of
towers, each on its schedule from its start inside its window (`SingleShotSpace.clockTimeline`,
`SingleShotSpace.clockLayout`). A protocol whose gate slots choose their correction pair from a
menu (`FTQCLean/FT/ConstantOverhead/HGP/TowerLaw/Menu.lean`) has up to two candidate towers per
slot: the own tower of the slot and an alternate. The source prepares "up to two ancilla
preparations" per logical location (line 655; line 597 for the `π/8` gate), and ancillas for
upcoming gates may be prepared in parallel (lines 511 and 515).

The towers are indexed by a finite type `ι` with a slot map `slot : ι → Fin M` sending each tower
to the protocol step that prepares its pair. The schedule of every tower of step `c` ends at the
step end

`stepEnd Pt slot t = (slot t + 1) · Pt + 1`,

so that its last time step is the first time step `(slot t + 1) · Pt` of the protocol step in
which its pair is injected; all towers of one step run in parallel, in the same window of `L` time
steps ending at that time step. The windows of
distinct steps are disjoint (`SingleShotSpace.pairwise_stepWindow`), so at every time step only
the towers of one step are alive, and the width of the towers is at most the largest number of
qubits of the towers of one step (`FTQCLean.Timeline.width_sigma_le_sup_fibre`, in
`FTQCLean/FT/Magic/Schedule/QubitTimeline.lean`).

## Main definitions

* `SingleShotSpace.stepEnd`.

## Main statements

* `SingleShotSpace.le_stepEnd`: a window of length at most a protocol step fits before the step
  end.
-/

namespace SingleShotSpace

variable {ι : Type*} {M : ℕ}

/-- **The end of the schedule of a tower**: tower `t` belongs to the protocol step `slot t` of
length `Pt`, and its schedule ends at `(slot t + 1) Pt + 1`: its last time step is the first time
step `(slot t + 1) Pt` of the next protocol step, in which its pair is injected, and the first
location of the engine on the pair is at the time step after. -/
def stepEnd (Pt : ℕ) (slot : ι → Fin M) (t : ι) : ℕ := ((slot t : ℕ) + 1) * Pt + 1

/-- A window of length at most a protocol step fits before the step end. -/
theorem le_stepEnd {Pt L : ℕ} (hL : L ≤ Pt) (slot : ι → Fin M) (t : ι) :
    L ≤ stepEnd Pt slot t :=
  (hL.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans (Nat.le_succ _)

end SingleShotSpace
