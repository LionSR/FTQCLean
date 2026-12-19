/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.Uniform157Code

/-!
# Lemma 15.7: the flips of the cells of a live location fix the ideal run

For a live location of `E` (a measurement or a preparation) whose cell a spacetime stabilizer
flips, the frame of the flip of its seven cells by a word of the simplex code
(`QHam.flFrame`) fixes the ideal run of the simulation with waits:

* at a measurement, the frame is the stabilizer of the code on the block before the coupling
  of the measurement gadget, pushed through the coupling and the seven measurements;
* at a preparation of a prepared qubit, it is the stabilizer of the code on the block that the
  gadget replaces, pushed through the seven preparations of the encoder;
* at a first preparation in the basis `X`, the seven cells are the record of `|0⟩` in the
  basis `X`.

## Main statements

* `QHam.act_flFrame_cells`: the frame of the flip fixes the run.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.67); Section 14.4.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

-- SKEL unit=g15.ls_cells size=L route=split the program at the block of l; act_code_prefix before it (type X for a measurement in the basis Z, type Z in the basis X); push through the coupling and the seven measurements with foldl_slotC_xRun: the cells flip by d and the word stays on the measured ancilla, which is the Pauli part of flFrame (mCopy, mZ); the rest of the program does not touch the ancilla
/-- The flip of the cells of a measurement that a stabilizer flips fixes the ideal run. -/
theorem act_flFrame_meas (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) {Ω : Finset E.L}
    {V : PFrame E.L E.Q} (hV : Stab E Ω V) (l : {l : E.L // IsLive E l})
    (hl : Sum.inl l ∈ flipped E (V.flip, V.pauli.x)) (q : E.Q)
    (hm : ((l.val, Op.meas q) : E.fixC.L × Op E.fixC.Q) ∈ E.fixC.prog) (d : W7) (hd : Exact d false) :
    (flFrame E σ (blkT E σ (Sum.inl l) d) (blkX E σ (Sum.inl l) d)).act
        (runC (ftW E σ).prog (idealM (ftW E σ))) =
      runC (ftW E σ).prog (idealM (ftW E σ)) := by
  sorry

-- SKEL unit=g15.ls_cells size=L route=the cell of a preparation is flipped by the bit of the stabilizer that anticommutes with the prepared operator: either q was prepared before (act_code_prefix before the block, pushed through the seven preparations of the encoder: flips off prepCells, signs on prepCells) or the preparation is the first of q, then the bit is a Z bit, the basis is X and the record of |0> in the basis X is uniform
/-- The flip of the cells of the encoder of a preparation that a stabilizer flips fixes the
ideal run. -/
theorem act_flFrame_prep (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) {Ω : Finset E.L}
    {V : PFrame E.L E.Q} (hV : Stab E Ω V) (l : {l : E.L // IsLive E l})
    (hl : Sum.inl l ∈ flipped E (V.flip, V.pauli.x)) (q : E.Q)
    (hm : ((l.val, Op.prep q) : E.fixC.L × Op E.fixC.Q) ∈ E.fixC.prog) (d : W7) (hd : Exact d false) :
    (flFrame E σ (blkT E σ (Sum.inl l) d) (blkX E σ (Sum.inl l) d)).act
        (runC (ftW E σ).prog (idealM (ftW E σ))) =
      runC (ftW E σ).prog (idealM (ftW E σ)) := by
  sorry

/-- **The flip of the cells of a live location that a stabilizer flips fixes the ideal
run.** -/
theorem act_flFrame_cells (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) {Ω : Finset E.L}
    {V : PFrame E.L E.Q} (hV : Stab E Ω V) (l : {l : E.L // IsLive E l})
    (hl : Sum.inl l ∈ flipped E (V.flip, V.pauli.x)) (d : W7) (hd : Exact d false) :
    (flFrame E σ (blkT E σ (Sum.inl l) d) (blkX E σ (Sum.inl l) d)).act
        (runC (ftW E σ).prog (idealM (ftW E σ))) =
      runC (ftW E σ).prog (idealM (ftW E σ)) := by
  obtain ⟨x, hx, hxl, ⟨q, hq⟩ | ⟨q, hq⟩⟩ := l.property
  · exact act_flFrame_prep E σ hE hσ hV l hl q (by
      obtain ⟨x1, x2⟩ := x
      cases hxl; cases hq; exact hx) d hd
  · exact act_flFrame_meas E σ hE hσ hV l hl q (by
      obtain ⟨x1, x2⟩ := x
      cases hxl; cases hq; exact hx) d hd

end QHam
