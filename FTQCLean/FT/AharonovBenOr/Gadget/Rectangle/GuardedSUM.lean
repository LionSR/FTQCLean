/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.ResetDouble
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.SumColumns

/-!
# A physical two-block rectangle on completely arbitrary input

Each block undergoes two real leading passes. The last pass is
followed by the actual transversal SUM. A single joint budget covers
the factory, each wait, both passes on both blocks, and the SUM.
The conclusion is an identity of matrices before any input is chosen.
It applies to one bad input block as well as to two bad inputs.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

/-- The logical operation stands between two independent local decoders
and a coherent span of outgoing error factors. -/
def SumHandoff (n : ℕ) (T : Both) : Prop :=
  ∃ (L R : Rows) (Y : Cols), f.Reads L ∧ f.Reads R ∧ Y ∈ f.pairSector n ∧
    T = Y * logicalSUM p * inputPair L R

variable {w : Waits I p} {A : Type} [DecidableEq A]

/-- Local handoffs can carry distinct budgets, and the transversal
gate can have its own marks. None of the three has to be clean. -/
theorem carry_sum (c : f.Clock w ↪ A) (F : Finset A) (d : f.Devices w)
    (u : (f.transversal c F d).Outcome) {X Y : Matrix W W ℂ} {a b n : ℕ}
    (hx : f.Handoff a X) (hy : f.Handoff b Y)
    (hn : a + b + (sumDrawColumns c F).card ≤ n) :
    f.SumHandoff n ((f.transversal c F d).operator u * coupled X Y) := by
  obtain ⟨V, L, hv, hl, rfl⟩ := hx
  obtain ⟨Z, R, hz, hr, rfl⟩ := hy
  obtain ⟨J, hj, he⟩ := f.transversal_factor c F d u hv hz hn
  refine ⟨L, R, J, hl, hr, hj, ?_⟩
  rw [← output_input, ← Matrix.mul_assoc, he]

variable [Nonempty I] (hp : 0 < f.degree)
  (a b : f.NativeClock (withTurns w) ↪ A) (F : Finset A)
  (d e : f.NativeStation (withTurns w))

def guardedSUM : KrausFamily Pair Pair :=
  let P := f.transversal (bodyPart (f.testedClock b)) F e.rest
  (KrausFamily.mk P.Outcome P.operator).comp
    (together (f.doubleRepair F hp a b d e false) (f.doubleRepair F hp a b d e true))

theorem guardedSUM_tp : (f.guardedSUM hp a b F d e).IsTP := by
  unfold guardedSUM
  apply KrausFamily.IsTP.comp
  · exact (f.transversal (bodyPart (f.testedClock b)) F e.rest).operator_complete
  apply together_tp
  · exact f.doubleRepair_tp F hp a b d e false
  exact f.doubleRepair_tp F hp a b d e true

theorem guardedSUM_handoff (hk : 0 < f.budget)
    (h : (hits a F).card + (hits b F).card ≤ 1)
    (l : (f.guardedSUM hp a b F d e).Index) :
    f.SumHandoff (hits b F).card ((f.guardedSUM hp a b F d e).op l) :=
  f.carry_sum (bodyPart (f.testedClock b)) F e.rest l.1
    (f.doubleRepair_handoff F hp a b d e false hk h l.2.1)
    (f.doubleRepair_handoff F hp a b d e true hk h l.2.2)
    (f.total_charge b F)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
