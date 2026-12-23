/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Machine
import FTQCLean.FT.AharonovBenOr.Printer.File.Depth

/-!
# Padding a finite occurrence index leaves every printed token unchanged
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

def padIndex (L : Implementation G H s) (h : s ≤ n) : Implementation G H n :=
  ⟨fun g => (L.body g).index (Fin.castLE h)⟩

theorem pad_script (L : Implementation G H s) (h : s ≤ n) :
    expandFile (padIndex L h) = expandFile L := by
  have he : bodyFile (padIndex L h) = bodyFile L := by
    funext g
    unfold bodyFile
    change normalize (encode ((L.body g).index _)) = _
    rw [encode_index]
  rw [expandFile, he, expandFile]

theorem pad_clock {L : Implementation G H s} (h : s ≤ n)
    (ht : L.Fits t w) (hw : w ≤ k) :
    (padIndex L h).Fits t k := by
  refine ⟨fun g => ?_, fun g => (Net.timed_index _ _).mpr (ht.timed g),
    fun g => (Net.ticks_index _ _).trans (ht.ticks g), fun g => ?_⟩
  · change ((L.body g).index _).events.Nodup
    rw [Net.events_index]
    exact (ht.once g).map (fun i j e => Fin.ext (congrArg (@Fin.val n) e))
  exact (Net.space_index _ _).trans_le ((ht.space g).trans (Nat.mul_le_mul_left _ hw))

theorem pad_close {L : Implementation G H s} (h : s ≤ n)
    (ha : L.Approximates ε) (he : ε ≤ μ) :
    (padIndex L h).Approximates μ := by
  intro g
  change Diamond (((L.body g).index _).ideal.map - _) _
  rw [Net.ideal_index]
  exact (ha g).mono he

theorem bits_enough (v : ℕ) {e : ℝ} (he : 0 < e) :
    FinitePrecision.radius (localBits v e) ≤ Entrance.tolerance v e := by
  have h := Program.request_bound (Entrance.tolerance_pos v he)
  change 2 * FinitePrecision.radius (2 * Entrance.digits v e) ≤ _ at h
  rw [← bits_eq, FinitePrecision.radius_step] at h
  linarith

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
