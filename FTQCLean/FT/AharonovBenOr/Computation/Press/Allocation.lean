/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Padding
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Translated

/-!
# Compatibility with the error and size budgets of the direct reduction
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

variable (D : Bank G H w d)

def factor (w d : ℕ) := CircuitCode.installation (work w d) d

def accuracy (w d k j n : ℕ) :=
  reserve (factor w d) j (Launch.volume k n)

def bits (w d k j n : ℕ) :=
  localPrecision (factor w d) j (Launch.volume k n)

def height (w d k j n : ℕ) :=
  rounds (factor w d) j (Launch.volume k n)

theorem truncate (w d k j n : ℕ) : min (accuracy w d k j n) 1 = accuracy w d k j n :=
  min_eq_left ((reserve_half _ _ _).trans (by norm_num))

theorem allotted (w d k j n : ℕ) :
    Script.slots w (clock w d (bits w d k j n)) ≤
      Launch.count k (work w d) d n (accuracy w d k j n) := by
  rw [Launch.count, truncate, bits, ← reserve_bits]
  exact local_size _ _ _ _

def implementation (k j n : ℕ) := padIndex (D.impl (bits w d k j n)) (allotted w d k j n)

theorem implementation_fits (k j n : ℕ) :
    (implementation D k j n).Fits
      (Launch.duration k (work w d) d n (accuracy w d k j n)) (work w d) := by
  have hh := pad_clock (allotted w d k j n) (D.fits (bits w d k j n)) (work_le w d)
  have ht : clock w d (bits w d k j n) =
      Launch.duration k (work w d) d n (accuracy w d k j n) := by
    rw [Launch.duration, truncate, bits, ← reserve_bits, local_clock]
    rfl
  rw [← ht]
  exact hh

theorem implementation_close (k j n : ℕ) :
    (implementation D k j n).Approximates (Launch.perGate k n (accuracy w d k j n)) := by
  apply pad_close _ (D.close _)
  rw [Launch.perGate, truncate, bits, ← reserve_bits]
  exact bits_enough _ (reserve_pos _ _ _)

theorem allocation (k j n : ℕ)
    (ha : b ≤ Launch.volume k n * Launch.scale k (work w d) d n (accuracy w d k j n)) :
    height w d k j n = PhysicalClock.depth 1 b (precision (accuracy w d k j n)) := by
  rw [Launch.scale, truncate, Entrance.scale, accuracy, reserve_digits] at ha
  rw [precision, truncate]
  exact depth_exact (w := work w d) (d := d) rfl ha

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
