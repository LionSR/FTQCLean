/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Arithmetic
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Pins

/-!
# The physical site digit after recursive growth and a change of columns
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

open Seam

def slot (S : Ports) : (r : ℕ) → {A : Ports} → region S r A → ℕ
  | 0, _, _ => 0
  | r + 1, A, i =>
    position S (origin S r (A := grid A S) i).2 * Fintype.card S ^ r +
      slot S r (A := grid A S) i

theorem slot_lt (S : Ports) (r : ℕ) (i : region S r A) : slot S r i < Fintype.card S ^ r := by
  induction r generalizing A with
  | zero => rw [pow_zero]; exact Nat.zero_lt_one
  | succ r ih =>
    let j := origin S r (A := grid A S) i
    have hh := Nat.mul_le_mul_right (Fintype.card S ^ r) ((natural_order S).lt j.2)
    rw [Nat.succ_mul, ← pow_succ'] at hh
    exact (Nat.add_lt_add_left (ih (A := grid A S) i) _).trans_le hh

theorem region_rank (S : Ports) (r : ℕ) (p : A → ℕ) (i : region S r A) :
    regionOrder S r p i = p (origin S r i) * Fintype.card S ^ r + slot S r i := by
  induction r generalizing A with
  | zero => rw [pow_zero, Nat.mul_one, slot, Nat.add_zero]; rfl
  | succ r ih =>
    rw [regionOrder, origin, slot, pow_succ']
    erw [ih (A := grid A S) (CircuitCode.blocksOf S p) i]
    unfold CircuitCode.blocksOf productOrder
    ring

theorem raised_slot (S : Ports) (r : ℕ) (e : A ≃ B) (i : region S r A) :
    origin S r (raised S r e i) = e (origin S r i) ∧ slot S r (raised S r e i) = slot S r i := by
  induction r generalizing A B with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih =>
    obtain ⟨ho, hh⟩ := ih (gridMove S e) i
    rw [origin, origin, slot, slot, raised]
    erw [ho, hh]
    exact ⟨rfl, rfl⟩

theorem column_slot (Q S : Ports) (r : ℕ) (a : Q) (i : region S r A) :
    origin S r (Seam.columns Q S r A (a, i)) = (a, origin S r i) ∧
    slot S r (Seam.columns Q S r A (a, i)) = slot S r i := by
  induction r generalizing A with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih =>
    obtain ⟨ho, hh⟩ := ih (A := grid A S) i
    let j : grid Q (grid A S) ≃ grid (grid Q A) S := (Equiv.prodAssoc Q A S).symm
    obtain ⟨hx, hy⟩ := raised_slot S r j (Seam.columns Q S r (grid A S) (a, i))
    rw [origin, origin, slot, slot, Seam.columns]
    erw [Equiv.trans_apply, hx, hy, ho, hh]
    exact ⟨rfl, rfl⟩

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
