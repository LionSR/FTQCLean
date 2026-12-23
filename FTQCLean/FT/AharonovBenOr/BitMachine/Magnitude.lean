/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Sizes
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Names

/-!
# Conversion between integer magnitude and tape length
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

theorem magnitude (x : Digit) (h : (digitCode x).length ≤ n) : Within x (2 ^ n) := by
  simp only [digitCode, signed, both, pair_length, binary_length] at h
  unfold Within
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact (Nat.size_le.mp (by omega)).le

theorem grid_magnitude {X : Grid d} (h : (grid d X).length ≤ n) : Small X (2 ^ n) :=
  fun i j => magnitude _ ((grid_member X i j).trans h)

theorem digit_length (x : Digit) (hx : Within x (2 ^ n)) : (digitCode x).length ≤
    40 * (n + 1) + 16 := by
  obtain ⟨ha, hb, hc, hd⟩ := hx
  have aux {m : ℕ} (h : m ≤ 2 ^ n) : m.size ≤ n + 1 :=
    (Nat.size_le_size h).trans_eq Nat.size_pow
  simp only [digitCode, signed, both, pair_length, binary_length]
  have := aux ha
  have := aux hb
  have := aux hc
  have := aux hd
  omega

def recordBound (n k : ℕ) := n * (2 * k + 2) + 1

def gridBound (d k : ℕ) := recordBound d (recordBound d (40 * (k + 1) + 16))

theorem grid_length {X : Grid d} (h : Small X (2 ^ n)) :
    (grid d X).length ≤ gridBound d n :=
  array_bound fun i => array_bound fun j => digit_length _ (h i j)

theorem Bound.record {a r s : α → ℕ} (hr : Bound a r) (hs : Bound a s) :
    Bound a fun x => recordBound (r x) (s x) :=
  (hr.mul (((Bound.const _ 2).mul hs).add (Bound.const _ 2))).succ

theorem Bound.grid {a r : α → ℕ} (hr : Bound a r) (d : ℕ) :
    Bound a fun x => gridBound d (r x) :=
  (Bound.const _ d).record ((Bound.const _ d).record
    (((Bound.const _ 40).mul hr.succ).add (Bound.const _ 16)))

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
