/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Panels

/-!
# Addressed rows of fixed input and output widths and duration with different gate counts
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

namespace Wiring

variable {p q : Wiring G} {R : ℕ → Wiring G} {h b k : ℕ}

def base (R : ℕ → Wiring G) (i : ℕ) := ∑ j ∈ range i, (R j).size

def placed (w : ℕ) (R : ℕ → Wiring G) (b t : ℕ) (a : Leads G) (i : ℕ) :=
  (R i).run (b + base R i) t (shift (i * w) a)

structure Band (w d h : ℕ) (R : ℕ → Wiring G) (n : ℕ) (p : Wiring G) : Prop where
  inputs : p.inputs = n * w
  outputs : p.outputs = n * d
  ticks : p.ticks = h
  size : p.size = base R n
  gates : ∀ b t a, (p.run b t a).2 = ∑ i ∈ range n, (placed w R b t a i).2
  pin : ∀ b t a i j, i < n → j < d →
    (p.run b t a).1 (i * d + j) = (placed w R b t a i).1 j

theorem base_add (R : ℕ → Wiring G) (n k : ℕ) :
    base R (n + k) = base R n + base (fun j => R (n + j)) k :=
  sum_range_add _ _ _

theorem base_intervals (R : ℕ → Wiring G) (n b : ℕ) :
    ∑ i ∈ range n, interval (b + base R i) (R i).size = interval b (base R n) := by
  induction n with
  | zero => simp [base, interval]
  | succ n ih =>
    rw [sum_range_succ, ih, interval_join]
    simp only [base, sum_range_succ]

theorem placed_add (w : ℕ) (R : ℕ → Wiring G) (b t : ℕ) (a : Leads G) (n i : ℕ) :
    placed w R b t a (n + i) =
      placed w (fun j => R (n + j)) (b + base R n) t (shift (n * w) a) i := by
  have hs : shift ((n + i) * w) a = shift (i * w) (shift (n * w) a) := by
    funext j
    rw [shift, shift, shift, Nat.add_mul, Nat.add_assoc]
  simp only [placed, base_add R n i, hs, Nat.add_assoc]

theorem Band.first (hi : (R 0).inputs = w) (ho : (R 0).outputs = d)
    (ht : (R 0).ticks = h) : Band w d h R 1 (R 0) := by
  have zero (b t : ℕ) (a : Leads G) : placed w R b t a 0 = (R 0).run b t a := by
    have hz : shift 0 a = a := by funext j; simp only [shift, zero_add]
    simp only [placed, zero_mul, hz, base, range_zero, sum_empty, add_zero]
  refine ⟨by rw [one_mul]; exact hi, by rw [one_mul]; exact ho,
    ht, by simp [base], ?_, ?_⟩
  · intro b t a
    rw [sum_range_one, zero]
  intro b t a i j hil _
  rw [show i = 0 by omega, zero, zero_mul, zero_add]

end Wiring

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
