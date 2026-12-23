/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Band

/-!
# Concatenating and copying bands with verified offsets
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

theorem Band.join (hp : Band w d h R n p)
    (hq : Band w d h (fun j => R (n + j)) m q) : Band w d h R (n + m) (p.par q) := by
  refine ⟨by rw [par, hp.inputs, hq.inputs, Nat.add_mul],
    by rw [par, hp.outputs, hq.outputs, Nat.add_mul],
    by rw [par, hp.ticks, hq.ticks, max_self],
    by rw [par, hp.size, hq.size, base_add], ?_, ?_⟩
  · intro b t a
    rw [sum_range_add]
    simp only [par, hp.inputs, hp.size, hp.gates, hq.gates, placed_add w R b t a n]
  intro b t a i j hi hj
  by_cases hv : i < n
  · have hl := Nat.mul_le_mul_right d (show i + 1 ≤ n from hv)
    rw [Nat.add_mul, one_mul] at hl
    have hu : i * d + j < n * d := by omega
    simpa only [par, hp.outputs, ite_eq_left hu] using hp.pin b t a i j hv hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hv)
  have he : (n + k) * d + j = n * d + (k * d + j) := by
    rw [Nat.add_mul, Nat.add_assoc]
  simp only [par, he, hp.inputs, hp.outputs, hp.size, placed_add w R b t a n,
    ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]
  exact hq.pin _ t _ k j (by omega) hj

theorem Band.congr {S : ℕ → Wiring G} (hp : Band w d h R n p)
    (he : ∀ i, i < n → R i = S i) : Band w d h S n p := by
  have hb (i : ℕ) (hi : i ≤ n) : base R i = base S i := by
    refine sum_congr rfl fun j hj => ?_
    rw [he j ((mem_range.mp hj).trans_le hi)]
  have hs (b t : ℕ) (a : Leads G) (i : ℕ) (hi : i < n) :
      placed w R b t a i = placed w S b t a i := by
    rw [placed, placed, he i hi, hb i hi.le]
  refine ⟨hp.inputs, hp.outputs, hp.ticks, hp.size.trans (hb _ le_rfl), ?_, ?_⟩
  · intro b t a
    rw [hp.gates]
    refine sum_congr rfl fun i hi => ?_
    rw [hs b t a i (mem_range.mp hi)]
  intro b t a i j hi hj
  rw [hp.pin b t a i j hi hj, hs b t a i hi]

theorem Band.repeat (hp : Band w d h R n p) (e : ∀ j, R (n + j) = R j) (k : ℕ) :
    Band w d h R ((k + 1) * n) (p.copies k) := by
  induction k with
  | zero => rw [zero_add, one_mul]; exact hp
  | succ k ih =>
    rw [copies, Nat.succ_mul, Nat.add_comm _ n]
    exact hp.join (ih.congr fun i _ => (e i).symm)

end Wiring

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
