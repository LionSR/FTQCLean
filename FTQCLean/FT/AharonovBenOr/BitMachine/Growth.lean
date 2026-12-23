/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Magnitude

/-!
# Growth of integer entries through a full matrix product

The bound includes the two nonnegative registers used for each
signed coordinate. Cancellation cannot hide a large intermediate.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

theorem coord {x x' y y' : ℕ} (hx : x ≤ n) (hx' : x' ≤ n) (hy : y ≤ m) (hy' : y' ≤ m) :
    x * y + x' * y' ≤ 2 * (n * m) := by
  rw [two_mul]
  exact Nat.add_le_add (Nat.mul_le_mul hx hy) (Nat.mul_le_mul hx' hy')

theorem times_bound {x y : Digit} (hx : Within x n) (hy : Within y m) :
    Within (Digit.times x y) (4 * (n * m)) := by
  obtain ⟨a, b, c, d⟩ := hx
  obtain ⟨e, f, g, h⟩ := hy
  rw [show 4 * (n * m) = 2 * (n * m) + 2 * (n * m) by omega]
  exact ⟨Nat.add_le_add (coord a b e f) (coord c d h g),
    Nat.add_le_add (coord a b f e) (coord c d g h),
    Nat.add_le_add (coord a b g h) (coord c d e f),
    Nat.add_le_add (coord a b h g) (coord c d f e)⟩

theorem sum_bound (t : Finset (Fin d)) (f : Fin d → Digit) (h : ∀ i, Within (f i) n) :
    Within (∑ i ∈ t, f i) (t.card * n) := by
  induction t using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | insert i s hi ih =>
    obtain ⟨a, b, c, d⟩ := h i
    obtain ⟨e, f, g, h⟩ := ih
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    exact ⟨Nat.add_le_add a e, Nat.add_le_add b f, Nat.add_le_add c g, Nat.add_le_add d h⟩

theorem times_small {A B : Grid d} (ha : Small A n) (hb : Small B m) :
    Small (Grid.times A B) (d * (4 * (n * m))) := by
  intro i j
  have h := sum_bound Finset.univ (fun r => Digit.times (A i r) (B r j))
    (fun r => times_bound (ha _ _) (hb _ _))
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

theorem word_small {g : Fin m → Grid d} (hg : ∀ i, Small (g i) (2 ^ n))
    (w : Word (Fin m)) :
    Small (product g w) (2 ^ ((d + 2 + n) * w.length)) := by
  induction w with
  | nil =>
    intro i j
    rw [product, Grid.diag, List.length_nil, Nat.mul_zero, pow_zero]
    split <;> exact ⟨by decide, by decide, by decide, by decide⟩
  | cons i w ih =>
    have hz := times_small (hg i) ih
    have hs : d * (4 * (2 ^ n * 2 ^ ((d + 2 + n) * w.length))) ≤
        2 ^ ((d + 2 + n) * (i :: w).length) := by
      rw [List.length_cons, Nat.mul_succ, Nat.add_comm _ (d + 2 + n), pow_add,
        pow_add, pow_add]
      simp only [Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    intro j k
    obtain ⟨a, b, c, e⟩ := hz j k
    exact ⟨a.trans hs, b.trans hs, c.trans hs, e.trans hs⟩

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
