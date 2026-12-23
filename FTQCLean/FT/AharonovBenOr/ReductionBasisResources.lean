/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ReductionBasisSize

/-!
# Costs of substitution with repeated inputs and outputs

The count uses the total number of occupied addresses. The logical
markers are included in the recursive upper bound even at level zero.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
namespace Entrance

variable {e : A ↪ J} {L R : Reader G S m}
    {w p : ℕ} {u : Net G J A B} {v : Terminal G J B}

variable [Nonempty A] [Nonempty B] [Nonempty S]

theorem Paid.iterate (h : Paid e v u) (hs : P.Schedule w p) (L R : Reader G S m) (r : ℕ) :
    (v.compile P R r).Paid (compile P L r e u) := by
  induction r generalizing J A B with
  | zero => exact h.right
  | succ r ih => exact ih (h.next hs L R)

theorem compile_time (e : A ↪ J) (v : Terminal G J B) (u : Net G J A B)
    (hs : P.Schedule w p) (L R : Reader G S m) (r : ℕ) :
    ((v.compile P R r).finish (compile P L r e u)).ticks ≤
      (v.finish u).ticks * (L.body.ticks + (w + R.body.ticks)) ^ r := by
  induction r generalizing J A B with
  | zero => rw [pow_zero, mul_one]; exact le_rfl
  | succ r ih =>
    rw [Terminal.compile, compile, pow_succ', ← mul_assoc]
    exact (ih _ _ _).trans (Nat.mul_le_mul_right _ (time e v u hs L R))

theorem compile_space (e : A ↪ J) (v : Terminal G J B) (u : Net G J A B)
    (hs : P.Schedule w p) (L R : Reader G S m) (r : ℕ) :
    ((v.compile P R r).finish (compile P L r e u)).space ≤
      (v.finish u).space * (max L.body.space (max p R.body.space)) ^ r := by
  induction r generalizing J A B with
  | zero => rw [pow_zero, mul_one]; exact le_rfl
  | succ r ih =>
    rw [Terminal.compile, compile, pow_succ', ← mul_assoc]
    exact (ih _ _ _).trans (Nat.mul_le_mul_right _ (space e v u hs L R))

theorem Paid.compile_count [Fintype J] (h : Paid e v u) (hs : P.Schedule w p)
    (L R : Reader G S m) (r : ℕ) :
    ((v.compile P R r).finish (compile P L r e u)).events.length ≤ Fintype.card J * m ^ r := by
  induction r generalizing J A B with
  | zero =>
    rw [pow_zero, mul_one]
    exact h.right.once.length_le_card
  | succ r ih =>
    have hh := ih (h.next hs L R)
    rw [Fintype.card_prod, Fintype.card_fin, mul_assoc, ← pow_succ'] at hh
    exact hh

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
