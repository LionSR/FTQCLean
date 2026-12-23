/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Read.Paid

/-!
# Physical resources through all reader levels

Each symbolic report contributes one address to the initial count.
The depth and space bounds include every propagated decoder layer.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SupportedChannel

variable {α : A → Bool} {β : B → Bool} {δ : C → Bool}
    {U : Space Q B A} {V : Space (words S Q) B A}

namespace Terminal

variable {w p : ℕ} [Nonempty S] [Nonempty B] {v : Terminal G J B} {u : Net G J A B}

theorem Paid.compile (h : v.Paid u) (hs : P.Schedule w p) (R : Reader G S m) (r : ℕ) :
    (v.compile P R r).Paid (P.compile r u) := by
  induction r generalizing J A B with
  | zero => exact h
  | succ r ih => exact ih (h.next hs R)

theorem compile_time (v : Terminal G J B) (u : Net G J A B)
    (hs : P.Schedule w p) (R : Reader G S m) (r : ℕ) :
    ((v.compile P R r).finish (P.compile r u)).ticks ≤
      (v.finish u).ticks * (w + R.body.ticks) ^ r := by
  induction r generalizing J A B with
  | zero => rw [pow_zero, mul_one]; exact le_rfl
  | succ r ih =>
    rw [compile, Book.compile, pow_succ', ← mul_assoc]
    exact (ih _ _).trans (Nat.mul_le_mul_right _ (v.step_time u hs R))

theorem compile_space (v : Terminal G J B) (u : Net G J A B)
    (hs : P.Schedule w p) (R : Reader G S m) (r : ℕ) :
    ((v.compile P R r).finish (P.compile r u)).space ≤
      (v.finish u).space * (max p R.body.space) ^ r := by
  induction r generalizing J A B with
  | zero => rw [pow_zero, mul_one]; exact le_rfl
  | succ r ih =>
    rw [compile, Book.compile, pow_succ', ← mul_assoc]
    exact (ih _ _).trans (Nat.mul_le_mul_right _ (v.step_space u hs R))

theorem Paid.compile_count [Fintype J] (h : v.Paid u) (hs : P.Schedule w p)
    (R : Reader G S m) (r : ℕ) :
    ((v.compile P R r).finish (P.compile r u)).events.length ≤ Fintype.card J * m ^ r := by
  induction r generalizing J A B with
  | zero =>
    rw [pow_zero, mul_one]
    exact h.once.length_le_card
  | succ r ih =>
    have hh := ih (h.next hs R)
    rw [Fintype.card_prod, Fintype.card_fin, mul_assoc, ← pow_succ'] at hh
    exact hh

end Terminal

end

end FTQCLean.AharonovBenOr.LevelReduction
