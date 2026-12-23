/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Machine

/-!
# Polynomial bounds for encoded lengths and running times
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

theorem monotone_eval (p : ℕ[X]) : Monotone fun n => p.eval n := by
  intro a b h
  change p.eval a ≤ p.eval b
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, eval_add]
    exact Nat.add_le_add hp hq
  | monomial n a =>
    rw [eval_monomial, eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

def Bound (a b : ι → ℕ) := ∃ p : ℕ[X], ∀ i, b i ≤ p.eval (a i)

namespace Bound

variable {a b c : ι → ℕ}

theorem same (a : ι → ℕ) : Bound a a :=
  ⟨X, by simp⟩

theorem const (a : ι → ℕ) (n : ℕ) : Bound a fun _ => n :=
  ⟨C n, by simp⟩

theorem mono (h : Bound a b) (h' : ∀ i, c i ≤ b i) : Bound a c := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun i => (h' i).trans (hp i)⟩

theorem trans (h : Bound a b) (g : Bound b c) : Bound a c := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  exact ⟨q.comp p, fun i => by
    rw [eval_comp]
    exact (hq i).trans (monotone_eval q (hp i))⟩

theorem pull (h : Bound a b) (x : α → ι) : Bound (fun i => a (x i)) (fun i => b (x i)) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun i => hp (x i)⟩

theorem add (h : Bound a b) (g : Bound a c) : Bound a fun i => b i + c i := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  exact ⟨p + q, fun i => (Nat.add_le_add (hp i) (hq i)).trans_eq eval_add.symm⟩

theorem mul (h : Bound a b) (g : Bound a c) : Bound a fun i => b i * c i := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  exact ⟨p * q, fun i => (Nat.mul_le_mul (hp i) (hq i)).trans_eq eval_mul.symm⟩

theorem pow (h : Bound a b) (n : ℕ) : Bound a fun i => b i ^ n := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p ^ n, fun i => (Nat.pow_le_pow_left (hp i) n).trans_eq (eval_pow n).symm⟩

theorem succ (h : Bound a b) : Bound a fun i => b i + 1 :=
  h.add (const _ 1)

theorem affine (a : ι → ℕ) (m n : ℕ) : Bound a fun i => m * a i + n :=
  ((const _ m).mul (same _)).add (const _ n)

end Bound

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
