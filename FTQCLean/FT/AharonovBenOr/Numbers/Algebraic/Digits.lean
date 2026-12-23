/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Sign
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Bisection

/-!
# A fixed polynomial-time machine for the digits of an algebraic real

The finitely many digits before the isolating scale are constants.
Every subsequent transition compares the signed integer registers
from the polynomial evaluation. The state is the current prefix.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

open Fast (fst snd)

theorem Fast.initial {n : α → ℕ} {f : α → β} (hn : Fast a unary n)
    (hf : Fast a b f) (v : ℕ → β) (k : ℕ) :
    Fast a b fun x => if n x < k then v (n x) else f x := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    apply ((Fast₂.eq.comp hn (Fast.const k)).cond (Fast.const (v k)) ih).of_eq
    intro x
    by_cases h : n x = k
    · simp [h]
    have hh : n x < k + 1 ↔ n x < k := by omega
    simp [hh, h]

def crossing (p : ℤ[X]) (t : ℕ × ℕ) :=
  decide (aeval (middle t.2 t.1) p ≤ 0)

theorem crossing_fast (p : ℤ[X]) : Fast (both unary binary) flag (crossing p) := by
  have h : Fast (both unary binary) (both binary unary)
      (fun t => (2 * t.2 + 1, t.1 + 1)) :=
    (Fast.binary_succ.comp (Fast.double.comp snd)).pair (Fast.succ.comp fst)
  apply ((fast_sign p).comp h).of_eq
  intro t
  rfl

variable {x : ℝ}

theorem next_digit (hx : IsAlgebraic ℤ x) (hl : 0 ≤ x) :
    ∃ f : ℕ × ℕ → ℕ, Fast (both unary binary) binary f ∧
      ∀ k, f (k, trunc x k) = trunc x (k + 1) := by
  obtain ⟨p, δ, hd, hp⟩ := isolating hx
  obtain ⟨l, hh⟩ := exists_pow_lt_of_lt_one hd (show (1 / 2 : ℝ) < 1 by norm_num)
  have h := Fast₂.bit.comp (crossing_fast p) snd
  refine ⟨_, Fast.initial fst h (fun k => trunc x (k + 1)) l, fun k => ?_⟩
  by_cases hk : k < l
  · exact ite_eq_left hk
  rw [ite_eq_right hk]
  have he := (middle_error hl k).trans
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_not_gt hk)).trans_lt hh)
  simp only [crossing, hp _ he]
  exact trunc_succ hl k

theorem trunc_fast (hx : IsAlgebraic ℤ x) (hl : 0 ≤ x) (hu : x ≤ 1) :
    Fast unary binary (trunc x) := by
  obtain ⟨f, hf, he⟩ := next_digit hx hl
  have h := Fast.identity unary
  have hr := ((Bound.const _ 4).mul h.unary_bound.succ).succ
  exact Fast.recurse (s := fun _ i => trunc x i) (f := fun _ t => f t) h
    (Fast.const _) (hf.comp snd) (fun _ i _ => he i) hr (fun k i hi => by
      rw [binary_length]
      exact Nat.succ_le_succ
        (Nat.mul_le_mul_left _ ((trunc_size hu _).trans (Nat.succ_le_succ hi))))

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
