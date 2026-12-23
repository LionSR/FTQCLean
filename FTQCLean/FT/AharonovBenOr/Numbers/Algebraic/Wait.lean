/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Uniform

/-!
# Adding a one-tick physical wait at a live port boundary

The printer has a fixed prefix and suffix per wait. Input waits
handle operations whose outputs are entirely discarded.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

open Script

structure Wait (G : Alphabet Q) (A B : Ports) (w : ℕ) where
  step : Script G A B → Script G A B
  charge : ∀ {t} {u}, Charge u w t → Charge (step u) w (t + w)
  ticks : ∀ u, (step u).ticks = u.ticks + 1
  ideal : ∀ u, (step u).ideal.map = u.ideal.map
  before : List (Token G.Symbol)
  after : List (Token G.Symbol)
  print : ∀ u, encode (step u) = before ++ encode u ++ after

theorem wait_exists (h : Pulse G A w ∨ Pulse G B w) : Nonempty (Wait G A B w) := by
  rcases h with ⟨p, hp, ht, he⟩ | ⟨p, hp, ht, he⟩
  · refine ⟨⟨fun u => p.thenDo u, ?_, ?_, ?_, encode p, [serial], fun _ => rfl⟩⟩
    · intro t u h
      rw [Nat.add_comm]
      exact hp.thenDo h
    · intro u
      rw [Net.ticks, ht, Nat.add_comm]
    intro u
    rw [ideal_then, he, LinearMap.comp_id]
  refine ⟨⟨fun u => u.thenDo p, fun h => h.thenDo hp, ?_, ?_, [],
    encode p ++ [serial], ?_⟩⟩
  · intro u
    rw [Net.ticks, ht]
  · intro u
    rw [ideal_then, he, LinearMap.id_comp]
  intro u
  rw [encode, List.nil_append, List.append_assoc]

namespace Wait

variable (r : Wait G A B w)

theorem spec {u : Script G A B} (h : Charge u w t) (n : ℕ) :
    Charge (r.step^[n] u) w (t + n * w) ∧ (r.step^[n] u).ticks = u.ticks + n ∧
      (r.step^[n] u).ideal.map = u.ideal.map := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul, ← Nat.add_assoc]
    exact ⟨r.charge ih.1, by rw [r.ticks, ih.2.1, Nat.add_assoc], (r.ideal _).trans ih.2.2⟩

end Wait

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
