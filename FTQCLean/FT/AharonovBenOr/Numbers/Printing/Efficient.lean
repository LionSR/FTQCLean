/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Polylog
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Labels

/-!
# The three conclusions of Theorem 7 for finite algebraic source descriptions

The output contains every physical operation including spectator
waits. A single bit machine works across sizes, wirings and requested
accuracies for each fixed pair of alphabets.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

open Program Entrance

structure Approximation (u : Net G J A B) [Fintype I] (v : Net H I A B)
    (w d : ℕ) (ε : ℝ) : Prop where
  numbered : v.Numbered
  timed : v.Timed
  space : v.space ≤ u.space * w
  time : (v.ticks : ℝ) ≤ u.ticks * ((w : ℝ) * (20 * logSize u.events.length ε) ^ d)
  size : (v.events.length : ℝ) ≤
    u.events.length * ((1 + w : ℝ) * (w * (20 * logSize u.events.length ε) ^ d))
  close : Diamond (v.ideal.map - u.ideal.map) ε
  output : ∀ (x : Wire A Q) {O : Type} [Fintype O] [DecidableEq O] (f : Wire B Q → O),
    variation (expected v x f) (expected u x f) ≤ ε

theorem Simulation.approximation [Fintype I] {u : Net G J A B} {v : Net H I A B}
    {ε : ℝ} (h : Simulation u v w d (request ε)) (hp : 0 < ε) :
    Approximation u v w d ε := by
  have he : FinitePrecision.radius (request ε) ≤ ε := by
    linarith [request_bound hp, radius_pos (request ε)]
  have ht := duration_bound w d u.events_pos hp
  refine ⟨h.numbered, h.timed, h.space, ?_, ?_, h.close.mono he,
    fun x {_} [_] [_] f => (h.distribution x f).trans he⟩
  · rw [h.time, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  apply (Nat.cast_le.mpr h.size).trans
  rw [Nat.cast_mul, Script.slots, Nat.cast_add, Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_comm _ (w : ℝ), ← one_add_mul]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

def Efficient (G H : Alphabet Q) :=
  ∃ (a : G.Symbol → Bits) (b : H.Symbol → Bits) (w d : ℕ)
    (M : BitTime.Block) (p : Polynomial ℕ),
    Function.Injective (job a) ∧ Function.Injective (file b) ∧ 0 < w ∧
    ∀ {A B : Ports} {J : Type} (u : Net G J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (I : Ports) (v : Net H I A B), Approximation u v w d ε ∧
        Nonempty (TM2OutputsInTime M.bundle (job a (request ε, encode u))
          (some (file b (encode v))) (p.eval (2 * request ε + 1 + (file a (encode u)).length)))

theorem Bank.efficient [Finite G.Symbol] [Countable H.Symbol]
    (R : Bank G H w d) (hw : 0 < w) : Efficient G H := by
  let := Fintype.ofFinite G.Symbol
  obtain ⟨b, hb⟩ := labels (E := H.Symbol)
  let e := Fintype.equivFin G.Symbol
  obtain ⟨M, p, h⟩ := R.compiles e b
  refine ⟨symbol e, b, w, d, M, p, job_inj (symbol_inj _), file_inj hb, hw,
    fun u ht ε hp => ?_⟩
  obtain ⟨I, v, hv, hm⟩ := h u ht (request ε)
  refine ⟨I, v, hv.approximation hp, ?_⟩
  simpa only [job, both, pair_length, unary_length] using hm

theorem efficient [Finite G.Symbol] [Countable H.Symbol]
    (hg : Source G) (hh : Realizes H) : Efficient G H := by
  obtain ⟨_, _, hw, ⟨R⟩⟩ := build_bank hg hh
  exact R.efficient hw

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
