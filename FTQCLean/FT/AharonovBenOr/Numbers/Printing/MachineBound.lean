/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Translation
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Parser

/-!
# Classical and physical bounds refer to the very same printed circuit
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

open Entrance

theorem job_inj {a : E → Bits} (h : Function.Injective a) : Function.Injective (job a) :=
  both_inj unary_inj (file_inj h)

def CompilesCircuits (G H : Alphabet Q) (a : G.Symbol → Bits) (b : H.Symbol → Bits)
    (w d : ℕ) :=
  ∃ (M : BitTime.Block) (p : Polynomial ℕ),
    ∀ {A B : Ports} {J : Type} (u : Net G J A B), u.Timed → ∀ k : ℕ,
      ∃ (I : Ports) (v : Net H I A B), Simulation u v w d k ∧
        Nonempty (TM2OutputsInTime M.bundle (job a (k, encode u))
          (some (file b (encode v))) (p.eval (job a (k, encode u)).length))

theorem Bank.compiles (R : Bank G H w d) (e : G.Symbol ≃ Fin n) (b : H.Symbol → Bits) :
    CompilesCircuits G H (symbol e) b w d := by
  obtain ⟨M, p, hp⟩ := (R.fast e b).budget (Bound.same _)
  refine ⟨M, p, fun u ht k => ?_⟩
  obtain ⟨I, v, hv, he⟩ := R.printed_simulation u ht k
  exact ⟨I, v, hv, by rw [← he]; exact hp (k, encode u)⟩

theorem compiler [Finite G.Symbol] (hg : Source G) (hh : Realizes H) :
    ∃ w d : ℕ, 0 < w ∧ ∀ {n : ℕ} (e : G.Symbol ≃ Fin n) (b : H.Symbol → Bits),
      CompilesCircuits G H (symbol e) b w d := by
  obtain ⟨w, d, hw, ⟨R⟩⟩ := build_bank hg hh
  exact ⟨w, d, hw, fun e b => R.compiles e b⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
