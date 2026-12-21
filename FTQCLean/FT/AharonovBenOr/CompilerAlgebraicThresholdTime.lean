/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerAlgebraicThreshold

/-!
# Classical running time up to the input of recursive protection
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets
open Turing CircuitCode

variable {I J : Type}

open PhysicalClock

namespace Thirteen

attribute [local instance] prime
attribute [local instance] algSites

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

open FinitePrecision.BitTime

variable {K : Alphabet (fieldPorts 17)}

theorem printed_threshold [Finite K.Symbol] (hk : Source K) :
    0 < sourceRate ∧ 0 < sourceLimit ∧
    ∃ (a : K.Symbol → Bits) (b : (polynomialAlphabet 17).Symbol → Bits) (w d : ℕ)
      (M : FinitePrecision.BitTime.Block) (p : Polynomial ℕ),
      Function.Injective (job a) ∧ Function.Injective (file b) ∧ 0 < w ∧
      ∀ {J : Type} {A B : Ports} [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (I : Ports) (v : Net G₁ I A B) (r : ℕ),
        Entrance.Simulation sourceBook sourceLoader sourceDecoder u v w d frame.machineTime
          synchronized.capacity r sourceRate sourceLimit ε ∧
        let k := localBits u.events.length (min ε 1)
        (k : ℝ) ≤ 14 * Entrance.logSize u.events.length ε ∧
        Nonempty (TM2OutputsInTime M.bundle (job a (k, encode u))
          (some (file b (encode v))) (p.eval (2 * k + 1 + (file a (encode u)).length))) := by
  let := Fintype.ofFinite K.Symbol
  let e := Fintype.equivFin K.Symbol
  let f := Fintype.equivFin (polynomialAlphabet 17).Symbol
  obtain ⟨w, d, hw, ⟨R⟩⟩ := build_bank hk realizes_field
  obtain ⟨M, p, h⟩ := (R.run_fast e (symbol f)).budget (FinitePrecision.BitTime.Bound.same _)
  refine ⟨sourceRate_pos, sourceLimit_pos, symbol e, symbol f, work w d, d, M, p,
    job_inj (symbol_inj e), file_inj (symbol_inj f), hw.trans_le (work_le _ _), ?_⟩
  intro J A B _ _ u ht ε hp
  obtain ⟨I, v, r, he, hv⟩ := protect_printed R u ht hp
  refine ⟨I, v, r, hv, bits_bound u.events_pos hp, ?_⟩
  have hm := h (localBits u.events.length (min ε 1), encode u)
  rw [he] at hm
  simpa only [FinitePrecision.BitTime.length, job, both, pair_length, unary_length] using hm

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
