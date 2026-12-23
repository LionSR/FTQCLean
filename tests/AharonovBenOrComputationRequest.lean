/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Printer.RequestCode
import FTQCLean.FT.AharonovBenOr.Printer.Request.Native
import FTQCLean.FT.AharonovBenOr.Printer.Request.Universal

/-!
# The wire-only padding control and the complete printed volume bound
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

variable {I J O : Type} {A B : Ports} {r : ℕ} {ε μ : ℝ}

namespace Thirteen

attribute [local instance] prime
attribute [local instance] rawSites

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single

open Turing CircuitCode PhysicalClock FinitePrecision.BitTime

variable {T : Ports} {K W : Alphabet T} {w d k : ℕ}
variable {M : Printer K W} {C : Entrance.Budget} {u : Net K J A B}
    {a : Adapter T (words T Q₁)} {g : Adapter Q₁ (words Q₁ T)}
    {s : ℕ} {l : List (Token W.Symbol)} {p : CircuitCode.Wiring W}
    {L R : Processor}

open CircuitCode.Concise

variable {n : ℕ}

private def inflate (u : Net K J A B) : ℕ → Net K J A B
  | 0 => u
  | m + 1 => (inflate u m).wires (.refl _) (.refl _)

-- No bound expressed just in the location count can hold for all
-- syntactic presentations of this circuit in the old encoding.
example (m : ℕ) (u : Net K J A B) (a : K.Symbol → Bits) :
    ∃ z : Net K J A B, z.events = u.events ∧ graph z = graph u ∧
      m ≤ (file a (encode z)).length ∧
      (encode (compact z)).length + 2 = 4 * u.events.length := by
  have he (t : ℕ) : (inflate u t).events = u.events ∧ graph (inflate u t) = graph u ∧
      t ≤ (encode (inflate u t)).length := by
    induction t with
    | zero => exact ⟨rfl, rfl, Nat.zero_le _⟩
    | succ t ih =>
      refine ⟨ih.1, ih.2.1, ?_⟩
      rw [inflate, encode, List.length_append, List.length_singleton]
      exact Nat.succ_le_succ ih.2.2
  obtain ⟨hv, hg, ht⟩ := he m
  refine ⟨_, hv, hg, ht.trans (count_le _ _), ?_⟩
  rw [compact, packed_length, hv]

-- The terminal guarantee still rules out conflicting physical
-- words when an installer provides a longer time allowance.
example (h : Delivery M L R C u s k n l p μ ε)
    [DecidableEq I] {X Y : Ports} {x : X → ℕ} {y : Y → ℕ} {v : Rows W I X Y}
    (ht : FitsTable p.table v x y) (z : LevelReduction.Wire A T)
    (b : LevelReduction.Wire X T) (j : ℕ)
    (hb : RunsIn (T := T) L M.read (query (compact u) k) (rawWord z) (symbols ht.first b) j) :
    RunsIn (T := T) L M.read (query (compact u) k) (rawWord z) (symbols ht.first b) n := by
  obtain ⟨t, h₁, _⟩ := (h.install ht).2.2.2.2.2.1 z
  have he := runs_unique hb h₁
  rw [he]
  exact h₁

example : ∃ q : ℝ, 0 < q ∧
    CompilesMeasured (PrimeGates.printed 17) (PrimeGates.printed 17) q := by
  obtain ⟨q, hq, h, _⟩ := theorem14_prime_programs (p := 17) (by decide)
  exact ⟨q, hq, h⟩

example : ∃ q : ℝ, 0 < q ∧ CompilesMeasured CSSGates.alphabet CSSGates.alphabet q := by
  obtain ⟨q, hq, h, _⟩ := theorem14_css_programs
  exact ⟨q, hq, h⟩

#check compact_graph
#check compact_run
#check running_time
#check Delivery.printed
#check Delivery.resources
#check Delivery.install
#check theorem14_volume
#check theorem12_13_executable
#check theorem12_13_programs

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
