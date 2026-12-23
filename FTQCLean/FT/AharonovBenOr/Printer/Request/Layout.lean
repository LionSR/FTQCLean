/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Request.Issued

/-!
# Every realized layout agrees with the uncompressed source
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

variable [DecidableEq I] {X Y : Ports} {x : X → ℕ} {y : Y → ℕ} {v : Rows W I X Y}

/-- The two terminal maps are fixed by the programs on every
physical string. The allowed running time depends only on locations
and precision. The comparison and costs refer to the original net. -/
theorem Delivery.install (h : Delivery M L R C u s k n l p μ ε)
    (ht : FitsTable p.table v x y) :
    let q := query (compact u) k
    v.net.events.Nodup ∧ v.net.Timed ∧ C.Holds u v.net s ε ∧
    v.net.ticks = p.ticks ∧ v.net.events.length = p.size ∧
    (∀ z : LevelReduction.Wire A T, ∃! t : LevelReduction.Wire X T,
      RunsIn (T := T) L M.read q (rawWord z) (symbols ht.first t) n) ∧
    (∀ b : LevelReduction.Wire Y T, ∃! t : LevelReduction.Wire B T,
      RunsIn (T := T) R M.read q (symbols ht.last b) (rawWord t) n) ∧
    ∀ (z : LevelReduction.Wire A T) (t : LevelReduction.Wire X T),
    RunsIn (T := T) L M.read q (rawWord z) (symbols ht.first t) n →
    ∀ f : LevelReduction.Wire Y T → LevelReduction.Wire B T,
    (∀ b, RunsIn (T := T) R M.read q (symbols ht.last b) (rawWord (f b)) n) →
    ∀ (O : Type) [Fintype O] [DecidableEq O] (j : LevelReduction.Wire B T → O),
      physicalAccuracy v t (j ∘ f) (Entrance.expected u z j) μ ε := by
  obtain ⟨_, _, _, hv⟩ := h.issued
  have h' := hv.installed ht
  have hc : C.Holds u v.net s ε := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [(compact_cost u).1] using h'.cost.space
    · simpa only [(compact_cost u).1, (compact_cost u).2.1] using h'.cost.time
    simpa only [(compact_cost u).1] using h'.cost.size
  have hs := h.total
  dsimp only [Concise.spent] at hs
  have hl : L.cost.eval (input M.read (query (compact u) k)).length ≤ n := by omega
  have hr : R.cost.eval (input M.read (query (compact u) k)).length ≤ n := by omega
  choose i hi using h'.start
  obtain ⟨o, ho⟩ := h'.finish
  have li (z) := enlarge (hi z) hl
  have ro (b) := enlarge (ho b) hr
  refine ⟨h'.once, h'.timed, hc, h'.ticks, h'.gates, ?_, ?_, ?_⟩
  · exact fun z => ⟨i z, li z, fun _ hw => symbols_inj ht.first (runs_unique hw (li z))⟩
  · exact fun b =>
      ⟨o b, ro b, fun _ hw => symbols_inj (natural_order B) (runs_unique hw (ro b))⟩
  intro z t ht' f hf O _ _ j
  have ei : t = i z := symbols_inj ht.first (runs_unique ht' (li z))
  have eo : f = o := funext fun b => symbols_inj (natural_order B) (runs_unique (hf b) (ro b))
  rw [ei, eo]
  simpa only [Entrance.expected, compact_ideal] using h'.accurate z _ (hi z) o ho O j

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
