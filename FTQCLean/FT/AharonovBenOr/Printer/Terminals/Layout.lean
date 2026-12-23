/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Terminals.Issued

/-!
# Classical runs on any renumbering of the printed physical table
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

theorem QuditIssued.installed [DecidableEq I] {X Y : Ports}
    {x : X → ℕ} {y : Y → ℕ} {v : Rows W I X Y}
    (h : QuditIssued M L R C u s k r g a l p μ ε)
    (ht : FitsTable p.table v x y) :
    QuditInstalled M L R C u s k p v ht μ ε := by
  obtain ⟨hn, hu, hg, hc, hb, i, o, hi, ho, ha⟩ := h.file.every I X Y v x y ht
  have left (b : LevelReduction.Wire (ports T r A) T) :
      pinWord (A := A) r b = symbols ht.first (move T i b) :=
    symbols_move (rawOrder T r A) ht.first i hi b
  have right (b : LevelReduction.Wire Y T) :
      symbols ht.last b = pinWord (A := B) r ((move T o).symm b) := by
    have hh := symbols_move (rawOrder T r B) ht.last o ho ((move T o).symm b)
    rw [Equiv.apply_symm_apply] at hh
    exact hh.symm
  let init (b : LevelReduction.Wire A T) := move T i (Entrance.copies Sites T Q₁ r b)
  let pick := readQudits g a r B ∘ (move T o).symm
  have hl (b : LevelReduction.Wire A T) :
      L.applies (T := T) M.read (query u k) (rawWord b) (symbols ht.first (init b)) := by
    exact (congrArg (L.applies (T := T) M.read (query u k) (rawWord b))
      (left (Entrance.copies Sites T Q₁ r b))).mp (h.start b)
  have hr (b : LevelReduction.Wire Y T) :
      R.applies (T := T) M.read (query u k) (symbols ht.last b) (rawWord (pick b)) := by
    rw [right]
    exact h.finish _
  refine ⟨hn, hu, hg, hc, hb, fun b => ⟨_, hl b⟩, ⟨pick, hr⟩, ?_⟩
  intro b t ht' f hf O _ _ j
  have hi : t = init b := symbols_inj ht.first (Processor.deterministic ht' (hl b))
  have ho : f = pick := funext fun y =>
    symbols_inj (natural_order B) (Processor.deterministic (hf y) (hr y))
  rw [hi, ho]
  exact ha b O j

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
