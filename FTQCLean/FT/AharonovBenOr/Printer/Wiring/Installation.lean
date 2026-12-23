/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Robust

/-!
# The execution guarantee descends to the decoded physical table
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {I J : Type}

open PhysicalClock

namespace Thirteen

attribute [local instance] prime jrjoint2321Inst1 jrjoint34one jrjoint34five
attribute [local irreducible] SignedClock.limit

open CircuitCode Turing FinitePrecision.BitTime

local notation "U" => LevelReduction.one
local notation "Sites" => positionsOf (Fin 13)
local notation "Q₁" => fieldPorts 17

variable {K W : Alphabet bit} {A B : Ports} {u : Net K J A B}
    {M : Printer K W} {C : Entrance.Budget} {L R : Processor}
    {n k r : ℕ} {D : Ports} {z : Rows W D (bundle r A) (bundle r B)} {q ε : ℝ}
    {X Y : Ports} {v : Rows W I X Y} {a : X → ℕ} {b : Y → ℕ} {p : Wiring W}

theorem Execution.installed [DecidableEq I] (h : Execution M L R C u n k r z q ε)
    (hp : Indexed z.net (orderBits r A) (orderBits r B) p)
    (l : FitsTable p.table v a b) :
    Installed M L R C u n k p v l q ε := by
  let : Nonempty bit := ⟨false⟩
  obtain ⟨i, o, f, g, hi, ho, he⟩ :=
    hp.exchange (ordered_hardware r A) (ordered_hardware r B) l
  obtain ⟨hn, ht, hc⟩ := he.billing h.cost
  have left (x : LevelReduction.Wire (bundle r A) bit) :
      hardwareWord r x = symbols l.first (move bit i x) :=
    symbols_move (ordered_hardware r A) l.first i hi x
  have right (y : LevelReduction.Wire (bundle r B) bit) :
      hardwareWord r y = symbols l.last (move bit o y) :=
    symbols_move (ordered_hardware r B) l.last o ho y
  have back (y : LevelReduction.Wire Y bit) :
      symbols l.last y = hardwareWord r ((move bit o).symm y) := by
    rw [right, Equiv.apply_symm_apply]
  refine ⟨hn, ht, he.size.2, he.clock.symm.trans hp.ticks.symm, hc, ?_, ?_, ?_⟩
  · intro x
    exact ⟨_, left (supply r x) ▸ h.start x⟩
  · refine ⟨tallyBits r B ∘ (move bit o).symm, fun y => ?_⟩
    exact (congrArg
      (fun s => R.Runs M.read (query u k) s (logicalWord (tallyBits r B ((move bit o).symm y))))
      (back y).symm).mp (h.finish _)
  intro x w hw b hb O _ _ a
  have hw' : L.Runs M.read (query u k) (logicalWord x)
      (hardwareWord r ((move bit i).symm w)) := by
    rw [left, Equiv.apply_symm_apply]
    exact hw
  have hb' (y : LevelReduction.Wire (bundle r B) bit) :
      R.Runs M.read (query u k) (hardwareWord r y) (logicalWord (b (move bit o y))) := by
    rw [right]
    exact hb _
  have good := h.accurate x _ hw' (b ∘ move bit o) hb' O a
  have res := physicalAccuracy_transport (b := a ∘ b) he (fun _ => rfl) good
  rwa [Equiv.apply_symm_apply] at res

theorem Installed.distribution [DecidableEq I] {l : FitsTable p.table v a b}
    (h : Installed M L R C u n k p v l q ε) (x : LevelReduction.Wire A bit) :
    ∃ (w : LevelReduction.Wire X bit) (g : LevelReduction.Wire Y bit → LevelReduction.Wire B bit),
      L.Runs M.read (query u k) (logicalWord x) (symbols l.first w) ∧
      (∀ y, R.Runs M.read (query u k) (symbols l.last y) (logicalWord (g y))) ∧
      physicalAccuracy v w g (Entrance.expected u x id) q ε := by
  obtain ⟨w, hw⟩ := h.start x
  obtain ⟨g, hg⟩ := h.finish
  exact ⟨w, g, hw, hg, h.accurate x w hw g hg _ id⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
