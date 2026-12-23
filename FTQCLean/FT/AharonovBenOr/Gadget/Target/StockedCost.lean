/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.DataCost
import FTQCLean.FT.AharonovBenOr.Gadget.Target.StockedAccuracy

/-!
# A stocked thirteen-site instance

The checked subledger embeds the two detector banks and all periods
except their reserve factories. Even a draw hitting every reserve
port does not use up any of the single-fault allowances.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open NativeSource RecoveryFaultSets

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  {w : Waits I p} {A : Type} [DecidableEq A] {t : ℕ}

def omissionsStock (hp : 0 < f.degree) (c : Fin t → f.StockClock (withTurns w) ↪ A)
    (s : ReadClock I p A) (F : Finset A) : f.StockRun c s hp F where
  program := f.static hp c F fun _ =>
    ⟨fun _ _ _ => omissions, fun _ _ => omissions, f.skip _⟩
  read := readSkip s F

def nonreserve (w : Waits I p) (t : ℕ) : f.PhysicalLedger w t ↪ f.StockLedger w t where
  toFun := Sum.map (Prod.map id Sum.inl) id
  inj' := by
    rintro (⟨u, v⟩ | b) (⟨u', v'⟩ | b') h <;> simp_all

open scoped Classical in
theorem checked_in_image (l : Tests I t) (a : f.StockLedger (withTurns w) t)
    (ha : a ∈ f.checks (f.tested (f.stockClock (withTurns w) t))
      (f.stockRead (withTurns w) t) l) : a ∈ Set.range (f.nonreserve (withTurns w) t) := by
  rcases l with ((u | (_ | _)) | ⟨u, j, b, i⟩)
  · rw [checks] at ha
    obtain ⟨v, _, rfl⟩ := mem_map.mp ha
    exact ⟨.inl (u, v), rfl⟩
  · rw [checks] at ha
    obtain ⟨v, _, rfl⟩ := mem_map.mp ha
    exact ⟨.inr (.inl v), rfl⟩
  · rw [checks] at ha
    obtain ⟨v, _, rfl⟩ := mem_map.mp ha
    exact ⟨.inr (.inr v), rfl⟩
  · rw [checks] at ha
    split at ha
    · exact (notMem_empty _ ha).elim
    obtain ⟨v, _, rfl⟩ := mem_map.mp ha
    exact ⟨.inl (u, .inl (j, ⟨b, i, v⟩)), rfl⟩

namespace Thirteen

attribute [local instance] prime

abbrev Stocked (t : ℕ) := frame.StockLedger (withTurns waits) t

open scoped Classical in
def stocked (t : ℕ) (F : Finset (Stocked t)) :
    frame.StockRun (frame.stockClock (withTurns waits) t)
      (frame.stockRead (withTurns waits) t) positive F :=
  frame.omissionsStock positive _ _ F

theorem stocked_count (t : ℕ) :
    Fintype.card (Stocked t) = Fintype.card (Occurrences t) +
      t * (52 + 4 * Fintype.card (Port (Fin 13) 17)) := by
  rw [frame.stock_card, live_count, Nat.mul_add, add_assoc]

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
