/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Run.SourceBudget
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.PhysicalReader

/-!
# Finite replacement book, timing and physical reader made from the supplied code
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

open Target PhysicalClock

variable {W : SetUp Q} {ε : ℝ}

structure NativeCompiler (W : SetUp Q) (S : Ports) (k : ℕ) where
  slots : ℕ
  period : ℕ
  width : ℕ
  book : Book (alphabet W).clocked S slots
  reader : Reader (alphabet W).clocked S slots
  goodSlots : 1 ≤ slots
  goodPeriod : 1 ≤ period
  goodWidth : 1 ≤ width
  schedule : book.Schedule period width

namespace NativeCompiler

variable (D : NativeCompiler W S k)

def budget : Entrance.Budget :=
  nativeBudget W (max D.width D.reader.body.space) (D.period + D.reader.body.ticks) D.slots

def rate : ℝ := min (cap D.slots k) (SignedClock.limit D.slots)

theorem rate_pos : 0 < D.rate := lt_min (cap_pos _ _) (SignedClock.limit_pos _)

theorem rate_le : D.rate ≤ 1 := (min_le_left _ _).trans (cap_le_one _ _)

structure Compatible (h : Definition20 (alphabet W) W S q ℓ) (radius : ℕ := k) : Prop where
  localRule : D.book.LocalRule (cut h.code radius) k
  readerRule : Consistent D.reader h.code k radius
  alignment : D.book.Aligned (counterpart W)

end NativeCompiler

variable {c : Code Q S}

theorem Prepared.time_pos (L : Prepared W c k ρ) : 1 ≤ L.time :=
  (L.ticks none) ▸ (L.script none).ticks_pos

theorem Prepared.width_pos [Nonempty S] (L : Prepared W c k ρ) : 1 ≤ L.width := by
  have he : Nonempty (grid one S).Carrier := ⟨((), Classical.arbitrary S)⟩
  have hp : 1 ≤ Fintype.card (grid one S) := Fintype.card_pos_iff.mpr he
  exact hp.trans ((L.script none).output_space.trans (L.space none))

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
