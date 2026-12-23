/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.Clock
import FTQCLean.FT.AharonovBenOr.Computation.Run.NativeLibrary

/-!
# Finite hardware tables for repeated external inputs
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder

open Target PhysicalClock Entrance

variable {W : SetUp Q} {ε δ μ η : ℝ}

structure InputCompiler (W : SetUp Q) (S : Ports) (k : ℕ) extends NativeCompiler W S k where
  loader : Reader (alphabet W).clocked S slots

namespace InputCompiler

variable (Y : InputCompiler W S k)

def rate : ℝ := Y.toNativeCompiler.rate

theorem rate_pos : 0 < Y.rate := Y.toNativeCompiler.rate_pos

theorem rate_le : Y.rate ≤ 1 := Y.toNativeCompiler.rate_le

structure Verified (h : Definition20 (alphabet W) W S q ℓ) (radius : ℕ := k) : Prop
    extends Y.toNativeCompiler.Compatible h radius where
  loads : Loads Y.loader h.code k radius

end InputCompiler

theorem Loads.widen {L : Reader G S m} {c : Code Q S} (h : Loads L c k radius)
    (i : Fin m ↪ Fin n) : Loads (L.widen i) c k radius := by
  intro a ha
  rw [Reader.widen, Net.path_index]
  exact h _ ((tally_index i a).trans ha)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
