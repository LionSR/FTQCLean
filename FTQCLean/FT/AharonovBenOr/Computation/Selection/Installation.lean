/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Expense
import FTQCLean.FT.AharonovBenOr.Computation.Supply.Registers

/-!
# One calibration for all programs, words and requested precisions
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

open Selector Target

structure Installation (W : SetUp Q) (S : Ports) (H : Alphabet Q) where
  code : NativeCompiler W S 1
  width : ℕ
  accuracy : ℕ
  device : JointBackend (menu (alphabet W).clocked W.blank) H accuracy

def Installation.Ready [Nonempty S] (Z : Installation W S H)
    (h : Definition20 (alphabet W) W S q ℓ) :=
  StrongCompiler Z.code h Z.width ∧
  SignedClock.limit Z.accuracy ≤ tolerance Q (maxPorts W) (strength Z.code.slots Z.width)

theorem installation (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) {T : SetUp Q} (hw : T.Valid) :
    let _ := h.sites
    ∃ Z : Installation W S (alphabet T), Z.Ready h := by
  let _ := h.sites
  obtain ⟨Y, w, hy⟩ := strong_compiler h hf hq
  obtain ⟨n, hn⟩ := small_limit
    (tolerance_pos Q (maxPorts W) (strength_pos Y.slots w))
  obtain ⟨B⟩ := JointBackend.exists_of_valid hw (menu_bound W.blank
    (clocked_arity h.universal)) n
  exact ⟨⟨Y, w, n, B⟩, hy, hn⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
