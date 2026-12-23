/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Placement
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Timed
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.TargetSynthesis

/-!
# Physical compilation into arbitrary algebraic universal hardware
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

open FinitePrecision

namespace Target

variable {Q : Ports} {X : Type} [Fintype X] [DecidableEq X]
    (T : SetUp Q) (L : Layout Q X) (C : Ports)

theorem algebraic_letters (ha : AlgebraicSet T.letters) : AlgebraicSet (letters T L C) :=
  ha.placed.relabeling _

variable [Nonempty C] [Nonempty L.ports]

theorem effective_builder (h : T.Valid) (ha : AlgebraicSet T.letters)
    (e : L.ports ≃ T.arity ⊕ C) :
    ∃ B : Program.Builder (alphabet T) L (letters T L C) (layerCost T L C),
      B.Effective := by
  let : Nonempty X := ⟨origin T L⟩
  obtain ⟨B⟩ := builder T L C h e
  exact ⟨B, B.timed_algebraic (algebraic_letters T L C ha)⟩

end Target

end

end FTQCLean.AharonovBenOr.LevelReduction
