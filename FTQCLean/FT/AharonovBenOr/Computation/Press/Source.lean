/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Upgrade

/-!
# Polynomial descriptions for the actual preparation and sampling channels
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Program FinitePrecision

theorem readable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (g : X → Y) : PolyKraus (SupportedChannel.compute g).channel := by
  intro i x y
  change X at i
  change PolyNumber (Matrix.single (g i) i (1 : ℂ) x y)
  rw [Matrix.single_apply]
  split
  · exact PolyNumber.one
  exact PolyNumber.zero

theorem writable (x : Q) (hg : PolySource G) : PolySource (Launch.symbols G x) := by
  let _ : Nonempty Q := ⟨x⟩
  have hq : 0 < Fintype.card Q := Fintype.card_pos
  rintro (g | (_ | _))
  · exact hg g
  · exact ⟨lt_max_of_lt_right hq, readable (Launch.initial Q)⟩
  exact ⟨lt_max_of_lt_left hq, readable (Launch.sample x)⟩

theorem synthesis [Finite G.Symbol] (hg : PolySource G)
    (hw : W.Valid) (hp : PolySet W.letters) :
    ∃ w d, 0 < w ∧ Nonempty (Bank (Launch.symbols G W.blank)
      (Target.alphabet W).clocked w d) := by
  let _ := finite_symbols G W.blank
  exact library (writable W.blank hg) hw hp

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
