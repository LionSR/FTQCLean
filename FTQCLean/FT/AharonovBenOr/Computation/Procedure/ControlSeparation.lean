/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.ControlLabels
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.PolynomialInput

/-!
# An explicit test separating code recovery from the labeling assumption
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Control

variable {D : Control G} {c : Code Q S} {o a b : Q} {v : Script H S S}

theorem Acts.mismatch (hd : D.Acts c o) (ha : o ≠ a) (hb : o ≠ b) (hn : b ≠ a) :
    let e := Equiv.swap a b
    (c.reindex e).column o = c.column o ∧
    (c.reindex e).embed * (c.reindex e).embedᴴ = c.embed * c.embedᴴ ∧
    (Corrects c q v → Corrects (c.reindex e) q v) ∧
    (RecoveryRange c v → RecoveryRange (c.reindex e) v) ∧
    ¬D.Acts (c.reindex e) o := by
  intro e
  have ho : e o = o := Equiv.swap_apply_of_ne_of_ne ha hb
  refine ⟨c.same_blank e ho, c.same_projector e, fun h => h.reindex e,
    fun h => h.reindex e, ?_⟩
  intro he
  have h := hd.unique e ho he a
  rw [show e = Equiv.swap a b from rfl, Equiv.swap_apply_left] at h
  exact hn h

end Control

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
