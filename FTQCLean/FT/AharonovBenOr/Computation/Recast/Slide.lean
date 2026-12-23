/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Clock
import FTQCLean.FT.AharonovBenOr.Computation.Interface.Deployment

/-!
# A change in occupied slot numbering preserves all joint noise choices
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Recast

variable {E D : Ports} {W : Target.SetUp Q}

open Seam

theorem slide [Nonempty Q] {u : Rows G (Fin m) A B} {v : Rows G (Fin n) A B}
    {w : Net G (Fin n) A B} (e : Fin n ≃ Fin m)
    (h : Reorders (w.index e) u.net) (k : Reorders w v.net) (hn : w.events.Nodup)
    (a : Fin m → Bool) (b : Fin n → Bool) (hab : ∀ j, a (e j) = b j)
    (L : Transfer Q A B) : Permitted u a L ↔ Permitted v b L := by
  have hs := reorder_names h Fin.val
  rw [Net.index_twice] at hs
  have hs' := reorder_names k (Fin.val ∘ e)
  let p := fun i : ℕ => if hi : i < m then a ⟨i, hi⟩ else false
  refine cuts hs hs' ?_ p a b ?_ ?_ L
  · rw [Net.events_index]
    exact hn.map (Fin.val_injective.comp e.injective)
  · intro j
    simp [p]
  intro j
  simp [p, hab]

end Recast

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
