/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.LabelChange

/-!
# The same recovery channel corrects and resets the relabeled code
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {c : Code Q S} {v : Script G S S}

theorem Corrects.reindex (hc : Corrects c q v) (e : Equiv.Perm Q) :
    Corrects (c.reindex e) q v := by
  intro s hs N hn hl i j
  have he := c.reindex_word e (Matrix.single (Code.names e i) (Code.names e j) 1)
  rw [Matrix.submatrix_single_equiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at he
  dsimp only
  rw [he]
  exact hc s hs N hn hl _ _

theorem Word.reindex {M : Act Q S S} (h : Word c M) (e : Equiv.Perm Q) :
    Word (c.reindex e) M := by
  obtain ⟨ρ, hp, ht, he⟩ := h
  refine ⟨_, hp.submatrix (Code.names e), ?_, he.trans (c.reindex_word e ρ).symm⟩
  rw [← ht]
  exact Equiv.sum_comp (Code.names e) (fun i => ρ i i)

theorem RecoveryRange.reindex (hr : RecoveryRange c v) (e : Equiv.Perm Q) :
    RecoveryRange (c.reindex e) v :=
  fun ρ hp ht => (hr ρ hp ht).reindex e

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
