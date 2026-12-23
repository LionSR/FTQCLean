/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Response.Intertwining
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.PadSupport

/-!
# Moving the pulled-back test past a fault at a single physical site
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {α : A → Bool} {β : B → Bool} {U : Space Q B A}
    {V : Space (words S Q) B A} {c : Code Q S}
    {W : Space Q (grid B S) (grid A S)}
    {P : Book G S m} {R : Reader G S m}

variable {D : Act Q B B} {v : Script H S S}

theorem row_write {L : grid B S → Mat Q Q} (hl : SingleSite L)
    {T : B → Mat (words S Q) Q} (ht : Allows (cut c k).write β T) :
    Allows (cut c (k + 1)).write β (fun i => onRow L i * T i) := by
  intro i hi
  obtain ⟨⟨b, s⟩, hh⟩ := hl
  have he : LimitedSites (bank (fun j : S => L (i, j))) 1 := by
    refine ⟨{s}, le_of_eq (card_singleton _), product_support fun j hj => hh _ ?_⟩
    exact fun h => hj (mem_singleton.mpr (Prod.mk.inj h).2)
  obtain ⟨W, hw, hw'⟩ := ht i hi
  refine ⟨_, he.act hw (by omega : 1 + k ≤ k + 1), ?_⟩
  refine (congrArg (fun Z : Mat (words S Q) Q => onRow L i * Z) hw').trans ?_
  exact block_apply (bank (fun j : S => L (i, j))) W

theorem Corrects.move_single [Nonempty Q] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : k + 1 ≤ q) {M : Act Q B A} {T : B → Mat (words S Q) Q}
    (ht : Allows (cut c k).write β T) (hm : M ∈ U) (hd : CommutesOn U β D)
    {L : grid B S → Mat Q Q} (hl : SingleSite L) :
    let E := (groupedRead c v B).adjoint.map D
    E * (bank (onRow L) * (bank T * M)) = bank (onRow L) * (E * (bank T * M)) := by
  dsimp only
  rw [hc.intertwines hr (by omega : k ≤ q) ht hm hd,
    ← Matrix.mul_assoc (bank (onRow L)), ← Matrix.mul_assoc (bank (onRow L)), bank_mul]
  exact hc.intertwines hr hk (row_write hl ht) hm hd

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
