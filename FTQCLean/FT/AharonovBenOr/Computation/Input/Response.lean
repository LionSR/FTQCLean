/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.Levels
import FTQCLean.FT.AharonovBenOr.Network.Basis.Comparison

/-!
# Simple logical responses after loading the repeated data
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder

open Entrance

variable {P : Book G S m} {c : Code Q S} {v : Script H S S}
    {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

local instance emptyLoaderEffect : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

open SupportedChannel

variable [Nonempty Q] [Nonempty S] [Nonempty A] {u : Net G J A B} {a : J → Labels m r}
    {T : Pull Q (region S r A) (region S r B)}

theorem Corrects.loaded_cross (hc : Corrects c q v) (hk : radius ≤ q)
    (l : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (ha : ∀ j, Labels.Sparse k (a j))
    (ht : T ∈ LevelReduction.cross ((compile P L r e u).path (flatten m r a))) (x : Wire A Q) :
    (prepare (repetition S r x)).adjoint.map.comp (T.comp (repeatedRead c v r B).adjoint.map) ∈
      LevelReduction.cross (serial (u.path (fun _ => false)) (basis x (Clean A))) :=
  cross_enclose _ _ (fun M hm i _ => hc.loaded_sparse hk l hl r u e ha x M hm i) ht

theorem Corrects.loaded_simple (hc : Corrects c q v) (hk : radius ≤ q)
    (l : P.LocalRule (cut c radius) k) (hl : Loads L c k radius) (hu : u.Simple)
    (ha : ∀ j, Labels.Sparse k (a j))
    (ht : T ∈ LevelReduction.cross ((compile P L r e u).path (flatten m r a))) (x : Wire A Q) :
    ∃ z : ℂ, (prepare (repetition S r x)).adjoint.map.comp
      (T.comp (repeatedRead c v r B).adjoint.map) =
      z • (u.ideal.comp (prepare x)).adjoint.map := by
  refine cross_pure _ (u.ideal_tp.comp (prepare_tp _)) (Classical.arbitrary Q) ?_
    (source_thin u hu x) (hc.loaded_cross hk l hl ha ht x)
  intro i
  exact serial_mem (u.ideal_mem i.1) (own x _)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
