/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.Observable
import FTQCLean.FT.AharonovBenOr.Computation.Input.Visible

/-!
# The observed distribution with an external input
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

local instance emptyLoaderProbability : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

open SupportedChannel

variable [Nonempty Q] [Nonempty S] [Nonempty A] {u : Net G J A B} {a : J → Labels m r}
    {D : Companion G} {o : B → C} {w : Net G J A C}
    {K : Device Q (region S r A) (region S r B)}

theorem Corrects.loaded_output [DecidableEq O] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : radius ≤ q) (hp : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (hw : w.Simple) (hs : Shadow D id o u w)
    (ha : ∀ j, Labels.Sparse k (a j)) (ht : K.IsTP)
    (hh : Lifted P L r e w o a K) (f : Wire B Q → O)
    (T : Device Q (region S r A) (region S r B))
    {g : Wire (region S r B) Q → O}
    (hT : ∀ z, T.adjoint.map (test g z) =
      K.adjoint.map ((repeatedRead c v r B).adjoint.map (test f z))) (x : Wire A Q) :
    born g (T.map (density (repetition S r x))) = expected u x f := by
  rw [expected, density, density, ← KrausFamily.map_comp, ← KrausFamily.map_comp]
  funext z
  rw [born, born, trace_dual, trace_dual, pull_comp, pull_comp, hT,
    hc.loaded_visible hr hk hp hl hw hs ha ht hh x]

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
