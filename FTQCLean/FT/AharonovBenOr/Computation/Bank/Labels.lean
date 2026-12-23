/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Program

/-!
# Source names on the two sides of the physical selector
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Launch

open Selector PhysicalClock SupportedChannel

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

abbrev Labels (A : Ports) (J : Type) := (A × Unit) ⊕ ((A × Unit) ⊕ J)

variable (x : Q) [Nonempty A] (u : Net G J A B)

def first (G : Alphabet Q) (J : Type) (x : Q) (A : Ports) [Nonempty A] :
    Net (symbols G x) (Labels A J) start (grid Q A) :=
  (prepare G x A).index Sum.inl

def rest : Net (symbols G x) (Labels A J) (grid Q A) B :=
  ((measure G x A).index (Sum.inr ∘ Sum.inl)).thenDo
    ((includeNet x u).index (Sum.inr ∘ Sum.inr))

def program := (first G J x A).thenDo (rest x u)

theorem diagram [DecidableEq O] (b : Wire A Q) (f : Wire B Q → O) :
    (chosenRun (first G J x A) x b (rest x u)).expected f = Entrance.expected u b f := by
  let j := move Q (Equiv.refl start)
  let e := move Q (choice x b)
  change born f (((((includeNet x u).index (Sum.inr ∘ Sum.inr :
    J → Labels A J)).ideal.comp ((measure G x A).index
      (Sum.inr ∘ Sum.inl : A × Unit → Labels A J)).ideal).comp
        ((first G J x A).ideal.reindex j e)).map 1) = _
  rw [first, Net.ideal_index, Net.ideal_index, Net.ideal_index, includeNet_ideal,
    KrausFamily.map_comp, KrausFamily.map_comp]
  have hh := read_state G x b
  change ((measure G x A).ideal.comp ((prepare G x A).ideal.reindex j e)).map 1 = _ at hh
  rw [KrausFamily.map_comp] at hh
  rw [hh]
  rfl

end Launch

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
