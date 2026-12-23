/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Packed

/-!
# Transferring both comparisons through the controlled permutation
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

open Selector SignedClock RecordChronology

variable [DecidableEq J] [DecidableEq O] {a : Net G J B B} {D : Device Q B F}
    {y : Wire C Q} {f : Wire F Q → O} {g : Wire B Q → O} {ideal : O → ℝ}
    {first last : Finset J → Prop}

variable [Fintype J] [Nonempty S] {x : Q} {u : Net G J C (grid Q S)}
    {p : Net G J (grid Q S) B} {b : Wire S Q}

theorem Trial.selected (h : Trial (chosenRun u x b p) a D y f g ideal first last)
    (z : Stored.Relay x t) (hg : G.Bounded w) (hu : u.events.Nodup) :
    Trial (Selector.run z u p) (continueOn z S a) D (Sum.elim (z.coding S b) y)
      f g ideal
      (fun E => first (Selector.project z u hg hu E))
      (fun E => last (Selector.project z u hg hu E)) := by
  have hi (E : Finset (Names z S J)) : Stored.Hits E (fun j => decide (j ∈ E)) :=
    fun _ hj => of_decide_eq_true hj
  constructor
  · intro E he X hx
    have hh := h.compare _ he _ (supported z u hg hu b (hi E) p hx)
    rwa [KrausFamily.map_comp, feed_density] at hh
  intro E he X Y hx hy
  have hh := h.read _ he _ Y (supported z u hg hu b (hi E) p hx)
    ⟨hy.tp, follow z u hg hu (hi E) a hy.mem⟩
  rwa [KrausFamily.map_comp, feed_density] at hh

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
