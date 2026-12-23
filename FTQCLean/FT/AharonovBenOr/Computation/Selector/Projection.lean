/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Partition
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Producers

/-!
# Projecting arbitrary marked replacements through the real selection circuit
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

variable (z : Relay x t) [DecidableEq J] [Fintype J] (u : Net G J C (grid Q S))
    (hg : G.Bounded w) (hu : u.events.Nodup)

def project (hg : G.Bounded w) (hu : u.events.Nodup) (F : Finset (Names z S J)) :=
  (graph u hg hu).mark ((partition z S J).flags F)

theorem project_self (F : Finset (Names z S J)) (j : J) (hj : Sum.inl j ∈ F) :
    j ∈ project z u hg hu F :=
  self_reached u hg hu _ j ((ordinary_flag z S J F j).mpr hj)

theorem project_output (F : Finset (Names z S J)) (i : grid Q S) :
    u.struck (fun j => decide (j ∈ project z u hg hu F)) i = false →
      alarm z S J F i.2 = false := by
  rw [producer_flag]
  intro hi
  exact Bool.eq_false_iff.mpr fun ha => of_decide_eq_false hi
    (last_reached u hg hu _ i ((control_flag z S J F i.2).mpr ha))

theorem project_full [Nonempty S] (b : Wire S Q) {F : Finset (Names z S J)}
    {h : Names z S J → Bool} (hd : Hits F h) :
    (board z S J u).full ((menu G x).intact _) h ≤
      ((selected x b u).full (G.intact J) (fun j => decide (j ∈ project z u hg hu F))).comap
        (cascade (atWords C (z.coding S b) (z.coding S b))) :=
  board_full z S J hd b u _
    (fun j hj he => of_decide_eq_false hj (project_self z u hg hu F j he))
    (project_output z u hg hu F)

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
