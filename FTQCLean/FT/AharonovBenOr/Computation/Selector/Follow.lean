/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Projection
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Input

/-!
# The same circuit for every input and an arbitrary following quantum computation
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

variable (z : Relay x t) [DecidableEq J] [Fintype J] [Nonempty S]
    (u : Net G J C (grid Q S)) (hg : G.Bounded w) (hu : u.events.Nodup)
    {F : Finset (Names z S J)} {h : Names z S J → Bool}

def continueOn (z : Relay x t) (S : Ports) (v : Net G J A B) :=
  (embed x v).index (left z S J)

def chosenRun (x : Q) (b : Wire S Q) (v : Net G J (grid Q S) B) := (selected x b u).thenDo v

def run (v : Net G J (grid Q S) B) := (board z S J u).thenDo (continueOn z S v)

omit [Nonempty S] in
theorem follow (hd : Hits F h) (v : Net G J A B) :
    (continueOn z S v).full ((menu G x).intact _) h ≤
      v.full (G.intact J) (fun j => decide (j ∈ project z u hg hu F)) := by
  rw [continueOn, Net.full_index (embed x v) (left z S J) h (h ∘ left z S J)
    (fun _ _ => rfl), embed_full]
  exact Net.full_widen (fun i hi => Bool.eq_false_iff.mpr fun hj =>
    of_decide_eq_false hi (project_self z u hg hu F i (hd _ hj))) (fun _ _ _ => rfl) _

theorem run_full (b : Wire S Q) (hd : Hits F h) (v : Net G J (grid Q S) B) :
    (run z u v).full ((menu G x).intact _) h ≤
      ((chosenRun (x := x) u b v).full (G.intact J)
        (fun j => decide (j ∈ project z u hg hu F))).comap
        (cascade (atWords C (z.coding S b) (z.coding S b))) := by
  apply paired_le
  intro L hl R hr
  have hl' : (atWords C (z.coding S b) (z.coding S b)).comp L ∈
      (selected x b u).full (G.intact J) (fun j => decide (j ∈ project z u hg hu F)) :=
    project_full z u hg hu b hd hl
  exact Net.full_seq hl' (follow z u hg hu hd v hr)

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
