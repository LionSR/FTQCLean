/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Continuation

/-!
# Reading the continuation before any assumption on its incoming state
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Transit

open Selector PhysicalClock SupportedChannel

open Seam SignedClock

variable {c : Code Q S} {v : Script H S S} {P : Book G S m} {R : Reader G S m}
    {E : Ports}

variable [DecidableEq O] [Finite O] [DecidableEq J] [Fintype J]
    [DecidableEq (sites m r J)] [Nonempty S] [Nonempty B]
    {u : Net G J A B} {o : B ↪ J} {U : Finset J} {s : Chain m w r U}
    {d' : Net G (sites m r J) (region S r B) (region S r B)}

theorem visible (a : Adapter Q T) (hs : Visible c v P R u o s)
    (ha : ((Terminal.root G o).compile P R r).body = some d')
    {F : Finset (sites m r J)} (he : s.coarse (slotsWire m r J) F = ∅)
    (f : Wire B Q → O)
    {M : Pull T (region S r B) (region S r B)}
    (hm : M ∈ (d'.guard a).full ((G.guard a).intact _) (fun j => decide (j ∈ F)))
    (h₁ : M 1 = 1) :
    Agrees ((P.compile r u).guard a) (fun j => decide (j ∈ F))
      (fun z => M (test ((f ∘ R.ballot r B) ∘ a.output) z))
      (fun z => (a.unpack _).adjoint.map ((repeatedRead c v r B).adjoint.map (test f z))) := by
  rw [← slot_record F] at hm ⊢
  have hh := (hs _ he O f).guard a
  have hM : M ∈ LevelReduction.cross
      ((((Terminal.root G o).compile P R r).guard a).directions
        (flatten m r (marks (pull (slotsWire m r J) F)))) := by
    rw [Terminal.directions, Terminal.guard, ha]
    exact Net.full_le _ _ hm
  intro L hl z
  exact hh.pull_complete hM h₁ (Net.full_le _ _ hl) z

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
