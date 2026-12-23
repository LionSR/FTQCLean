/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Observe

/-!
# Independent comparison and readout tests on the same fault ledger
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

open Release

variable [DecidableEq J] [Fintype J] [DecidableEq (sites m r (J ⊕ B))]
    [Finite O] [DecidableEq O] [Nonempty S] [Nonempty B]
    {u : Net G J start (grid Q A)} {p : Net G J (grid Q A) B}
    {d' : Net G (sites m r (J ⊕ B)) (region S r B) (region S r B)}
    {x : Q} {b : Wire A Q}

variable [Fintype (sites m r (J ⊕ B))] [Nonempty (region S r A).Carrier]

theorem probe (a : Adapter Q T)
    (h : StrongTests c v P R (front (chosenRun u x b p)) (Release.leaf J B) w r)
    (hp : StrongTests c v P R (front p) (Release.leaf J B) w r)
    (ha : (tail P R r (u.thenDo p)).body = some d')
    (z : Stored.Relay x t) (hg : G.Bounded k) (hu : (bankOut P r u B).events.Nodup)
    (y : Wire (region S r start) Q) (f : Wire B Q → O) :
    ∃ (l : Chain m w r (univ : Finset (J ⊕ B))) (U : Finset (J ⊕ B)) (s : Chain m w r U),
      Probe a (Selector.run z (bankOut P r u B) (receiving P r p))
        (continueOn z (region S r A) d') (repeatedRead c v r B)
        (b ∘ fromPin S A r z) f (f ∘ R.ballot r B) ((chosenRun u x b p).expected f)
        (fun E => l.coarse (slotsWire m r (J ⊕ B))
          (Selector.project z (bankOut P r u B) hg hu E) = ∅)
        (fun E => s.coarse (slotsWire m r (J ⊕ B))
          (Selector.project z (bankOut P r u B) hg hu E) = ∅) := by
  obtain ⟨l, _, _, hl, _⟩ := h
  obtain ⟨_, U, s, _, hs⟩ := hp
  rw [← atPins S r z b y]
  refine ⟨l, U, s, ?_, ?_⟩
  · intro E he L hm h₁ i
    have hh := run_full z (bankOut P r u B) hg hu (Entrance.repetition S r b)
      (F := E) (h := fun j => decide (j ∈ E))
      (fun _ hj => of_decide_eq_true hj) (receiving P r p) hm
    rw [← Release.expected]
    exact closed hl he y f (chosen_full P r u p x b _ hh) h₁ i
  intro E he L hL M hM h₁
  have hm := guarded_follow z (bankOut P r u B) hg hu E a d' hM
  have hh := (visible a hs ha he f hm h₁).rewired (Seam.columns Q S r A)
  refine Agrees.prefixed (u := (continueOn z (region S r A) (receiving P r p)).guard a)
    (U := fun j => M (test ((f ∘ R.ballot r B) ∘ a.output) j))
    (V := fun j => (a.unpack _).adjoint.map ((repeatedRead c v r B).adjoint.map (test f j)))
    ?_ ((board z (region S r A) _ (bankOut P r u B)).guard a) _ hL
  exact fun _ hk => hh _ (guarded_follow z (bankOut P r u B) hg hu E a (receiving P r p) hk)

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
