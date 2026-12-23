/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Bank

/-!
# The two tests of the selected word on a shared protected bank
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

open Selector Release

variable [DecidableEq J] [Fintype J] [DecidableEq (sites m r (J ⊕ B))]
    [Finite O] [DecidableEq O] [Nonempty S] [Nonempty B]
    {u : Net G J start (grid Q A)} {p : Net G J (grid Q A) B}
    {a : Net G (sites m r (J ⊕ B)) (region S r B) (region S r B)}
    {x : Q} {b : Wire A Q}

theorem StrongTests.bank
    (h : StrongTests c v P R (front (chosenRun u x b p)) (Release.leaf J B) w r)
    (ha : (tail P R r (u.thenDo p)).body = some a)
    (y : Wire (region S r start) Q) (f : Wire B Q → O) :
    ∃ (t : Chain m w r (univ : Finset (J ⊕ B))) (U : Finset (J ⊕ B)) (s : Chain m w r U),
      Trial (chosenRun (bankOut P r u B) x (Entrance.repetition S r b) (receiving P r p))
        a (repeatedRead c v r B) y f (f ∘ R.ballot r B) ((chosenRun u x b p).expected f)
        (fun E => t.coarse (slotsWire m r (J ⊕ B)) E = ∅)
        (fun E => s.coarse (slotsWire m r (J ⊕ B)) E = ∅) := by
  obtain ⟨t, U, s, ht⟩ := h.trial ha y f
  rw [Release.expected] at ht
  refine ⟨t, U, s, ?_, ?_⟩
  · intro E he X hx
    exact ht.compare _ he X ⟨hx.tp, chosen_full P r u p x b _ hx.mem⟩
  intro E he X Y hx hy
  exact ht.read _ he X Y ⟨hx.tp, chosen_full P r u p x b _ hx.mem⟩ hy

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
