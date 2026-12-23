/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Events

/-!
# The represented symbols are available on the original device
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Recast

variable {E D : Ports} {W : Target.SetUp Q}

theorem SameSites.reverse {u : Net G J A B} {v : Net H J A B} (h : SameSites u v) :
    Available G v := by
  induction h with
  | gate j g a i o eq =>
    change G.Has (H.gate a)
    refine ⟨g, i.symm, o.symm, ?_⟩
    rw [← forward_route, ← eq, ← forward_route]
    apply LinearMap.ext
    intro M
    rw [realign_apply, Equiv.symm_symm, realign_eq]
    exact move_back o.symm _
  | seq _ _ h k | par _ _ h k => exact ⟨h, k⟩
  | ports _ _ _ h => exact h

def used (G H : Alphabet Q) : Alphabet Q where
  Symbol := {g : G.Symbol // H.Has (G.gate g)}
  input g := G.input g.val
  output g := G.output g.val
  gate g := G.gate g.val
  complete g := G.complete g.val

theorem Available.restrict {u : Net G J A B} (h : Available H u) :
    Available (used G H) u := by
  induction u with
  | gate _ g =>
    exact ⟨⟨g, h⟩, Alphabet.Represents.own (used G H) ⟨g, h⟩⟩
  | thenDo _ _ a b | both _ _ a b => exact ⟨a h.1, b h.2⟩
  | wires _ _ _ a => exact a h

theorem Available.balance {u : Net G J A B} (h : Available H u) {up : Bool}
    (hk : ∀ g, H.Has (G.gate g) →
      Net.moves up (Fintype.card (G.input g)) (Fintype.card (G.output g)) ∧
        (Fintype.card (G.input g) = Fintype.card (G.output g) → (G.gate g).map 1 = 1)) :
    u.Balance up := by
  obtain ⟨v, hv⟩ := h.restrict.realize
  rw [Net.Balance, hv.ideal]
  exact Net.balance (G := used G H) (fun g => hk g.val g.property) v

end Recast

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
