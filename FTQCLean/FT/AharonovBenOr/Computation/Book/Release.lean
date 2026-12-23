/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.WaitTail

/-!
# Replacing the last waits with partial traces on the same clock and ledger
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

variable {W : SetUp Q}

structure Released (u : Net (alphabet W).clocked J A B) where
  endPorts : Ports
  empty : IsEmpty endPorts
  net : Net (alphabet W).clocked J A endPorts
  events : net.events = u.events
  ticks : net.ticks = u.ticks
  space : net.space ≤ u.space
  timed : u.Timed → net.Timed
  shadow : ∀ o : endPorts → B, Shadow (counterpart W) id o net u

namespace Released

def leaf (W : SetUp Q) (j : J) : Released (Net.gate (G := (alphabet W).clocked) j none) where
  endPorts := start
  empty := ⟨fun x => Empty.elim x⟩
  net := Net.gate (G := (alphabet W).clocked) j (releaseSymbol W)
  events := rfl
  ticks := rfl
  space := by
    change max (Fintype.card one) (Fintype.card start) ≤ max (Fintype.card one) (Fintype.card one)
    decide
  timed _ := trivial
  shadow o := by
    rw [show o = emptyMap from funext fun x => Empty.elim x]
    exact Shadow.sink (R := counterpart W) j (ReleasePair.discard (W := W))

variable {u : Net (alphabet W).clocked J A B} {v : Net (alphabet W).clocked J X Y}

def before (d : Released u) (w : Net (alphabet W).clocked J X A) : Released (w.thenDo u) where
  endPorts := d.endPorts
  empty := d.empty
  net := w.thenDo d.net
  events := congrArg (w.events ++ ·) d.events
  ticks := congrArg (w.ticks + ·) d.ticks
  space := max_le_max le_rfl d.space
  timed h := ⟨h.1, d.timed h.2⟩
  shadow o := (Shadow.same _).thenDo (d.shadow o)

def routed (d : Released u) (i : X ≃ A) (o : Y ≃ B) : Released (u.wires i o) where
  endPorts := d.endPorts
  empty := d.empty
  net := d.net.wires i (Equiv.refl d.endPorts)
  events := d.events
  ticks := d.ticks
  space := d.space
  timed := d.timed
  shadow f := (d.shadow (o ∘ f)).wires i (Equiv.refl d.endPorts) i o (fun _ => rfl) (fun _ => rfl)

end Released

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
