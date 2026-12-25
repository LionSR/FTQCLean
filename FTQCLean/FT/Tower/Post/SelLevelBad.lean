/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.FrameBad
import FTQCLean.FT.Tower.Post.SelLevel

/-!
# Copies of the locations of the level `k` model

The step from level `k + 1` to level `k` of the model with repeat-until-success ancillas at
every level (`Gadgets.selLevel`) simulates the innermost level of encoding. The circuits
`G.compile^[k] (G.compile X)` and `G.compile (G.compile^[k] X)` are equal, and a location of the
first is read as a location of the second through `Gadgets.innerEnc`. A location of the level `k`
model is a copy `(L, a)` of a location `L` of `X` encoded `k` times, with an attempt index at
every level; the copies are listed in the time order of their locations by `Gadgets.copyOrder`,
the order of the truncation of the bad copies (`Gadgets.selCopyBad`).

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9; Gottesman, *Surviving as a
Quantum Computer in a Classical World*, Section 14.5.2 and Procedure 14.1; Trivedi, NAT3045
(2026), Part 3, §1.3 (truncated extended rectangles).

## Main definitions

* `FTQCLean.Tower.Gadgets.innerEnc`: a location of `X` encoded `k + 1` times as a location of the
  encoding of `X` encoded `k` times.
* `FTQCLean.Tower.Gadgets.copyOrder`: the copies in time order.
-/

open Finset

noncomputable section

namespace FTQCLean.Tower

namespace Gadgets

variable (G : Gadgets) {Out : Type}

/-- **A location of `X` encoded `k + 1` times as a location of the encoding of `X` encoded `k`
times**: the two circuits `G.compile^[k] (G.compile X)` and `G.compile (G.compile^[k] X)` are
equal, and the location is read through this equality. -/
def innerEnc : (k : ℕ) → (X : Circ Out) → (G.compile^[k + 1] X).Loc →
    G.EncLoc (G.compile^[k] X)
  | 0, _, z => z
  | k + 1, X, z => innerEnc k (G.compile X) z

theorem innerEnc_injective : ∀ (k : ℕ) (X : Circ Out), Function.Injective (G.innerEnc k X)
  | 0, _ => fun _ _ h => h
  | k + 1, X => innerEnc_injective k (G.compile X)

variable (m : ℕ) (R : G.SelRules)

open Classical in
/-- **The copies in time order**: the copies of the locations of `X` encoded `k` times, in the
time order of their locations. -/
def copyOrder (k : ℕ) (X : Circ Out) : List (G.SLoc R m k X) :=
  (G.compile^[k] X).frag.order.flatMap fun L =>
    (univ.filter fun y : G.SLoc R m k X => y.val.1 = L).toList

theorem copyOrder_nodup (k : ℕ) (X : Circ Out) : (G.copyOrder m R k X).Nodup := by
  classical
  refine List.nodup_flatMap.2 ⟨fun _ _ => nodup_toList _, ?_⟩
  refine (G.compile^[k] X).frag.nodup.imp fun {L L'} hne => ?_
  refine List.disjoint_left.2 fun y hy hy' => hne ?_
  rw [mem_toList, mem_filter] at hy hy'
  exact hy.2.symm.trans hy'.2

end Gadgets

end FTQCLean.Tower
