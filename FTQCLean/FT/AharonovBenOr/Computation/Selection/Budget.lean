/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Panel

/-!
# Count native preparation slots separately from the whole protected circuit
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

variable [Nonempty S] [Nonempty B] [Fintype J] (P : Book G S m) (R : Reader G S m)
    (r : ℕ) (u : Net G J start (grid Q A)) (p : Net G J (grid Q A) B)
    {a : Net G (sites m r (J ⊕ B)) (region S r B) (region S r B)}

omit [Nonempty S] [Nonempty B] [Fintype J] in
theorem bank_ticks (hs : P.Schedule d k) : (bankOut P r u B).ticks = u.ticks * d ^ r := by
  rw [bankOut, Net.ticks, hs.ticks_compile, Net.ticks_index]

theorem prepare_cost (hs : P.Schedule d k)
    (hn : (u.thenDo p).events.Nodup) (ht : (u.thenDo p).Timed)
    (ha : (tail P R r (u.thenDo p)).body = some a) :
    let b := original (bankOut P r u B) (receiving P r p) a
    b.events.Nodup ∧ b.Timed ∧
    b.space ≤ (u.thenDo p).space * (max k R.body.space) ^ r ∧
    b.ticks ≤ (u.thenDo p).ticks * (d + R.body.ticks) ^ r ∧
    b.events.length ≤ Fintype.card (J ⊕ B) * m ^ r := by
  let w := u.thenDo p
  let e := Terminal.root G (Release.leaf J B)
  have he := Release.paid w hn ht
  have hc := (he.compile hs R r).once
  have hτ := (he.compile hs R r).timed
  have hV := he.compile_count hs R r
  have hS := Terminal.compile_space e (front w) hs R r
  have hT := Terminal.compile_time e (front w) hs R r
  change (e.compile P R r).body = some a at ha
  have hh : (e.compile P R r).finish (P.compile r (front w)) =
      ((P.compile r (u.index (Sum.inl : J → J ⊕ B))).thenDo
        (P.compile r (front p))).thenDo a := by
    rw [Terminal.finish, ha, prepared_pair]
  rw [hh] at hc hτ hV hS hT
  have hs' : (e.finish (front w)).space = w.space := Net.space_index _ _
  have ht' : (e.finish (front w)).ticks = w.ticks := Net.ticks_index _ _
  rw [hs'] at hS
  rw [ht'] at hT
  exact ⟨hc, hτ, hS, hT, hV⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
