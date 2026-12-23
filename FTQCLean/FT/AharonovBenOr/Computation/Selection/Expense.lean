/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Report

/-!
# Resource bounds for the layout after physical gate compilation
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

variable [Nonempty S] [Nonempty A] [Nonempty B] [DecidableEq J] [Fintype J]
    [DecidableEq (sites m r (J ⊕ B))] (P : Book G S m) (R : Reader G S m)
    (u : Net G J start (grid Q A)) (p : Net G J (grid Q A) B)
    {a : Net G (sites m r (J ⊕ B)) (region S r B) (region S r B)}
    (x : Q)

def selectionCost (S : Ports) (r m d K T s W D : ℕ)
    (u : Net G J start (grid Q A)) (p : Net G J (grid Q A) B) (z : Panel H A B) :=
  let c := Fintype.card A * Fintype.card S ^ r
  let l := Stored.allowance (u.ticks * d ^ r)
  z.Fits (c * l) (Fintype.card B * Fintype.card S ^ r)
    (((u.thenDo p).space * K ^ r + c * (l + (1 + Fintype.card Q))) * W)
    (((u.thenDo p).ticks * T ^ r + 1) * D)
    ((Fintype.card (J ⊕ B) * m ^ r + c * (l + 1)) * s)

omit [DecidableEq J] in
theorem layout_cost (hs : P.Schedule d b)
    (hn : (u.thenDo p).events.Nodup) (ht : (u.thenDo p).Timed)
    (ha : (tail P R r (u.thenDo p)).body = some a)
    (Y : JointBackend (menu G x) H n)
    (q : Y.compiler.Schedule (beforeGates P u p x r a) true) :
    selectionCost S r m d (max b R.body.space) (d + R.body.ticks)
      Y.slots Y.width Y.ticks u p (layout P R u p x Y q) := by
  let _ := occupied (A := A) (S := S) r
  obtain ⟨ho, hz, hS, hT, hV⟩ := prepare_cost P R r u p hs hn ht ha
  obtain ⟨h₁, h₂⟩ := before_timed P u p x ho hz
  obtain ⟨h₃, h₄, h₅, h₆, h₇⟩ := Y.costs q h₁.once h₂
  let z := cold P r u B x
  let j := bankOut P r u B
  let l := receiving P r p
  let N := finished z j l a
  have he : j.ticks = u.ticks * d ^ r := bank_ticks P r u hs
  refine ⟨h₃, h₄, ?_, (Entrance.region_count S B r).le, ?_, ?_, ?_⟩
  · have hh : Fintype.card (side (grid z.pins (region S r A)) (region S r start)) ≤
        Fintype.card (region S r start) + Fintype.card (region S r A) *
          Stored.allowance j.ticks := board_pins z _
    refine hh.trans ?_
    rw [no_pins, zero_add, Entrance.region_count, he]
  · refine h₆.trans (Nat.mul_le_mul_right _ ((Net.packed_space N).trans_le ?_))
    have hh := finished_space (memory x j.ticks j.ticks_pos) j l a
    refine hh.trans (Nat.add_le_add hS ?_)
    rw [Entrance.region_count, he]
  · refine h₅.le.trans (Nat.mul_le_mul_right _ ((Net.packed_ticks N).trans_le ?_))
    exact (finished_time z j l a hz rfl).2.trans_le (Nat.add_le_add_right hT _)
  refine h₇.trans (Nat.mul_le_mul_right _ ((Net.packed_length N).trans_le ?_))
  have hh := finished_size (memory x j.ticks j.ticks_pos) j l a
  refine hh.trans (Nat.add_le_add hV ?_)
  rw [Entrance.region_count, he]

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
