/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Panel

/-!
# Space, time, gate, and pin counts through both register conversions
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

variable (g : Adapter Q (words E T)) (a : Adapter T (words X Q)) {Y : Alphabet T}

open Release

variable [DecidableEq J] [Fintype J] [DecidableEq (sites m r (J ⊕ grid B X))]
    [Nonempty S] [Nonempty A] [Nonempty B] [Nonempty X]
    (P : Book G S m) (R : Reader G S m)
    (u : Net G J start (grid Q (grid A X))) (p : Net G J (grid Q (grid A X)) (grid B X))
    {d' : Net G (sites m r (J ⊕ grid B X)) (region S r (grid B X)) (region S r (grid B X))}
    (x : Q)

def charges (S E : Ports) (r m d K T s W D : ℕ)
    (u : Net G J start (grid Q (grid A X))) (p : Net G J (grid Q (grid A X)) (grid B X))
    (z : Seam.Panel Y A B) :=
  let c := Fintype.card (grid A X) * Fintype.card S ^ r
  let l := Stored.allowance (u.ticks * d ^ r)
  z.Fits (c * l * Fintype.card E)
    (Fintype.card (grid B X) * Fintype.card S ^ r * Fintype.card E)
    (((u.thenDo p).space * K ^ r + c * (l + (1 + Fintype.card Q))) * (Fintype.card E * W))
    (((u.thenDo p).ticks * T ^ r + 1) * D)
    ((Fintype.card (J ⊕ grid B X) * m ^ r + c * (l + 1)) * s)

omit [DecidableEq J] in
theorem panel_cost (hs : P.Schedule d b)
    (hn : (u.thenDo p).events.Nodup) (ht : (u.thenDo p).Timed)
    (ha : (tail P R r (u.thenDo p)).body = some d')
    (Z : JointBackend (InputMap.alphabet (g.gates (menu G x))) Y n)
    (q : Z.compiler.Schedule (schedule g a P u p x r d') true) :
    charges S E r m d (max b R.body.space) (d + R.body.ticks)
      Z.slots Z.width Z.ticks u p (panel g a P R u p x Z q) := by
  let _ := occupied (A := grid A X) (S := S) r
  obtain ⟨ho, hz, hS, hT, hV⟩ := prepare_cost P R r u p hs hn ht ha
  obtain ⟨h₁, h₂⟩ := occupied_rows g a P u p x ho hz
  obtain ⟨h₃, h₄, h₅, h₆, h₇⟩ := Z.costs q h₁.once h₂
  let z := cold P r u (grid B X) x
  let j := bankOut P r u (grid B X)
  let l := receiving P r p
  let N := finished z j l d'
  obtain ⟨hW, hD, hN⟩ := install_sizes g a N (fromPin S _ r z)
  have he : j.ticks = u.ticks * d ^ r := bank_ticks P r u hs
  refine ⟨h₃, h₄, ?_, ?_, ?_, ?_, ?_⟩
  · have hh : Fintype.card (side (grid z.pins (region S r (grid A X))) (region S r start)) ≤
        Fintype.card (region S r start) + Fintype.card (region S r (grid A X)) *
          Stored.allowance j.ticks := board_pins z _
    refine (grid_card _ E).trans_le (Nat.mul_le_mul_right _ (hh.trans ?_))
    rw [no_pins, zero_add, Entrance.region_count, he]
  · exact (grid_card _ E).trans_le (Nat.mul_le_mul_right _
      (Entrance.region_count S (grid B X) r).le)
  · refine h₆.trans ((congrArg (· * Z.width) hW).trans_le ?_)
    rw [Nat.mul_assoc]
    have hh := finished_space (memory x j.ticks j.ticks_pos) j l d'
    refine Nat.mul_le_mul_right _ (hh.trans (Nat.add_le_add hS ?_))
    rw [Entrance.region_count, he]
  · refine h₅.le.trans (Nat.mul_le_mul_right _ (hD.trans_le ?_))
    exact (finished_time z j l d' hz rfl).2.trans_le (Nat.add_le_add_right hT _)
  refine h₇.trans (Nat.mul_le_mul_right _ (hN.trans_le ?_))
  have hh := finished_size (memory x j.ticks j.ticks_pos) j l d'
  refine hh.trans (Nat.add_le_add hV ?_)
  rw [Entrance.region_count, he]

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
