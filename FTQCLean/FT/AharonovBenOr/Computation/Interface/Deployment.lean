/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Interface.Cost
import FTQCLean.FT.AharonovBenOr.Printer.File.Implementation

/-!
# Run the protected open channel on a calibrated alphabet
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

open Entrance

variable {P : Book G S m} {c : Coding Q S} {D : Companion G}
    {ε : ℝ} {a p : ℕ} {u : Net K J A B} {Z : Alphabet T}

theorem reorder_names {u v : Net G J A B} (h : Reorders u v) (f : J → I) :
    Reorders (u.index f) (v.index f) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ a b => exact a.trans b
  | seq _ _ a b => exact a.seq b
  | par _ _ a b => exact a.par b
  | ports _ i o a => exact a.ports i o
  | assoc => exact .assoc _ _ _
  | spread => exact .spread _ _ _ _
  | swap u v w z h k =>
    exact .swap (u.index f) (v.index f) (w.index f) (z.index f)
      (by rw [Net.ticks_index, Net.ticks_index, h])
      (by rw [Net.ticks_index, Net.ticks_index, k])

theorem deploy_open [Fintype I] {y : Net G I A B}
    (h : P.LocalRule c.cut 1) (hp : P.Aligned D) (hy : Completed D y)
    (ht : (P.compile r y).Timed) (hn : (P.compile r y).events.Nodup)
    (g : Adapter Q (words X T))
    (Y : JointBackend (g.gates G) Z (accuracyIndex m 1)) :
    ∃ (L : Ports) (z : Rows Z L (grid (region S r A) X) (grid (region S r B) X)),
      (∃ i : sites m r I × Fin Y.slots → L,
        Reorders ((Y.compiler.expand (g.expand (P.compile r y))).index i) z.net) ∧
      z.net.space ≤ (P.compile r y).space * (Fintype.card X * Y.width) ∧
      z.net.ticks = (P.compile r y).ticks * Y.ticks ∧
      z.net.events.length ≤ (P.compile r y).events.length * Y.slots ∧
      Implemented ((injectDigits g _).comp (c.load r A))
        ((c.unpack r B).comp (readDigits g _)) z y Y.threshold
        (2 * amount m 1 r (Fintype.card I)) := by
  classical
  let b := g.expand (P.compile r y)
  have ht' : b.Timed := (g.timed _).mpr ht
  have hn' : b.events.Nodup := by rwa [show b.events = _ from g.events _]
  let x := b.timeline ht'
  have hx : Reorders b x.net := b.timeline_spec ht'
  have h₀ : x.net.packed.Numbered := Net.packed_numbered (hx.events.nodup_iff.mp hn')
  have h₁ : x.net.packed.Timed := x.net.packed_timed.mpr (hx.timed ht')
  let z := Y.clock x.net.packed h₁ h₀.once
  obtain ⟨_, _, he, hs, hv⟩ := Y.costs z h₀.once h₁
  refine ⟨Ports.of (x.net.Live × Fin Y.slots), z.rows, ?_, ?_, ?_, ?_, ?_⟩
  · have hh : Reorders (Y.compiler.expand (x.net.index x.net.enumerate)) z.rows.net := z.orders
    rw [CircuitCode.index_expand] at hh
    exact ⟨_, (reorder_names (Implementation.expand_reorders Y.schedule hx)
      (Prod.map x.net.enumerate id)).trans hh⟩
  · rw [Net.packed_space] at hs
    refine hs.trans (Nat.mul_le_mul_right _ hx.space |>.trans ?_)
    rw [show b.space = _ from g.space _, Nat.mul_assoc]
  · rw [Net.packed_ticks, ← hx.ticks, show b.ticks = _ from g.ticks _] at he
    exact he
  · rw [Net.packed_length, ← hx.events.length_eq, show b.events = _ from g.events _] at hv
    exact hv
  obtain ⟨t, h₂⟩ := ordinary m r I
  exact (coding_respects g h hp hy h₂ hx).transfer (rowLocation_once x)
    ((injectDigits_tp _ _).comp (c.load_tp _ _))
    ((c.unpack_tp _ _).comp (readDigits_tp _ _)) h₀ h₁ Y z

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
