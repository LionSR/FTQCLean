/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.BlockResponse
import FTQCLean.FT.AharonovBenOr.Network.Read.Timeline

/-!
# A physical schedule for joint hardware faults

Group ticks of each compiled layer before appending the next one.
The schedule is chosen without seeing the faults. Reordering preserves
all occurrences and clock length and can only decrease peak space.
The proof splits the schedule at a specified terminal boundary.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

namespace Implementation

variable {L : Implementation G H s}

section

variable {u v : Net G J A B} {z : Net G J B C}
    {c d : Bool}

structure Schedule (L : Implementation G H s) (u : Net G J A B) (keep : Bool) where
  rows : Rows H (J × Fin s) A B
  orders : Reorders (L.expand u) rows.net
  replay : ∀ (h : J × Fin s → Bool) (f : rows.Noise h),
    u.Replay (L.blocks J) (damage h) (rows.operate h f) keep

def Schedule.layer (q : Q) (hl : L.Fits t w) (ht : u.Timed) (hc : u.ticks = 1)
    (hn : u.events.Nodup) : L.Schedule u false where
  rows := (L.expand u).timeline (hl.timed_expand u ht)
  orders := Net.timeline_spec _ _
  replay h f := Net.replayLayer (fun _ => q) hc hn
    ⟨Net.adversarial_tp (L.expand u) _ h f,
      L.response_blocks u h (Net.adversarial_mem (L.expand u) _ h f)⟩

def Schedule.chain (l : L.Schedule u c) (r : L.Schedule z d)
    (hn : (u.thenDo z).events.Nodup) : L.Schedule (u.thenDo z) true where
  rows := l.rows.append r.rows
  orders := (l.orders.seq r.orders).trans (l.rows.append_spec r.rows)
  replay h f := by
    classical
    let a := (l.rows.append_cut r.rows h f).choose
    let b := (l.rows.append_cut r.rows h f).choose_spec.choose
    exact (l.replay h a).chain (r.replay h b) hn
      (l.rows.append_cut r.rows h f).choose_spec.choose_spec

def Schedule.back (p : L.Schedule v c) (hl : L.Fits t w) (e : Reorders u v) :
    L.Schedule u false where
  rows := p.rows
  orders := (expand_reorders hl e).trans p.orders
  replay h f := (p.replay h f).back e

def Schedule.keep (p : L.Schedule u c)
    (hs : ∀ (e : Hardware G J) (h : J → Bool) (M : Device Q A B), u.Separate e h M) :
    L.Schedule u true where
  rows := p.rows
  orders := p.orders
  replay h f := { p.replay h f with split := fun _ e => hs e _ _ }

end

def planRows (q : Q) (hl : L.Fits t w) (r : Rows G J A B) (ht : r.net.Timed)
    (hn : r.net.events.Nodup) : L.Schedule r.net false := by
  induction r with
  | last a ha => exact Schedule.layer q hl ht ha hn
  | cons a ha b ih =>
    obtain ⟨hu, hv, _⟩ := List.nodup_append.mp hn
    exact ((Schedule.layer q hl ht.1 ha hu).chain (ih ht.2 hv) hn).back hl (.refl _)

def planNet (q : Q) (hl : L.Fits t w) (u : Net G J A B) (ht : u.Timed)
    (hn : u.events.Nodup) : L.Schedule u false :=
  let e := u.timeline_spec ht
  (planRows q hl (u.timeline ht) (e.timed ht) (e.events.nodup_iff.mp hn)).back hl e

def plan (q : Q) (hl : L.Fits t w) (u : Net G J A B) (ht : u.Timed)
    (hn : u.events.Nodup) : L.Schedule u true := by
  cases u with
  | thenDo u v =>
    obtain ⟨hu, hv, _⟩ := List.nodup_append.mp hn
    exact (planNet q hl u ht.1 hu).chain (planNet q hl v ht.2 hv) hn
  | _ => exact (planNet q hl _ ht hn).keep fun _ _ _ => True.intro

end Implementation

end

end FTQCLean.AharonovBenOr.LevelReduction
