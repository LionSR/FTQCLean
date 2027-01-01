/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.ScanEnds
import FTQCLean.FT.Surface.Routing.Operations.Occupied

/-!
# Occupied native gates and idles of both check families

For every check location the first pin belongs to a live path.
Both pins of every native coupled check have such paths. The
second pin points to the unique data operand of that check.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace SpaceTime

open Relay (RowIndex PortIndex Seeds)

variable {K r n k : ℕ}

namespace Wiring

namespace Extraction

open Memory.Extraction (Scan Pulse Round Beat Moment first last single zBeat xBeat
  pulses beats beats_perm beat_count clock clock_length clock_perm)

variable {T : ℕ}

open Memory.Extraction (Color link)

section Check

variable {P C : Type} [Fintype P] [Fintype C] [DecidableEq P] [DecidableEq C]
    (S : Scan P C) (x : Bool)

theorem locate (a : Pulse) (e : S.Occurrence a) :
    S.slot a (S.locate a e) = (S.locate a e, false) := by
  rcases a with ⟨⟩|t|⟨⟩
  · exact (S.endpoints e).1
  · change S.Events t at e
    cases e with
    | inl b => exact (S.paired b.property).1
    | inr w => exact S.waiting t w
  exact (S.endpoints e).2

theorem active (a : Pulse) (e : S.Occurrence a) (w : C ⊕ P) (b : Bool)
    (h : S.slot a w = (S.locate a e, b)) : operand S x a w = (e, b) := by
  have b' := congrArg Prod.snd h
  refine Prod.ext ((S.locate a).injective ?_) b'
  exact (S.native_address x a w).trans (congrArg Prod.fst h)

theorem occupied (a : Pulse) (e : S.Occurrence a) :
    operand S x a (S.locate a e) = (e, false) :=
  active S x a e _ _ (locate S a e)

theorem joint (t : Color) (u : {b : S.Edge // b ∈ S.gates t}) :
    operand S x (link t) (.inl u.val.val.1) = (Sum.inl u, false) ∧
    operand S x (link t) (.inr u.val.val.2) = (Sum.inl u, true) :=
  ⟨occupied S x (link t) (.inl u), active S x (link t) (.inl u) _ _ (S.paired u.property).2⟩

end Check

theorem all_pulses : ∀ a : Pulse, ∃ i, pulse i = a := by decide

variable {P Z X : Type} [Fintype P] [Fintype Z] [Fintype X]
    [DecidableEq P] [DecidableEq Z] [DecidableEq X] (R : Round P Z X)

theorem continuous (m : Moment T) (q : P) : (scanEdges R T).live (dataPin R m q) := by
  have h : (scanEdges R T).live (data R T q (index T m)) :=
    Part.live _ (separate R T) (i := .inl q) (a := index T m)
      (chain.live (d := (T + 1) * 21) (by omega) _)
  change (scanEdges R T).live (dataPin R ((index T).symm (index T m)) q) at h
  rwa [Equiv.symm_apply_apply] at h

theorem z_live (r : Fin (T + 1)) (a : Pulse) (w : Z ⊕ P) :
    (scanEdges R T).live (socket R r (zBeat a) (operand R.sz false a w)) := by
  cases w with
  | inr q => exact continuous R (.inl (r, zBeat a)) q
  | inl c =>
    obtain ⟨i, rfl⟩ := all_pulses a
    exact Part.live _ (separate R T) (i := .inr (r, .inl c)) (a := i)
      (chain.live (d := 9) (by decide) i)

theorem x_live (r : Fin (T + 1)) (a : Pulse) (w : X ⊕ P) :
    (scanEdges R T).live (socket R r (xBeat a) (operand R.sx true a w)) := by
  cases w with
  | inr q => exact continuous R (.inl (r, xBeat a)) q
  | inl c =>
    obtain ⟨i, rfl⟩ := all_pulses a
    exact Part.live _ (separate R T) (i := .inr (r, .inr c)) (a := i)
      (chain.live (d := 9) (by decide) i)

end Extraction

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
