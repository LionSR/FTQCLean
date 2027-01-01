/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Corner

/-!
# Reading joint faults from the final public ledger

For a merged extraction occurrence and for the folded preparation
of Y, both output marks come from one address in the caller's
physical set. The equalities hold for every draw and every tape,
without a decoding or small-noise hypothesis.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Initialization (Square)
open SurfaceDual

namespace Route

variable {K : ℕ} {Ω A B : Type} [Fintype A] [Fintype B]
    (path : Ω → Finset (Space K A B)) (L : Ω → Space K A B → Stamp)

theorem retained (ω : Ω) (x : Existing K A B) :
    keep x ∈ base path ω ↔ Sum.inl x ∈ path ω := by
  rw [base, mem_map' keep, direct, Relay.Ledger.mem_restrict]
  rfl

theorem merged [DecidableEq B] (ω : Ω) (v : Inputs K A B) (a : A)
    (e : Scanned.Wiring.Event K) :
    let t := (Merged.table (K + 1) (K + 1)).place e
    let x : Space K A B := .inl (Scanned.Wiring.scan a e)
    (port path L ω v a).merge t.1 t.2 = if x ∈ path ω then L ω x else 0 := by
  refine Eq.trans (Scanned.Wiring.occurs (base path) (stamps path L) ω (core a) e) ?_
  let x : Existing K A B := Scanned.Wiring.scan a e
  change (if keep x ∈ base path ω then stamps path L ω (keep x) else 0) = _
  simp only [stamps, retained, saved]
  change _ = if Sum.inl x ∈ path ω then L ω (Sum.inl x) else 0
  split <;> simp_all

def yJob (a : A) : Job K A B := Job.extra a (.inr (.inl .y))

def yGate (a : A) (i : Fold.Site (K + 1)) : Space K A B :=
  strike (j := yJob a) (Sum.inr i)

noncomputable def yPath (a : A) : Ω → Finset (Fold.Event (K + 1)) :=
  Lots.sub Job.circuit (fresh path) (yJob a)

noncomputable def yBits (a : A) : Ω → Fold.Event (K + 1) → Stamp :=
  Lots.marks Job.circuit (freshMarks L) (yJob a)

theorem folded (ω : Ω) (a : A) (i : Fold.Site (K + 1)) (ne : i.val ≠ Fold.tau (K + 1) i.val) :
    let f := Fold.after (yPath path a) (yBits L a) ω
    (Fold.leg f i.val, Fold.leg f (Fold.tau (K + 1) i.val)) =
      if yGate a i ∈ path ω then L ω (yGate a i) else 0 := by
  intro f
  rw [(Fold.both f i ne).1, (Fold.both f i ne).2, Prod.mk.eta]
  have h : Sum.inr i ∈ yPath path a ω ↔ yGate a i ∈ path ω := by
    unfold yPath Lots.sub fresh
    erw [Relay.Ledger.mem_restrict, Relay.Ledger.mem_restrict]
    rfl
  simp only [f, Fold.after, h]
  rfl

theorem installed [DecidableEq B] (ω : Ω) (t : (sample path L ω).Tape) (a : A) :
    let g := yPath path a
    let l := yBits L a
    let q := (square (K + 1)).sample true (Fold.input g l ω)
    ((port path L ω ((sample path L ω).value t) a).reset .y).ket =
      (Fold.finish (Fold.after g l ω) (q.value (t (yJob a)))).ket := rfl

end Route

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
