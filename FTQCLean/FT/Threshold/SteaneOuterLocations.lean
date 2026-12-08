/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneOuterInstrument
import FTQCLean.FT.Threshold.SteanePrepWitness

/-! # Physical addresses of the fixed outer factory

The terminal fragment has one consumer and no trailing EC. It runs both lower
batches once and always couples, converts and reads the same resident banks.
The two output labels of a faulty pair gate share a single charged address. -/

open Finset Steane713.Syndrome Steane713.Ancilla.Preparation.Nested

namespace Steane713.Ancilla.Preparation.Outer

inductive Address
  | lower (b : Bool) (j : Wire) (s : Preparation.Site)
  | encoder (b : Bool) (s : OuterSite)
  | check (j i : Wire)
  | last (b : Bool) (j i : Wire)
  deriving DecidableEq, Fintype

def slot (k : Fin 9) (j i : Wire) : OuterSite :=
  if h : j ≠ (outerPair k).1 ∧ j ≠ (outerPair k).2 then .inr ⟨k,⟨j,h⟩,i⟩ else .inl (k,i)

def innerWire : OuterSite → Wire
  | .inl p => p.2
  | .inr p => p.2.2

@[simp] theorem wire_slot (k : Fin 9) (j i : Wire) : innerWire (slot k j i) = i := by
  unfold slot
  split <;> rfl

theorem shared_pair (k : Fin 9) (i : Wire) :
    slot k (outerPair k).1 i = .inl (k,i) ∧ slot k (outerPair k).2 i = .inl (k,i) := by
  simp [slot]

def clock : Address → Nat
  | .lower _ _ (.inl k) => Layout.factoryClock k
  | .lower _ _ (.inr _) => 19
  | .encoder _ (.inl (k,_)) => 20+k.val
  | .encoder _ (.inr p) => 20+p.1.val
  | .check .. => 29
  | .last .. => 30

def arity : Address → Nat
  | .lower b _ s => (Preparation.pins (b,s)).card
  | .encoder _ (.inl _) | .check .. => 2
  | _ => 1

set_option maxRecDepth 100000 in
theorem counts : Fintype.card Address = 4375 ∧
    (univ.filter (fun l : Address => arity l = 2)).card = 525 ∧
    (univ.filter (fun l : Address => arity l = 1)).card = 3850 ∧
    ∀ l : Address, clock l < 31 := by decide +kernel

structure Confined (h : History) (Φ : Finset Address) : Prop where
  lower : ∀ b j s, s ∈ (h.lower b j).path → .lower b j s ∈ Φ
  encoder : ∀ b k j i, h.encoder b k j i ≠ 1 → .encoder b (slot k j i) ∈ Φ
  check : ∀ b j i, h.check b j i ≠ 1 → .check j i ∈ Φ
  last : ∀ b j i, h.last b j i ≠ 1 → .last b j i ∈ Φ

/-- An accepted lower encoder can displace a different inner wire from its
physical fault. Its actual frame supplies the support; the charged address
remains the old one. All outer locations act within a single inner column. -/
def columns (h : History) : Address → Finset Wire
  | .lower b j _ => (inputFrames (h.lower b) j).support
  | .encoder _ s => {innerWire s}
  | .check _ i | .last _ _ i => {i}

def affected (h : History) (Φ : Finset Address) := Φ.biUnion (columns h)

def LowerOK (h : History) := ∀ b j,
  accepts (FactoryHistory.verifierFrame (h.lower b j).history).x = true

theorem affected_one (h : History) {Φ : Finset Address} (inside : Confined h Φ)
    (one : Φ.card ≤ 1) (ok : LowerOK h) : (affected h Φ).card ≤ 1 := by
  by_cases empty : Φ = ∅
  · simp [affected,empty]
  obtain ⟨s,hs⟩ := nonempty_iff_ne_empty.mpr empty
  have eq : Φ = {s} := eq_singleton_iff_unique_mem.mpr
    ⟨hs,fun t ht => card_le_one_iff.mp one ht hs⟩
  rw [affected,eq, singleton_biUnion]
  cases s with
  | lower b j s =>
    have few : (h.lower b j).path.card ≤ 1 := card_le_one_iff.mpr fun hu hv =>
      (Address.lower.inj (card_le_one_iff.mp one
        (inside.lower b j _ hu) (inside.lower b j _ hv))).2.2
    exact accepted_small _ _ few (ok b j)
  | encoder b s => simp [columns]
  | check j i => simp [columns]
  | last b j i => simp [columns]

end Steane713.Ancilla.Preparation.Outer
