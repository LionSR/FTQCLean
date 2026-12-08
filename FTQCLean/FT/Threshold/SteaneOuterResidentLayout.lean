/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneOuterResidentTransfer
import FTQCLean.FT.Threshold.SteaneOuterResidentSource

/-! # Handoff and ownership on the fixed resident layout

The factory ends at clock 30. A user-specified number of 49-wire wait
layers precedes the 138 clocks of the consumer. Its data pins are the
surviving candidate leaves in the same row and column. All seven three-round
ECs have separate ancilla banks, with the coupling clock selected by the
actual raw verifier report. -/

open Finset Steane713.Syndrome Steane713.Syndrome.PauliHistory
open Steane713.Ancilla.Preparation.Nested

namespace Steane713.Ancilla.Preparation.Outer.Resident

abbrev Site (n : ℕ) := Outer.Address ⊕ ((Fin n × Wire × Wire) ⊕ (Wire × Layout.ThreeRound.Address))

instance siteDecidableEq (n : ℕ) : DecidableEq (Site n) := by
  letI : DecidableEq (Wire × Wire) := inferInstance
  letI : DecidableEq (Fin n × Wire × Wire) := inferInstance
  letI : DecidableEq Layout.ThreeRound.Address := inferInstance
  letI : DecidableEq (Wire × Layout.ThreeRound.Address) := inferInstance
  letI : DecidableEq ((Fin n × Wire × Wire) ⊕ (Wire × Layout.ThreeRound.Address)) := inferInstance
  exact inferInstanceAs (DecidableEq (Outer.Address ⊕ _))

def prep {n} (s : Outer.Address) : Site n := .inl s
def waitSite {n} (k : Fin n) (j i : Wire) : Site n := .inr (.inl (k,j,i))
def ecSite {n} (j : Wire) (p : Layout.ThreeRound.Position) (a : Axis) (s : Layout.Site) : Site n :=
  .inr (.inr (j,p,a,s))

theorem counts (n : ℕ) : Fintype.card (Site n) = 33439+49*n := by
  simp only [Site,Fintype.card_sum,Fintype.card_prod,Outer.counts.1,
    Layout.ThreeRound.location_count.1,Fintype.card_fin,Wire]
  omega

def logs (t : Readings) (j : Wire) : Layout.ThreeRound.Position → Layout.Log
  | .first => roundLog (t j).1
  | .middle => roundLog (t j).2.1
  | .last => roundLog (t j).2.2

def halfIndex : Layout.ThreeRound.Position → Axis → ℕ
  | .first,.bit => 0 | .first,.phase => 1
  | .middle,.bit => 2 | .middle,.phase => 3
  | .last,.bit => 4 | .last,.phase => 5

def clock {n} (t : Readings) : Site n → ℕ
  | .inl s => Outer.clock s
  | .inr (.inl (k,_,_)) => 31+k.val
  | .inr (.inr (j,p,a,s)) => 31+n+23*halfIndex p a+
      s.clock (Layout.ThreeRound.portAt (logs t j) p a)

theorem clock_range {n} (t : Readings) (s : Site n) : clock t s < 169+n := by
  rcases s with f | w | ⟨j,p,a,s⟩
  · exact (Outer.counts.2.2.2 f).trans_le (by omega)
  · obtain ⟨k,j,i⟩ := w
    change 31 + k.val < _
    omega
  · have bound : ∀ b (s : Layout.Site), s.clock b < 23 := by decide +kernel
    have hb := bound (Layout.ThreeRound.portAt (logs t j) p a) s
    have hn : halfIndex p a ≤ 5 := by cases p <;> cases a <;> decide
    change 31+n+23*halfIndex p a+_ < _
    omega

/-- Every consumer data pin refers to the corresponding candidate leaf.
For each half the equality counts multiplicities of gates and idles. -/
theorem consumer_coverage (t : Readings) (j : Wire) (p : Layout.ThreeRound.Position)
    (a : Axis) (k : Fin 23) :
    (∑ l : Layout.ThreeRound.Address, if (l.1,l.2.1,
      l.2.2.clock (Layout.ThreeRound.portAt (logs t j) l.1 l.2.1)) = (p,a,k.val)
      then (l.2.2.pins (Layout.ThreeRound.portAt (logs t j) l.1 l.2.1)).val else 0) =
      (Layout.live k.val).val := Layout.ThreeRound.clock_coverage _ _ _ _

/-- The survivor and the data lane use the same physical pin throughout the
handoff. Ancillas for distinct consumer rows have disjoint identities. -/
inductive Bank
  | survivor | outerVerifier | ecCandidate (attempt : Bool) | ecVerifier (attempt : Bool)
  deriving DecidableEq

abbrev Pin := Wire × Bank × Wire

def lastPin (b : Bool) (j i : Wire) : Pin := (j,if b then .outerVerifier else .survivor,i)
def holdPin (j i : Wire) : Pin := (j,.survivor,i)

def ecPin (j : Wire) (p : Layout.Pin) : Pin := (j,match p.1 with
  | .data => .survivor
  | .candidate b => .ecCandidate b
  | .verifier b => .ecVerifier b,p.2)

theorem ec_pin_unique (j k : Wire) (p s : Layout.Pin) :
    ecPin j p = ecPin k s ↔ j = k ∧ p = s := by
  obtain ⟨b,i⟩ := p
  obtain ⟨c,l⟩ := s
  cases b <;> cases c <;> simp [ecPin]

theorem seam {n} (t : Readings) (j i : Wire) :
    lastPin false j i = holdPin j i ∧ holdPin j i = ecPin j (.data,i) ∧
    clock t (prep (n := n) (.last false j i)) = 30 ∧
    (∀ k : Fin n, clock t (waitSite k j i) = 31+k.val) ∧
    clock t (ecSite (n := n) j .first .bit (.factoryWait 0 i)) = 31+n := by
  exact ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩

theorem wait_coverage : (∑ w : Wire × Wire, ({w} : Finset _).val) =
    (univ : Finset (Wire × Wire)).val := by decide +kernel

structure Confined {n} (h : History n) (Φ : Finset (Site n)) : Prop where
  factory : Outer.Confined h.factory Φ.toLeft
  wait : ∀ k j i, h.wait k j i ≠ 1 → waitSite k j i ∈ Φ
  ec : ∀ j p a s, s ∈ (h.ec j p a).charged → ecSite j p a s ∈ Φ

/-- This projection names the residual wire for the cause without changing
the address. The factory can spread one input-column error to several rows. -/
def columns {n} (h : History n) : Site n → Finset Wire
  | .inl s => Outer.columns h.factory s
  | .inr (.inl (_,_,i)) => {i}
  | .inr (.inr (j,s)) => {ecColumn (h.ec j) s}

def affected {n} (h : History n) (Φ : Finset (Site n)) := Φ.biUnion (columns h)

/-- The output support can only come from an EC site. A factory or holding
fault can be corrected by all seven physical ECs in the same pass. -/
def ecLeaves {n} (h : History n) (Φ : Finset (Site n)) : Finset (Wire × Wire) :=
  Φ.toRight.toRight.image (fun v => (v.1,ecColumn (h.ec v.1) v.2))

theorem leaves_card {n} (h : History n) (Φ : Finset (Site n)) :
    (ecLeaves h Φ).card ≤ Φ.card := card_image_le.trans (card_toRight_le.trans card_toRight_le)

end Steane713.Ancilla.Preparation.Outer.Resident
