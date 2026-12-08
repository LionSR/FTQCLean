/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneOuterRetry
import FTQCLean.FT.Threshold.SteaneOuterResidentNoise

/-! # Original charged locations for a conditional second slot

Factory locations in successive slots have distinct identities. Parking
locations exist only on first success. The seven consumer ECs have exactly
one set of physical addresses, whichever factory supplies their input. -/

open Finset Steane713.Syndrome Steane713.Syndrome.PauliHistory
open Steane713.Ancilla.Preparation.Nested

set_option maxRecDepth 4096

namespace Steane713.Ancilla.Preparation.Outer.Retry

abbrev Site := Outer.Address ⊕ Resident.Site 31

instance siteDecidableEq : DecidableEq Site := inferInstanceAs (DecidableEq (_ ⊕ Resident.Site 31))

def first (x : Outer.Address) : Site := .inr (Resident.prep x)
def second (x : Outer.Address) : Site := .inl x
def parked (k : Fin 31) (j i : Wire) : Site := .inr (Resident.waitSite k j i)
def consumer (j : Wire) (p : Layout.ThreeRound.Position) (a : Axis) (x : Layout.Site) : Site :=
  .inr (Resident.ecSite j p a x)

def clock (t : Resident.Readings) : Site → ℕ
  | .inl x => 31 + Outer.clock x
  | .inr x => Resident.clock t x

theorem schedule (t : Resident.Readings) (j i : Wire) :
    clock t (first (.last false j i)) = 30 ∧ clock t (second (.last false j i)) = 61 ∧
    (∀ k : Fin 31, clock t (parked k j i) = 31+k.val) ∧
    clock t (consumer j .first .bit (.factoryWait 0 i)) = 62 ∧
    ∀ x, clock t x < 200 := by
  refine ⟨rfl,rfl,fun _ => rfl,rfl,?_⟩
  rintro (x|x)
  · have hb := Outer.counts.2.2.2 x
    change 31 + Outer.clock x < 200
    omega
  · exact Resident.clock_range t x

/-- On rejection the first surviving candidate is the old candidate input
of the first reset layer in slot two. On acceptance it stays on the EC data
pin for every park operation. There is no transfer gate between slots. -/
theorem resident_seam (t : Resident.Readings) (j i : Wire) (s : OldPair) (y : Words) :
    ((resetInput s y).1 j i).1 = y j i ∧
    clock t (second (.lower false j (.inl (.encode false (.prep i))))) = 31 ∧
    Resident.lastPin false j i = Resident.holdPin j i ∧
    Resident.holdPin j i = Resident.ecPin j (.data,i) := ⟨rfl,rfl,rfl,rfl⟩

/-- All physically executed addresses for each value of the first report. -/
def executed (accepted : Bool) : Finset Site :=
  if accepted then disjSum ∅ univ else
    univ.disjSum (univ.disjSum (disjSum ∅ univ))

theorem counts : Fintype.card Site = 39333 ∧
    (executed true).card = 34958 ∧ (executed false).card = 37814 := by
  simp only [executed,ite_true,Bool.false_eq_true,ite_false,card_disjSum,card_empty,card_univ,
    Site,Fintype.card_sum,Fintype.card_prod,Outer.counts.1,
    Layout.ThreeRound.location_count.1,Wire,Fintype.card_fin]
  decide

def firstSet (Φ : Finset Site) := Φ.toRight.toLeft

def backupSet (Φ : Finset Site) : Finset (Resident.Site 0) :=
  Φ.toLeft.disjSum (disjSum ∅ Φ.toRight.toRight.toRight)

theorem ownership (Φ : Finset Site) :
    (backupSet Φ).toRight.toRight = Φ.toRight.toRight.toRight ∧
    (firstSet Φ).card + (backupSet Φ).card ≤ Φ.card := by
  have h₁ := card_toLeft_add_card_toRight (u := Φ)
  have h₂ := card_toLeft_add_card_toRight (u := Φ.toRight)
  have h₃ := card_toRight_le (u := Φ.toRight.toRight)
  simp only [firstSet,backupSet,toRight_disjSum,card_disjSum,card_empty,zero_add,true_and]
  omega

/-- The unused alternative has no executed locations. The selected history
supplies all signed factory, waiting and EC labels on their physical sites. -/
structure Confined (h : History) (Φ : Finset Site) : Prop where
  executed_only : Φ ⊆ executed (historyFlags h.first).ok
  first_factory : Outer.Confined h.first (firstSet Φ)
  on_hold : (historyFlags h.first).ok = true → Resident.Confined (primary h) Φ.toRight
  on_retry : (historyFlags h.first).ok = false → Resident.Confined (backup h) (backupSet Φ)

private theorem reject_charged {h : Outer.History} {Φ : Finset Outer.Address}
    (ins : Outer.Confined h Φ) (no : (historyFlags h).ok = false) : Φ.Nonempty := by
  by_cases low : LowerOK h
  · by_contra! empty
    rw [empty] at ins
    have small := Outer.affected_one h ins (by simp) low
    have yes := (good_result h .bit ins small).1
    have ok : (historyFlags h).ok = true :=
      Bool.and_eq_true_iff.mpr ⟨(lower_flag h).mpr low,yes⟩
    simp [ok] at no
  · exact (Outer.rejected_hit h ins low).mono inter_subset_left

theorem exhausted_witness {h : History} {Φ : Finset Site} (ins : Confined h Φ)
    (ex : selected h = .exhausted) :
    ∃ x y : Outer.Address, first x ∈ Φ ∧ second y ∈ Φ := by
  cases hp : (historyFlags h.first).ok <;> cases hb : (historyFlags h.second).ok <;>
    simp [selected,decision,hp,hb] at ex
  obtain ⟨x,hx⟩ := reject_charged ins.first_factory hp
  have inside : Outer.Confined h.second Φ.toLeft := by
    simpa only [backup,backupSet,toLeft_disjSum] using (ins.on_retry hp).factory
  obtain ⟨y,hy⟩ := reject_charged inside hb
  exact ⟨x,y,mem_toRight.mp (mem_toLeft.mp hx),mem_toLeft.mp hy⟩

private theorem accepted_lower {h : Outer.History} (ok : (historyFlags h).ok = true) :
    LowerOK h := (lower_flag h).mp (Bool.and_eq_true_iff.mp ok).1

attribute [local irreducible] historyFlags Flags.ok Resident.leafSupport
  Resident.outgoing Resident.incoming

def tooMany (h : History) (a : Axis) (p : Port) : Prop :=
  (p ≠ .exhausted) ∧ 1 < (Resident.leafSupport (residual h a p)).card

/-- A broad released residual requires two addresses on its own delivery
route. On retry there must also be an earlier, separately owned cause. -/
theorem residual_budget {h : History} {Φ : Finset Site} (ins : Confined h Φ) {a : Axis}
    (bad : tooMany h a (selected h)) :
    if (historyFlags h.first).ok then 2 ≤ Φ.toRight.card else
      (firstSet Φ).Nonempty ∧ 2 ≤ (backupSet Φ).card := by
  have large : 1 < (Resident.leafSupport (residual h a (selected h))).card := bad.2
  by_cases hp : (historyFlags h.first).ok = true
  · rw [ite_eq_left hp]
    have route : selected h = .first := by simp [selected,decision,hp]
    rw [route] at large
    change Resident.exceeds (primary h) a at large
    exact Resident.pair_needed (a := a) (ins.on_hold hp) hp large
  · rw [ite_eq_right hp]
    have no := Bool.eq_false_of_ne_true hp
    by_cases hb : (historyFlags h.second).ok = true
    · have route : selected h = .second := by simp [selected,decision,hp,hb]
      rw [route] at large
      change Resident.exceeds (backup h) a at large
      exact ⟨reject_charged ins.first_factory no,
        Resident.pair_needed (a := a) (ins.on_retry no) hb large⟩
    · exact (bad.1 (by simp [selected,decision,hp,hb])).elim

theorem residual_needs_pair {h : History} {Φ : Finset Site} (ins : Confined h Φ) {a : Axis}
    (bad : tooMany h a (selected h)) : 2 ≤ Φ.card := by
  have onRoute := residual_budget (h := h) (Φ := Φ) (a := a) ins bad
  by_cases hp : (historyFlags h.first).ok = true
  · rw [ite_eq_left hp] at onRoute
    exact onRoute.trans card_toRight_le
  · rw [ite_eq_right hp] at onRoute
    exact onRoute.2.trans ((Nat.le_add_left _ _).trans (ownership Φ).2)

theorem bad_backup_needs_three {h : History} {Φ : Finset Site} (ins : Confined h Φ) {a : Axis}
    (no : (historyFlags h.first).ok = false) (bad : tooMany h a (selected h)) : 3 ≤ Φ.card := by
  have both := residual_budget (a := a) ins bad
  rw [no,ite_eq_right (by decide)] at both
  exact (Nat.add_le_add (card_pos.mpr both.1) both.2).trans (ownership Φ).2

theorem one_total {h : History} {Φ : Finset Site} (ins : Confined h Φ) (one : Φ.card ≤ 1)
    (a : Axis) : selected h ≠ .exhausted ∧
    (Resident.leafSupport (residual h a (selected h))).card ≤ 1 := by
  have live : selected h ≠ .exhausted := by
    intro ex
    obtain ⟨x,y,hx,hy⟩ := exhausted_witness ins ex
    have eq := card_le_one_iff.mp one hx hy
    exact Sum.inr_ne_inl eq
  exact ⟨live,le_of_not_gt fun large => by
    have two := residual_needs_pair (a := a) ins ⟨live,large⟩
    omega⟩

/-- Each residual leaf has a charged address in the single downstream EC
bank. Parking and either preparation slot carry no consumer ownership. -/
theorem delivered_leaves {h : History} {Φ : Finset Site} (ins : Confined h Φ)
    (one : Φ.card ≤ 1) (a : Axis) :
    Resident.leafSupport (residual h a (selected h)) ⊆ Resident.ecLeaves (primary h) Φ.toRight := by
  by_cases hp : (historyFlags h.first).ok = true
  · have route : selected h = .first := by simp [selected,decision,hp]
    rw [route]
    exact Resident.residual_leaves (ins.on_hold hp) (card_toRight_le.trans one)
      (accepted_lower hp) a
  · have yes := (one_total ins one a).1
    by_cases hb : (historyFlags h.second).ok = true
    · have route : selected h = .second := by simp [selected,decision,hp,hb]
      rw [route]
      have cap : (backupSet Φ).card ≤ 1 :=
        (Nat.le_add_left _ _).trans ((ownership Φ).2.trans one)
      have owned : Resident.ecLeaves (backup h) (backupSet Φ) =
          Resident.ecLeaves (primary h) Φ.toRight := by
        unfold Resident.ecLeaves
        rw [(ownership Φ).1]
        rfl
      rw [← owned]
      exact Resident.residual_leaves (ins.on_retry (Bool.eq_false_of_ne_true hp)) cap
        (accepted_lower hb) a
    · exact (yes (by simp [selected,decision,hp,hb])).elim

theorem one_record {h : History} {Φ : Finset Site} (ins : Confined h Φ) (one : Φ.card ≤ 1)
    (a : Axis) (s : OldPair) (d : OldPair → ℂ) (r : Record) (live : run h a s d r ≠ 0) :
    r.port ≠ .exhausted ∧ (Resident.leafSupport (residual h a r.port)).card ≤ 1 ∧
    Resident.leafSupport (residual h a r.port) ⊆ Resident.ecLeaves (primary h) Φ.toRight := by
  rw [live_port h a s d r live]
  exact ⟨(one_total ins one a).1,(one_total ins one a).2,delivered_leaves ins one a⟩

end Steane713.Ancilla.Preparation.Outer.Retry
