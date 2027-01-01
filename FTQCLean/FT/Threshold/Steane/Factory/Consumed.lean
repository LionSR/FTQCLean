/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Factory.SingleSlot

/-! # First-success consumption with a changed candidate

At budget one, a rejected primary certifies a clean backup. The selected
candidate therefore has an exact signed representative on at most one site.
The spare retains its entire signed ket on every branch, including exhaustion
at larger budgets. Both data and report shifts are localized on the same
wire as the representative, while their charge stays inside its factory.
-/

open Matrix Finset Steane713.Syndrome Steane713.Syndrome.PauliHistory
open Steane713.Syndrome.WaitHistory Steane713.Syndrome.Extraction

namespace Steane713.Ancilla.FactoryHistory

theorem eq_zero_of_empty {h : History} (emp : h.charged = ∅) : h = 0 := by
  have off (t b j) : ¬ h.live t b j := fun hit => by
    have mem := (charge_iff h _).mpr ⟨t,b,j,hit,rfl⟩
    simp [emp] at mem
  simp only [History.live, not_or, not_not] at off
  have val : h.value = 0 := by
    funext t b
    exact Prod.ext (funext fun j => (off t b j).1) (funext fun j => (off t b j).2.1)
  have phase : h.phase = 0 := funext fun t => funext fun b => funext fun j => (off t b j).2.2
  cases h
  congr

theorem clean_frames : candidate (0 : History) = 1 ∧ verifierFrame (0 : History) = 1 := by
  decide +kernel

theorem factory_charge (h : HalfHistory) (b : Bool) {l : Location}
    (hit : l ∈ (h.attempts b).charged) : Layout.Site.factory b l ∈ h.charged := by
  apply mem_union_left
  apply mem_union_left
  exact mem_filter.mpr ⟨mem_univ _,decide_eq_true hit⟩

theorem attempt_budget {h : HalfHistory} (one : h.charged.card ≤ 1) (b : Bool) :
    (h.attempts b).charged.card ≤ 1 := card_le_one_iff.mpr fun hx hy =>
  (Layout.Site.factory.inj (card_le_one_iff.mp one
    (factory_charge _ b hx) (factory_charge _ b hy))).2

theorem selected_accepted {h : HalfHistory} (one : h.charged.card ≤ 1) :
    accepts (verifierFrame (h.attempts h.half.backup)).x = true := by
  have port : h.half.backup = !accepts (verifierFrame (h.attempts false)).x := rfl
  cases primary : accepts (verifierFrame (h.attempts false)).x with
  | true => simp only [port, primary, Bool.not_true]
  | false =>
    have accept0 : accepts (verifierFrame (0 : History)).x = true := by
      rw [clean_frames.2]; decide +kernel
    have live : (h.attempts false).charged.Nonempty := by
      by_contra! empty
      have yes := (congrArg (fun k => accepts (verifierFrame k).x)
        (eq_zero_of_empty empty)).trans accept0
      exact Bool.false_ne_true (primary.symm.trans yes)
    obtain ⟨l,hl⟩ := live
    have empty : (h.attempts true).charged = ∅ := eq_empty_iff_forall_notMem.mpr (fun k hk => by
      have eq := card_le_one_iff.mp one (factory_charge _ false hl) (factory_charge _ true hk)
      cases eq)
    rw [port,primary]
    exact (congrArg (fun k => accepts (verifierFrame k).x) (eq_zero_of_empty empty)).trans accept0

def HalfHistory.reps (h : HalfHistory) (b : Bool) := representativeOf (h.words b)

theorem selected_small {h : HalfHistory} (one : h.charged.card ≤ 1) :
    (h.reps h.half.backup).support.card ≤ 1 :=
  accepted_representative (h := h.attempts h.half.backup) (attempt_budget one _)
    (selected_accepted one)

def HalfHistory.selectedWire (h : HalfHistory) : Wire :=
  let s := (h.reps h.half.backup).support
  if n : s.Nonempty then s.min' n else 0

theorem selected_charge {h : HalfHistory} (one : h.charged.card ≤ 1) {j : Wire}
    (hit : j ∈ (h.reps h.half.backup).support) :
    j = h.selectedWire ∧ ∃ l ∈ (h.attempts h.half.backup).charged,
      Layout.Site.factory h.half.backup l ∈ h.charged := by
  have nz : (h.reps h.half.backup).support.Nonempty := ⟨j,hit⟩
  have any : (h.attempts h.half.backup).charged.Nonempty := by
    by_contra! empty
    change j ∈ (representativeOf (candidate (h.attempts h.half.backup))).support at hit
    rw [eq_zero_of_empty empty, clean_frames.1] at hit
    rw [show (representativeOf (1 : Pauli Wire)).support = ∅ from by decide +kernel] at hit
    exact notMem_empty _ hit
  obtain ⟨l,hl⟩ := any
  exact ⟨by simpa only [HalfHistory.selectedWire, dite_eq_left nz] using
    card_le_one_iff.mp (selected_small one) hit (min'_mem _ nz),l,hl,factory_charge _ _ hl⟩

def HalfHistory.normalCheck (h : HalfHistory) (a : Axis) : Check :=
  ⟨h.half,some (compiled h.extraction h.reps a h.half.backup)⟩

theorem normalized_run (h : HalfHistory) (a : Axis) (r : HalfRaw) (d : Ket) :
    h.run a r d = (h.normalCheck a).run a r d :=
  h.run_representative h.reps (fun b => representative_action (h.words b)) a r d

theorem normalized_transfer (h : HalfHistory) (a : Axis) (r : HalfRaw) (P : Pauli Wire)
    {d : Ket} (hd : d ∈ code.codeSpace) :
    h.run a r (act P d) = (h.normalCheck a).weight a P r •
      act ((h.normalCheck a).exiting a P) d := by
  rw [normalized_run, Check.transfer _ _ _ _ hd]

theorem normalized_report {h : HalfHistory} {a : Axis} {r : HalfRaw} {P : Pauli Wire}
    (nz : (h.normalCheck a).weight a P r ≠ 0) :
    report r.2.2.1 = report ((h.normalCheck a).word a P) := Check.reported nz

def normalizedEC (hs : Six) : EC := fun p a => (hs p a).normalCheck a

theorem normalized_ec (hs : Six) (r : ECRaw) (d : Ket) :
    nativeEC hs r d = (normalizedEC hs).branch r d := by
  simp only [nativeEC, nativeRound, normalized_run, normalizedEC, EC.branch, Round.branch,
    LinearMap.comp_apply]

end Steane713.Ancilla.FactoryHistory
