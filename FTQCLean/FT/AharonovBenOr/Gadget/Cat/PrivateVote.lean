/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.PreparationLedger
import Mathlib.Tactic.FinCases

/-!
# Optional private reconciliation of the check bits

This extra circuit is a variant. Three distinct check bits feed three
separate CNOT rows. At each data site a blank and three Toffolis compute
the majority of its own triple. One row fault may reach many sites,
while one voter fault stays at its site. If the fault was upstream,
all voters receive the same triple, even when the raw checks disagree.
-/

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.Paper

open SplitX

variable {n m : ℕ}

open Finset

abbrev Pick (m : ℕ) := Fin 3 ↪ Fin m

def majority (a b c : Bool) : Bool := if a = b then a else c

def tally (d : Fin 4 → Wires) (a b c : Bool) : Bool :=
  let v := translate (positive ⟨a, b, (d 0).tape⟩) (d 1)
  let w := translate (positive ⟨v.right, c, v.tape⟩) (d 2)
  (translate (positive ⟨w.right, v.left, w.tape⟩) (d 3)).tape

theorem tally_quiet {d : Fin 4 → Wires} (a b c : Bool) (h : ∀ i, d i = zero) :
    tally d a b c = majority a b c := by
  simp only [tally, h]
  cases a <;> cases b <;> cases c <;> rfl

def copies (d : Device n m) (r : Fin 3) : Fan (n + 1) → Wires :=
  fun a => d (.inr (.inr (.inl (.inl (r, a)))))

def ballot (d : Device n m) (i : Site n) : Fin 4 → Wires :=
  fun a => d (.inr (.inr (.inl (.inr (i, a)))))

def endGate (d : Device n m) (i : Site n) := d (.inr (.inr (.inr i)))

def inputs (d : Device n m) (b : Bool) (s : Pick m) (i : Site n) (r : Fin 3) :=
  (fan (copies d r) (raw d b (s r))).2 i

def vote (d : Device n m) (b : Bool) (s : Pick m) (i : Site n) :=
  let x := inputs d b s i
  tally (ballot d i) (x 0) (x 1) (x 2)

def effective (d : Device n m) (b : Bool) (s : Pick m) (i : Site n) :=
  cat d b i && vote d b s i

theorem vote_agrees {d : Device n m} (b : Bool) (s : Pick m) (i : Site n)
    (h : ∀ a, d (.inr (.inr a)) = zero) :
    vote d b s i = majority (raw d b (s 0)) (raw d b (s 1)) (raw d b (s 2)) := by
  have hc (r : Fin 3) : inputs d b s i r = raw d b (s r) := by
    unfold inputs
    rw [fan_quiet (d := copies d r) _ (fun a => h (.inl (.inl (r, a))))]
  unfold vote
  simp only [tally_quiet (d := ballot d i) _ _ _ (fun a => h (.inl (.inr (i, a)))), hc]

theorem vote_one_row {d : Device n m} (b : Bool) (s : Pick m) (i : Site n)
    (h : ∀ j, raw d b j = true) (r : Fin 3)
    (hc : ∀ r' : Fin 3, r' ≠ r → ∀ a, copies d r' a = zero)
    (ht : ∀ a, ballot d i a = zero) : vote d b s i = true := by
  have hx (r' : Fin 3) (hne : r' ≠ r) : inputs d b s i r' = true := by
    unfold inputs
    rw [fan_quiet _ (hc _ hne), h]
  unfold vote
  simp only [tally_quiet _ _ _ ht]
  fin_cases r
  · rw [hx 1 (by decide), hx 2 (by decide)]
    cases inputs d b s i 0 <;> rfl
  · rw [hx 0 (by decide), hx 2 (by decide)]
    cases inputs d b s i 1 <;> rfl
  · rw [hx 0 (by decide), hx 1 (by decide)]
    rfl

/-- In a quiet downstream circuit, even alternating private raw flags
produce a single enable. A positive vote requires a real witness. -/
theorem front_only (F : Finset (Gate n m)) (p : Device n m) (b : Bool) (s : Pick m)
    (hF : F.card ≤ 1) (h : ∀ a, packet F p (.inr (.inr a)) = zero) :
    ∃ z, ∀ i ∉ touched F, effective (packet F p) b s i = z ∧ endGate (packet F p) i = zero := by
  obtain ⟨v, hv⟩ := enabled_support F p b hF
  let d := packet F p
  let t := majority (raw d b (s 0)) (raw d b (s 1)) (raw d b (s 2))
  refine ⟨v && t, fun i hi => ⟨?_, h (.inr i)⟩⟩
  unfold effective
  rw [vote_agrees _ _ _ h]
  change (cat d b i && t) = (v && t)
  by_cases ht : t = true
  · have he : ∃ j, raw d b j = true := by
      unfold t majority at ht
      split at ht
      · exact ⟨s 0, ht⟩
      · exact ⟨s 2, ht⟩
    obtain ⟨j, hj⟩ := he
    exact congrArg (· && t) (hv j hj i hi)
  · simp [Bool.eq_false_iff.mpr ht]

/-- Row and site charged by a single downstream fault. A persistent
row shift costs no exceptional data site when the voters are clean. -/
def row : Voting n ⊕ Site n → Fin 3
  | .inl (.inl (r, _)) => r
  | _ => 0

def privateSite : Voting n ⊕ Site n → Site n
  | .inl (.inr (i, _)) => i
  | .inr i => i
  | _ => 0

theorem tail_only (F : Finset (Gate n m)) (p : Device n m) (b : Bool) (s : Pick m)
    (hF : F.card ≤ 1) (a : Voting n ⊕ Site n) (ha : Sum.inr (.inr a) ∈ F)
    (i : Site n) (hi : i ≠ privateSite a) :
    effective (packet F p) b s i = b ∧ endGate (packet F p) i = zero := by
  let d := packet F p
  have elsewhere (g : Gate n m) (h : g ≠ .inr (.inr a)) : d g = zero := by
    have hg : g ∉ F := fun hm => h (card_le_one_iff.mp hF hm ha)
    simp [d, packet, hg]
  have hp (x : Prep n) : d (.inl x) = zero := elsewhere _ (by simp)
  have ht (x : Test n m) : tests d x = zero := elsewhere _ (by simp)
  have hv : vote d b s i = true := by
    refine vote_one_row _ _ _ (fun j => raw_quiet _ j hp ht) (row a) ?_ ?_
    · intro r hr c
      refine elsewhere _ (fun he => hr ?_)
      have he' := Sum.inr.inj (Sum.inr.inj he)
      rw [← he']
      rfl
    · intro c
      refine elsewhere _ (fun he => hi ?_)
      have he' := Sum.inr.inj (Sum.inr.inj he)
      rw [← he']
      rfl
  constructor
  · change (cat d b i && vote d b s i) = b
    rw [cat_quiet b hp ht, hv, Bool.and_true]
  · refine elsewhere _ (fun he => hi ?_)
    have he' := Sum.inr.inj (Sum.inr.inj he)
    rw [← he']
    rfl

/-- The fault set is one draw across preparation, both passes, AND gates,
private rechecks and data ports. The same exceptional set works for both
Hadamard terms, even for different local packets in each path. -/
theorem private_support (F : Finset (Gate n m)) (s : Pick m) (hF : F.card ≤ 1) :
    ∃ D : Finset (Site n), D.card ≤ 2 * F.card ∧
      ∀ (p : Device n m) (b : Bool), ∃ z, ∀ i ∉ D,
        effective (packet F p) b s i = z ∧ endGate (packet F p) i = zero := by
  by_cases h : ∀ a : Voting n ⊕ Site n, Sum.inr (.inr a) ∉ F
  · refine ⟨touched F, (touched_card F).trans_eq (Nat.mul_comm _ _), fun p b =>
      front_only F p b s hF (fun a => ?_)⟩
    simp [packet, h a]
  · obtain ⟨a, ha⟩ := not_forall.mp h
    have hm := Classical.not_not.mp ha
    refine ⟨{privateSite a}, ?_, fun p b => ⟨b, fun i hi =>
      tail_only F p b s hF a hm i (by simpa using hi)⟩⟩
    have hn := card_pos.mpr (show F.Nonempty from ⟨_, hm⟩)
    rw [card_singleton]
    omega

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.Paper
