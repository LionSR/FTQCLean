/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Reduction.ExRecStrip

/-!
# EC edges in a topologically ordered circuit

An edge names one physical EC on one block wire. It is initial, terminal, or
shared by its producer and its strictly later consumer. Separate edges can
connect the same two vertices. A vertex always tests its inputs and gate,
but tests an output only if its consumer has not claimed it.
-/

open Finset

namespace ExRecWiring

inductive Link (n : ℕ)
  | initial (consumer : Fin n)
  | terminal (producer : Fin n)
  | shared (producer consumer : Fin n) (later : producer < consumer)
  deriving DecidableEq

variable {n : ℕ}

def Link.source : Link n → Option (Fin n)
  | .initial _ => none
  | .terminal i | .shared i _ _ => some i

def Link.target : Link n → Option (Fin n)
  | .initial j | .shared _ j _ => some j
  | .terminal _ => none

/-- Endpoint assignment for every EC, including those between two unflagged gates. -/
def Link.owner (B : Finset (Fin n)) : Link n → Fin n
  | .initial j => j
  | .terminal i => i
  | .shared i j _ => if j ∈ B then j else i

def Link.retained (B : Finset (Fin n)) (i : Fin n) : Link n → Bool
  | .initial j | .terminal j => decide (j = i)
  | .shared p c _ => decide (c = i ∨ p = i ∧ c ∉ B)

theorem Link.retained_iff (l : Link n) (B : Finset (Fin n)) (i : Fin n) :
    l.retained B i = true ↔ l.target = some i ∨
      l.source = some i ∧ ∀ j ∈ l.target, j ∉ B := by
  cases l <;> simp [retained, source, target]

theorem Link.retained_selected (l : Link n) {B : Finset (Fin n)} {i : Fin n} (hi : i ∈ B) :
    l.retained B i = true ↔ l.owner B = i := by
  cases l with
  | initial | terminal => simp [retained, owner]
  | shared p c _ =>
    by_cases hc : c ∈ B
    · simp [retained, owner, hc]
    · have ne : c ≠ i := fun eq => hc (eq ▸ hi)
      simp [retained, owner, hc, ne]

theorem Link.retained_congr (l : Link n) {B C : Finset (Fin n)} {i : Fin n}
    (above : ∀ j, i < j → (j ∈ B ↔ j ∈ C)) : l.retained B i = l.retained C i := by
  cases l with
  | initial | terminal => rfl
  | shared p c later =>
    by_cases hp : p = i
    · subst i
      simp [retained, above c later]
    · simp [retained, hp]

abbrev Site (Edge EC Gate : Type*) (n : ℕ) := (Edge × EC) ⊕ (Fin n × Gate)

variable {Edge EC Gate : Type*} (wire : Edge → Link n)

def owner (B : Finset (Fin n)) : Site Edge EC Gate n → Fin n
  | .inl (e, _) => (wire e).owner B
  | .inr (j, _) => j

/-- Incidence formulation of the ownership rule. Initial and terminal ECs
have one incident gate. A shared EC goes to its consumer exactly when flagged. -/
def owns (B : Finset (Fin n)) (i : Fin n) : Site Edge EC Gate n → Prop
  | .inr (j, _) => j = i
  | .inl (e, _) => match wire e with
    | .initial j | .terminal j => j = i
    | .shared p c _ => (c = i ∧ c ∈ B) ∨ (p = i ∧ c ∉ B)

theorem owns_iff (B : Finset (Fin n)) (i : Fin n) (x : Site Edge EC Gate n) :
    owns wire B i x ↔ owner wire B x = i := by
  rcases x with ⟨e, a⟩ | ⟨j, g⟩
  · cases h : wire e with
    | initial | terminal => simp [owns, owner, h, Link.owner]
    | shared p c _ => by_cases hc : c ∈ B <;> simp [owns, owner, h, Link.owner, hc]
  · rfl

theorem unique_owner (B : Finset (Fin n)) (x : Site Edge EC Gate n) :
    ∃! i, owns wire B i x :=
  ⟨owner wire B x, (owns_iff wire B _ x).mpr rfl, fun i hi => ((owns_iff wire B i x).mp hi).symm⟩

def retained (B : Finset (Fin n)) (i : Fin n) : Site Edge EC Gate n → Bool
  | .inl (e, _) => (wire e).retained B i
  | .inr (j, _) => decide (j = i)

section Regions

variable [Fintype Edge] [Fintype EC] [Fintype Gate]

def region (B : Finset (Fin n)) (i : Fin n) : Finset (Site Edge EC Gate n) :=
  univ.filter (retained wire B i ·)

@[simp] theorem mem_region (B : Finset (Fin n)) (i : Fin n) (x : Site Edge EC Gate n) :
    x ∈ region wire B i ↔ retained wire B i x = true :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem selected_region {B : Finset (Fin n)} {i : Fin n} (hi : i ∈ B)
    (x : Site Edge EC Gate n) : x ∈ region wire B i ↔ owner wire B x = i := by
  cases x with
  | inl x => simpa only [mem_region, retained, owner] using (wire x.1).retained_selected hi
  | inr x => simp [retained, owner]

theorem regions_disjoint (B : Finset (Fin n)) {i j : Fin n} (hi : i ∈ B) (hj : j ∈ B)
    (hne : i ≠ j) : Disjoint (region (EC := EC) (Gate := Gate) wire B i) (region wire B j) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact hne (((selected_region wire hi x).mp hx).symm.trans ((selected_region wire hj x).mp hy))

theorem region_antitone {B C : Finset (Fin n)} (sub : B ⊆ C) (i : Fin n) :
    region (EC := EC) (Gate := Gate) wire C i ⊆ region wire B i := by
  rintro (⟨e, a⟩ | ⟨j, g⟩) h
  · simp only [mem_region, retained, Link.retained_iff] at h ⊢
    exact h.imp_right fun ⟨p, hc⟩ => ⟨p, fun j hj hb => hc j hj (sub hb)⟩
  · simpa only [mem_region, retained] using h

end Regions

/-- Sparse evaluation of the retained fault set, including gate locations. -/
def faultsIn (Φ : Finset (Site Edge EC Gate n)) (B : Finset (Fin n)) (i : Fin n) :=
  Φ.filter (retained wire B i ·)

theorem faultsIn_congr (Φ : Finset (Site Edge EC Gate n)) {B C : Finset (Fin n)} {i : Fin n}
    (above : ∀ j, i < j → (j ∈ B ↔ j ∈ C)) : faultsIn wire Φ B i = faultsIn wire Φ C i := by
  apply filter_congr
  rintro (⟨e, a⟩ | ⟨j, g⟩) _
  · rw [retained, retained, (wire e).retained_congr above]
  · rfl

theorem faultsIn_eq [Fintype Edge] [Fintype EC] [Fintype Gate]
    [DecidableEq Edge] [DecidableEq EC] [DecidableEq Gate]
    (Φ : Finset (Site Edge EC Gate n)) (B : Finset (Fin n)) (i : Fin n) :
    faultsIn wire Φ B i = Φ ∩ region wire B i := by
  ext x
  simp [faultsIn]

/-- Count the full input ECs, gate and retained output ECs of the next vertex. -/
def step (Φ : Finset (Site Edge EC Gate n)) (i : Fin n) (B : Finset (Fin n)) :=
  if 2 ≤ (faultsIn wire Φ B i).card then insert i B else B

private theorem mem_step (Φ : Finset (Site Edge EC Gate n)) (i j : Fin n) (B : Finset (Fin n)) :
    j ∈ step wire Φ i B ↔ j ∈ B ∨ j = i ∧ 2 ≤ (faultsIn wire Φ B i).card := by
  by_cases h : 2 ≤ (faultsIn wire Φ B i).card <;> simp [step, h, or_comm]

/-- One reverse pass. Each gate decision uses the already computed suffix. -/
def scan (Φ : Finset (Site Edge EC Gate n)) (k : ℕ) : Finset (Fin n) :=
  if h : k < n then step wire Φ ⟨k, h⟩ (scan Φ (k + 1)) else ∅
termination_by n - k

abbrev bad (Φ : Finset (Site Edge EC Gate n)) := scan wire Φ 0

private theorem scan_spec (Φ : Finset (Site Edge EC Gate n)) (k : ℕ) :
    (∀ i ∈ scan wire Φ k, k ≤ i.val) ∧
    ∀ i : Fin n, k ≤ i.val →
      (i ∈ scan wire Φ k ↔ 2 ≤ (faultsIn wire Φ (scan wire Φ k) i).card) := by
  rw [scan.eq_def]
  split
  next h =>
    let v : Fin n := ⟨k, h⟩
    let B := scan wire Φ (k + 1)
    obtain ⟨bound, rule⟩ := scan_spec Φ (k + 1)
    have later {i : Fin n} (hi : k ≤ i.val) :
        faultsIn wire Φ (step wire Φ v B) i = faultsIn wire Φ B i := by
      apply faultsIn_congr
      intro j hj
      have ne : j ≠ v := fun e => by subst j; exact (Nat.not_lt_of_ge hi) hj
      simp [mem_step, ne]
    constructor
    · intro i hi
      rcases (mem_step ..).mp hi with old | ⟨rfl, _⟩
      · exact Nat.le_trans (Nat.le_succ _) (bound _ old)
      · exact le_rfl
    · intro i hi
      rw [later hi, mem_step]
      by_cases e : i = v
      · subst i
        have absent : v ∉ B := fun hv => Nat.not_succ_le_self k (bound _ hv)
        change (v ∈ B ∨ v = v ∧ _) ↔ _
        simp only [absent, false_or, true_and, eq_self]
        rfl
      · have lt : k < i.val := by
          have ne : i.val ≠ k := fun eq => e (Fin.ext eq)
          omega
        change (i ∈ B ∨ i = v ∧ _) ↔ _
        simpa only [e, false_and, or_false] using rule i lt
  next h =>
    constructor
    · simp
    · intro i hi
      exact (h (hi.trans_lt i.isLt)).elim
termination_by n - k

theorem flag_rule [Fintype Edge] [Fintype EC] [Fintype Gate]
    [DecidableEq Edge] [DecidableEq EC] [DecidableEq Gate]
    (Φ : Finset (Site Edge EC Gate n)) (i : Fin n) :
    i ∈ bad wire Φ ↔ 2 ≤ (Φ ∩ region wire (bad wire Φ) i).card := by
  rw [← faultsIn_eq]
  exact (scan_spec wire Φ 0).2 i (Nat.zero_le _)

/-- The chronological flag equations uniquely determine the whole computed set. -/
theorem eq_bad_of_rule (Φ : Finset (Site Edge EC Gate n)) (B : Finset (Fin n))
    (rule : ∀ i, i ∈ B ↔ 2 ≤ (faultsIn wire Φ B i).card) : B = bad wire Φ := by
  let rec agree (i : Fin n) : i ∈ B ↔ i ∈ bad wire Φ := by
    have same : faultsIn wire Φ B i = faultsIn wire Φ (bad wire Φ) i :=
      faultsIn_congr wire Φ fun j _ => agree j
    rw [rule i, same, ← (scan_spec wire Φ 0).2 i (Nat.zero_le _)]
  termination_by n - i.val
  decreasing_by have := i.isLt; omega
  exact Finset.ext agree

/-- The nonempty serial strip as a block-wire graph. Its boundary indices are
unchanged, including the initial EC at zero and the terminal one at `n + 1`. -/
def stripLink (k : Fin (n + 2)) : Link (n + 1) :=
  if z : k.val = 0 then .initial 0
  else if h : k.val < n + 1 then
    .shared ⟨k.val - 1, by omega⟩ ⟨k.val, h⟩ (by change k.val - 1 < k.val; omega)
  else .terminal (Fin.last n)

private theorem strip_edge (k : Fin (n + 2)) (B : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    (stripLink k).retained B i = true ↔
      k.val = i.val ∨ ExRecStrip.nextIn B i = false ∧ k.val = i.val + 1 := by
  by_cases zero : k.val = 0
  · simp only [stripLink, dite_eq_left zero, Link.retained, decide_eq_true_eq, Fin.ext_iff]
    change 0 = i.val ↔ _
    omega
  by_cases active : k.val < n + 1
  · let j : Fin (n + 1) := ⟨k.val, active⟩
    have pred : k.val - 1 = i.val ↔ k.val = i.val + 1 := by omega
    simp only [stripLink, dite_eq_right zero, dite_eq_left active, Link.retained, decide_eq_true_eq,
      Fin.ext_iff]
    change (k.val = i.val ∨ k.val - 1 = i.val ∧ j ∉ B) ↔ _
    rw [pred]
    by_cases adj : k.val = i.val + 1
    · rw [ExRecStrip.nextIn_at B (j := j) adj]
      simp [adj]
    · simp [adj, j]
  · have last : k.val = n + 1 := by omega
    simp only [stripLink, dite_eq_right zero, dite_eq_right active, Link.retained,
      decide_eq_true_eq, Fin.ext_iff, Fin.val_last]
    by_cases h : n = i.val
    · have hn : ¬ i.val + 1 < n + 1 := by omega
      rw [show ExRecStrip.nextIn B i = false by simp only [ExRecStrip.nextIn, dite_eq_right hn]]
      simp [last, h]
    · have hi := i.isLt
      simp only [h, false_iff, not_or, not_and]
      omega

/-- On every nonempty unbranched strip the new scan returns exactly the old flags. -/
theorem strip_bad [Finite EC] [Finite Gate]
    (Φ : Finset (ExRecStrip.Site EC Gate (n + 1))) : bad stripLink Φ = ExRecStrip.bad Φ := by
  classical
  let := Fintype.ofFinite EC
  let := Fintype.ofFinite Gate
  symm
  apply eq_bad_of_rule
  intro i
  have eq : region (EC := EC) (Gate := Gate) stripLink (ExRecStrip.bad Φ) i =
      ExRecStrip.region i (ExRecStrip.nextIn (ExRecStrip.bad Φ) i) := by
    ext x
    rcases x with ⟨k, a⟩ | ⟨j, g⟩ <;> simp [retained, strip_edge]
  rw [ExRecStrip.flag_rule, faultsIn_eq, eq]

end ExRecWiring
