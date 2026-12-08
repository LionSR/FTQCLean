/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.LocalStochastic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Right-to-left ownership of overlapping extended rectangles

A strip of `n` gates has `n + 1` indexed EC boundaries. Rectangle `i` reads
its leading boundary, its gate and its trailing boundary. A flagged successor
claims the common boundary before the predecessor counts its faults.
-/

open Finset

namespace ExRecStrip

variable {E G : Type*} [DecidableEq E] [Fintype E] [DecidableEq G] [Fintype G] {n : ℕ}

/-- An address is either a location within an indexed EC or within an indexed gate. -/
abbrev Site (E G : Type*) (n : ℕ) := (Fin (n + 1) × E) ⊕ (Fin n × G)

def ec (k : Fin (n + 1)) : Finset (Site E G n) :=
  ({k} ×ˢ univ).map Function.Embedding.inl

def gate (i : Fin n) : Finset (Site E G n) :=
  ({i} ×ˢ univ).map Function.Embedding.inr

/-- Truncation removes only the trailing EC. -/
def region (i : Fin n) (cut : Bool) : Finset (Site E G n) :=
  (ec i.castSucc ∪ gate i) ∪ if cut then ∅ else ec i.succ

@[simp] theorem ec_mem (k : Fin (n + 1)) (e : E) (i : Fin n) (b : Bool) :
    Sum.inl (k, e) ∈ region (G := G) i b ↔
      k.val = i.val ∨ b = false ∧ k.val = i.val + 1 := by
  cases b <;> simp [region, ec, gate, Fin.ext_iff] <;> omega

@[simp] theorem gate_mem (j : Fin n) (g : G) (i : Fin n) (b : Bool) :
    Sum.inr (j, g) ∈ region (E := E) i b ↔ j = i := by
  cases b <;> simp [region, ec, gate, eq_comm]

theorem truncated_subset (i : Fin n) :
    region (E := E) (G := G) i true ⊆ region i false := by
  simpa only [region, Bool.false_eq_true, ite_false, ite_true, union_empty] using
    (subset_union_left (s₁ := ec (E := E) (G := G) i.castSucc ∪ gate i) (s₂ := ec i.succ))

/-- Test the immediate successor, returning false at the right endpoint. -/
def nextIn (B : Finset (Fin n)) (i : Fin n) : Bool :=
  if h : i.val + 1 < n then decide (⟨i.val + 1, h⟩ ∈ B) else false

theorem nextIn_at (B : Finset (Fin n)) {i j : Fin n} (h : j.val = i.val + 1) :
    nextIn B i = decide (j ∈ B) := by
  have hn : i.val + 1 < n := h ▸ j.isLt
  simp [nextIn, hn, show (⟨i.val + 1, hn⟩ : Fin n) = j by ext; exact h.symm]

theorem nextIn_last (B : Finset (Fin (n + 1))) : nextIn B (Fin.last n) = false := by
  simp [nextIn]

/-- Count only the addresses actually present on the path. Evaluating the scan
on sparse fault paths does not require enumerating an entire EC boundary. -/
def faultsIn (Φ : Finset (Site E G n)) (i : Fin n) (cut : Bool) : Finset (Site E G n) :=
  Φ.filter fun a => (match a with
    | .inl (k, _) => decide (k.val = i.val ∨ cut = false ∧ k.val = i.val + 1)
    | .inr (j, _) => decide (j = i)) = true

theorem faultsIn_eq (Φ : Finset (Site E G n)) (i : Fin n) (cut : Bool) :
    faultsIn Φ i cut = Φ ∩ region i cut := by
  ext a
  rcases a with ⟨k, e⟩ | ⟨k, g⟩ <;> simp [faultsIn]

/-- Compute the flag using the already classified successor. -/
def flagAt (Φ : Finset (Site E G n)) (i : Fin n) : Bool :=
  let cut := if h : i.val + 1 < n then flagAt Φ ⟨i.val + 1, h⟩ else false
  decide (2 ≤ (faultsIn Φ i cut).card)
termination_by n - i.val
decreasing_by have := i.isLt; simp_wf; omega

def bad (Φ : Finset (Site E G n)) : Finset (Fin n) :=
  univ.filter fun i => flagAt Φ i

omit [DecidableEq E] [Fintype E] [DecidableEq G] [Fintype G] in
@[simp] theorem mem_bad (Φ : Finset (Site E G n)) (i : Fin n) :
    i ∈ bad Φ ↔ flagAt Φ i = true := by simp [bad]

/-- Fixed-point equation of the backward scan, including the final full rectangle. -/
theorem flag_rule (Φ : Finset (Site E G n)) (i : Fin n) :
    i ∈ bad Φ ↔ 2 ≤ (Φ ∩ region i (nextIn (bad Φ) i)).card := by
  rw [mem_bad, flagAt.eq_def]
  simp [faultsIn_eq, nextIn, mem_bad]

/-- The local rule uniquely determines the entire flag set, starting at the
right endpoint. This also gives a way to verify alternative implementations of the scan. -/
theorem eq_bad_of_rule (Φ : Finset (Site E G n)) (B : Finset (Fin n))
    (rule : ∀ i, i ∈ B ↔ 2 ≤ (Φ ∩ region i (nextIn B i)).card) : B = bad Φ := by
  let rec agree (i : Fin n) : i ∈ B ↔ i ∈ bad Φ := by
    have same : nextIn B i = nextIn (bad Φ) i := by
      unfold nextIn
      split
      · rename_i hi
        simp only [agree ⟨i.val + 1, hi⟩]
      · rfl
    rw [rule i, flag_rule, same]
  termination_by n - i.val
  decreasing_by have := i.isLt; simp_wf; omega
  exact Finset.ext agree

/-- For selected rectangles, the search region drops precisely the boundaries
claimed by selected successors. It may enlarge the region the scan counted. -/
theorem retained_subset {Φ : Finset (Site E G n)} {T : Finset (Fin n)}
    (h : T ⊆ bad Φ) (i : Fin n) :
    region (E := E) (G := G) i (nextIn (bad Φ) i) ⊆ region i (nextIn T i) := by
  unfold nextIn
  split
  · rename_i hi
    by_cases ht : (⟨i.val + 1, hi⟩ : Fin n) ∈ T
    · simp [ht, h ht]
    · by_cases hb : (⟨i.val + 1, hi⟩ : Fin n) ∈ bad Φ <;> simp [ht, hb, truncated_subset]
  · exact Subset.rfl

/-- Disjointness for every pair of distinct selected rectangles anywhere on the strip. -/
theorem regions_disjoint (T : Finset (Fin n)) {i j : Fin n} (hi : i ∈ T) (hj : j ∈ T)
    (hne : i ≠ j) : Disjoint (region (E := E) (G := G) i (nextIn T i))
      (region j (nextIn T j)) := by
  rw [disjoint_left]
  rintro (⟨k, e⟩ | ⟨k, g⟩) hx hy
  · simp only [ec_mem] at hx hy
    have ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases hx with hx | ⟨bi, hx⟩ <;> rcases hy with hy | ⟨bj, hy⟩
    · omega
    · have := nextIn_at T (show i.val = j.val + 1 by omega)
      simp_all
    · have := nextIn_at T (show j.val = i.val + 1 by omega)
      simp_all
    · omega
  · exact hne ((gate_mem _ _ _ _).mp hx ▸ (gate_mem _ _ _ _).mp hy)

/-- Ownership also assigns every unused EC to an adjacent rectangle. A flagged
rectangle owns its leading EC, while the first and last boundaries have a single
neighbor. For an empty strip there is one boundary and no owner. -/
def owns (T : Finset (Fin n)) (i : Fin n) : Site E G n → Prop
  | .inr (j, _) => j = i
  | .inl (k, _) => (k.val = i.val ∧ (i.val = 0 ∨ i ∈ T)) ∨
      (k.val = i.val + 1 ∧ nextIn T i = false)

theorem owns_selected (T : Finset (Fin n)) {i : Fin n} (hi : i ∈ T) (a : Site E G n) :
    owns T i a ↔ a ∈ region i (nextIn T i) := by
  rcases a with ⟨k, e⟩ | ⟨j, g⟩ <;> simp [owns, hi, and_comm]

omit [DecidableEq E] [Fintype E] [DecidableEq G] [Fintype G] in
theorem unique_owner (hn : 0 < n) (T : Finset (Fin n)) (a : Site E G n) :
    ∃! i, owns T i a := by
  rcases a with ⟨k, e⟩ | ⟨j, g⟩
  · by_cases hk : k.val = 0
    · refine ⟨⟨0, hn⟩, Or.inl ⟨hk, Or.inl rfl⟩, ?_⟩
      rintro i (⟨hi, _⟩ | ⟨hi, _⟩)
      · exact Fin.ext (hi.symm.trans hk)
      · omega
    have prevLt : k.val - 1 < n := by have := k.isLt; omega
    let prev : Fin n := ⟨k.val - 1, prevLt⟩
    have step : k.val = prev.val + 1 := by dsimp [prev]; omega
    by_cases inside : k.val < n
    · let curr : Fin n := ⟨k.val, inside⟩
      have succTest := nextIn_at T (i := prev) (j := curr) step
      by_cases sel : curr ∈ T
      · refine ⟨curr, Or.inl ⟨rfl, Or.inr sel⟩, ?_⟩
        rintro i (⟨hi, _⟩ | ⟨hi, cut⟩)
        · exact Fin.ext hi.symm
        · have equal : i = prev := Fin.ext (by omega)
          simp_all
      · refine ⟨prev, Or.inr ⟨step, by simpa [sel] using succTest⟩, ?_⟩
        rintro i (⟨hi, h0 | hs⟩ | ⟨hi, _⟩)
        · omega
        · exact (sel ((show i = curr from Fin.ext hi.symm) ▸ hs)).elim
        · exact Fin.ext (by omega)
    · have last : nextIn T prev = false := by simp [nextIn, ← step, inside]
      refine ⟨prev, Or.inr ⟨step, last⟩, ?_⟩
      rintro i (⟨hi, _⟩ | ⟨hi, _⟩)
      · exact (inside (hi ▸ i.isLt)).elim
      · exact Fin.ext (by omega)
  · exact ⟨j, rfl, fun _ h => h.symm⟩

/-- Full rectangles at consecutive gate indices share exactly the intervening EC. -/
theorem adjacent_inter {i j : Fin n} (h : j.val = i.val + 1) :
    region (E := E) (G := G) i false ∩ region j false = ec j.castSucc := by
  ext a
  rcases a with ⟨k, e⟩ | ⟨k, g⟩
  · simp [ec, Fin.ext_iff]; omega
  · simp [ec, Fin.ext_iff]; omega

/-- Nonconsecutive full rectangles have no common address. -/
theorem distant_disjoint {i j : Fin n} (h : i.val + 1 < j.val) :
    Disjoint (region (E := E) (G := G) i false) (region j false) := by
  rw [disjoint_left]
  rintro (⟨k, e⟩ | ⟨k, g⟩) hx hy <;> simp_all [Fin.ext_iff]; omega

theorem region_card (i : Fin n) (cut : Bool) :
    (region (E := E) (G := G) i cut).card =
      Fintype.card E + Fintype.card G + (if cut then 0 else Fintype.card E) := by
  have d : Disjoint (ec (E := E) (G := G) i.castSucc) (gate i) :=
    disjoint_map_inl_map_inr _ _
  have e : Disjoint (ec (E := E) (G := G) i.castSucc ∪ gate i) (ec i.succ) := by
    rw [disjoint_left]
    rintro (⟨k, x⟩ | ⟨k, g⟩) hx hy <;> simp_all [ec, gate, Fin.ext_iff]
  cases cut <;> simp only [region, Bool.false_eq_true, ite_false, ite_true, union_empty,
    card_union_of_disjoint e, card_union_of_disjoint d] <;> simp [ec, gate]

theorem site_count (E G : Type*) [Fintype E] [Fintype G] (n : ℕ) :
    Fintype.card (Site E G n) = (n + 1) * Fintype.card E + n * Fintype.card G := by
  simp [Site, Fintype.card_sum, Fintype.card_prod]

end ExRecStrip
