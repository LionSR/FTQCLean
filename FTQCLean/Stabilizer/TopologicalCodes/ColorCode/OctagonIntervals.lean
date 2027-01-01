/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TopologicalCodes.ColorCode

/-!
# Laminar intervals of odd content

Let `S` be a set of `2 e + 1` points of `{0, …, 2 k}`. We construct at least `k - e` intervals
`[α, β]` with integer end points, one of them odd and in `{1, …, 2 k - 1}` and the other even, such
that each interval contains an odd number of points of `S` and any two intervals are disjoint or
nested without a common end point (`OctagonCode.exists_intervals`). The even end point may lie
outside `{0, …, 2 k}`. The distance of the triangular `4.8.8` color codes follows from this
statement, see `FTQCLean.Stabilizer.TopologicalCodes.ColorCode.OctagonDistance`.

The intervals are the pairs of a stack matching. Read the points `0, 1, …, 2 k`. A point with an
even number of points of `S` before it opens an interval, a point with an odd number of points of
`S` both before it and up to it closes one, and the remaining points are left out. A closing point
is matched with the last open point of the other parity, and the open points passed over are lost.
Each loss of an odd point is caused by one of the points left out (`OctagonCode.defects`), and there
are `e` of them.

## Main definitions

* `OctagonCode.pre`: the parity of the number of points of `S` before a point.
* `OctagonCode.Sep`, `OctagonCode.Good`: the conditions on the intervals.

## Main statements

* `OctagonCode.exists_intervals`.
-/

namespace OctagonCode

/-- The parity of the number of points of `S` before `n`. -/
def pre (s : ℕ → F2) (n : ℕ) : F2 := ∑ i ∈ Finset.range n, s i

theorem pre_succ (s : ℕ → F2) (n : ℕ) : pre s (n + 1) = pre s n + s n :=
  Finset.sum_range_succ s n

/-- Two intervals are disjoint, or nested without a common end point. -/
def Sep (a b : ℤ × ℤ) : Prop :=
  (a.1 < b.1 ∧ b.2 < a.2) ∨ (b.1 < a.1 ∧ a.2 < b.2) ∨ a.2 < b.1 ∨ b.2 < a.1

/-- The interval `[α, β]` has an odd number of points of `S`, end points of different parity, and
its odd end point lies in `{1, …, 2 k - 1}`. -/
def Good (s : ℕ → F2) (k : ℕ) (a : ℤ × ℤ) : Prop :=
  a.1 < a.2 ∧ pre s (a.2 + 1).toNat = pre s a.1.toNat + 1 ∧
    ((Even a.1 ∧ Odd a.2 ∧ 1 ≤ a.2 ∧ a.2 < 2 * k) ∨ (Odd a.1 ∧ Even a.2 ∧ 1 ≤ a.1 ∧ a.1 < 2 * k))

/-- The number of odd open points that will be lost. -/
def defects : ℕ → List ℕ → ℕ
  | _, [] => 0
  | n, p :: σ => (if p % 2 = 1 ∧ n % 2 = 1 then 1 else 0) + defects p σ

theorem defects_congr {n n' : ℕ} (h : n % 2 = n' % 2) (σ : List ℕ) :
    defects n σ = defects n' σ := by
  cases σ with
  | nil => rfl
  | cons p σ => rw [defects, defects, h]

/-- The number of odd points in a list. -/
def odds (σ : List ℕ) : ℕ := σ.countP (· % 2 = 1)

theorem odds_cons (p : ℕ) (σ : List ℕ) : odds (p :: σ) = odds σ + if p % 2 = 1 then 1 else 0 := by
  rw [odds, List.countP_cons, odds]
  simp

/-- The state of the matching after the points before `n`: the open points `σ`, the last one first,
the intervals `F`, and the number `c` of even points below `0` that are used. -/
structure State (s : ℕ → F2) (k n : ℕ) (σ : List ℕ) (F : List (ℤ × ℤ)) (c : ℕ) : Prop where
  lt : ∀ p ∈ σ, p < n
  sorted : σ.Pairwise (· > ·)
  isOpen : ∀ p ∈ σ, pre s p = 0
  good : ∀ a ∈ F, Good s k a
  sep : F.Pairwise Sep
  right : ∀ a ∈ F, a.2 < n
  left : ∀ a ∈ F, -(2 * c : ℤ) ≤ a.1
  avoid : ∀ a ∈ F, ∀ p ∈ σ, (p : ℤ) < a.1 ∨ a.2 < p

variable {s : ℕ → F2} {k n : ℕ} {σ : List ℕ} {F : List (ℤ × ℤ)} {c : ℕ}

theorem State.tail {p : ℕ} (h : State s k n (p :: σ) F c) : State s k n σ F c where
  lt q hq := h.lt q (List.mem_cons_of_mem _ hq)
  sorted := (List.pairwise_cons.1 h.sorted).2
  isOpen q hq := h.isOpen q (List.mem_cons_of_mem _ hq)
  good := h.good
  sep := h.sep
  right := h.right
  left := h.left
  avoid a ha q hq := h.avoid a ha q (List.mem_cons_of_mem _ hq)

theorem State.succ (h : State s k n σ F c) : State s k (n + 1) σ F c where
  lt p hp := (h.lt p hp).trans (Nat.lt_succ_self n)
  sorted := h.sorted
  isOpen := h.isOpen
  good := h.good
  sep := h.sep
  right a ha := by have := h.right a ha; push_cast; omega
  left := h.left
  avoid := h.avoid

theorem State.push (h : State s k n σ F c) (hn : pre s n = 0) :
    State s k (n + 1) (n :: σ) F c where
  lt p hp := by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Nat.lt_succ_self _
    · exact (h.lt p hp).trans (Nat.lt_succ_self n)
  sorted := List.pairwise_cons.2 ⟨fun p hp => h.lt p hp, h.sorted⟩
  isOpen p hp := by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hn
    · exact h.isOpen p hp
  good := h.good
  sep := h.sep
  right := h.succ.right
  left := h.left
  avoid a ha p hp := by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Or.inr (h.right a ha)
    · exact h.avoid a ha p hp

/-- The last open point `p` is matched with `β`. -/
theorem State.close {p β n' : ℕ} (h : State s k n (p :: σ) F c) (hβ : n ≤ β) (hn' : β < n')
    (hg : Good s k (p, β)) : State s k n' σ ((↑p, ↑β) :: F) c where
  lt q hq := (h.tail.lt q hq).trans (lt_of_le_of_lt hβ hn')
  sorted := h.tail.sorted
  isOpen := h.tail.isOpen
  good a ha := by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hg
    · exact h.good a ha
  sep := by
    refine List.pairwise_cons.2 ⟨fun a ha => ?_, h.sep⟩
    have h1 := h.right a ha
    rcases h.avoid a ha p List.mem_cons_self with h2 | h2
    · exact Or.inl ⟨h2, by dsimp only; omega⟩
    · exact Or.inr (Or.inr (Or.inr h2))
  right a ha := by
    rcases List.mem_cons.1 ha with rfl | ha
    · dsimp only; omega
    · have := h.right a ha; omega
  left a ha := by
    rcases List.mem_cons.1 ha with rfl | ha
    · dsimp only; omega
    · exact h.left a ha
  avoid a ha q hq := by
    rcases List.mem_cons.1 ha with rfl | ha
    · have : q < p := (List.pairwise_cons.1 h.sorted).1 q hq
      exact Or.inl (by dsimp only; omega)
    · exact h.tail.avoid a ha q hq

/-- With no open point left, an odd closing point is matched with a new even point below `0`. -/
theorem State.fresh (h : State s k n [] F c) (hn : n % 2 = 1) (hnk : n < 2 * k)
    (hpre : pre s (n + 1) = 1) : State s k (n + 1) [] ((-(2 * (c + 1) : ℤ), ↑n) :: F) (c + 1) where
  lt p hp := absurd hp List.not_mem_nil
  sorted := List.Pairwise.nil
  isOpen p hp := absurd hp List.not_mem_nil
  good a ha := by
    rcases List.mem_cons.1 ha with rfl | ha
    · refine ⟨by dsimp only; omega, ?_, Or.inl ⟨?_, ?_, by dsimp only; omega, by dsimp only; omega⟩⟩
      · have h1 : ((n : ℤ) + 1).toNat = n + 1 := by omega
        have h2 : (-(2 * (c + 1) : ℤ)).toNat = 0 := by omega
        dsimp only
        rw [h1, h2, hpre]
        simp [pre]
      · exact ⟨-(c + 1), by dsimp only; ring⟩
      · exact ⟨n / 2, by dsimp only; omega⟩
    · exact h.good a ha
  sep := by
    refine List.pairwise_cons.2 ⟨fun a ha => ?_, h.sep⟩
    have h1 := h.right a ha
    have h2 := h.left a ha
    exact Or.inl ⟨by dsimp only; omega, h1⟩
  right a ha := by
    rcases List.mem_cons.1 ha with rfl | ha
    · dsimp only; omega
    · have := h.right a ha; omega
  left a ha := by
    rcases List.mem_cons.1 ha with rfl | ha
    · push_cast; exact le_rfl
    · have := h.left a ha; push_cast; omega
  avoid _ _ p hp := absurd hp List.not_mem_nil

/-- A closing point. -/
theorem State.closing (hn : pre s n = 1) (hs : s n = 0) (hnk : n ≤ 2 * k) {e : ℕ} :
    ∀ {σ : List ℕ}, State s k n σ F c → n / 2 + defects n σ ≤ F.length + odds σ + e →
      ∃ σ' F' c', State s k (n + 1) σ' F' c' ∧
        (n + 1) / 2 + defects (n + 1) σ' ≤ F'.length + odds σ' + e := by
  have hpre : pre s (n + 1) = 1 := by rw [pre_succ, hn, hs, add_zero]
  intro σ
  induction σ with
  | nil =>
    intro h hle
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · refine ⟨[], F, c, h.succ, ?_⟩
      simp only [defects] at hle ⊢
      omega
    · refine ⟨[], _, c + 1, h.fresh h1 (by omega) hpre, ?_⟩
      simp only [defects, List.length_cons] at hle ⊢
      omega
  | cons p σ ih =>
    intro h hle
    rw [defects, odds_cons] at hle
    by_cases hp : p % 2 = n % 2
    · -- the open point is lost
      refine ih h.tail ?_
      rw [defects_congr hp σ] at hle
      split_ifs at hle <;> omega
    · refine ⟨σ, _, c, h.close le_rfl (Nat.lt_succ_self n) ?_, ?_⟩
      · have hlt := h.lt p List.mem_cons_self
        have hp0 := h.isOpen p List.mem_cons_self
        refine ⟨by dsimp only; omega, ?_, ?_⟩
        · have h1 : ((n : ℤ) + 1).toNat = n + 1 := by omega
          dsimp only
          rw [h1, Int.toNat_natCast, hpre, hp0, zero_add]
        · rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
          · exact Or.inr ⟨⟨p / 2, by dsimp only; omega⟩, ⟨n / 2, by dsimp only; omega⟩,
              by dsimp only; omega, by dsimp only; omega⟩
          · exact Or.inl ⟨⟨p / 2, by dsimp only; omega⟩, ⟨n / 2, by dsimp only; omega⟩,
              by dsimp only; omega, by dsimp only; omega⟩
      · rw [defects_congr (n' := p) (by omega) σ, List.length_cons]
        split_ifs at hle <;> omega

/-- The points left out: the points of `S` with an odd number of points of `S` before them. -/
def skipped (s : ℕ → F2) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => pre s i = 1 ∧ s i = 1).card

theorem skipped_succ (s : ℕ → F2) (n : ℕ) :
    skipped s (n + 1) = skipped s n + if pre s n = 1 ∧ s n = 1 then 1 else 0 := by
  rw [skipped, Finset.range_add_one, Finset.filter_insert, skipped]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- The matching of the points before `n`. -/
theorem exists_state (s : ℕ → F2) (k : ℕ) : ∀ n ≤ 2 * k + 1, ∃ σ F c, State s k n σ F c ∧
    n / 2 + defects n σ ≤ F.length + odds σ + skipped s n := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨[], [], 0, ⟨by simp, List.Pairwise.nil, by simp, by simp, List.Pairwise.nil, by simp,
      by simp, by simp⟩, by simp [defects]⟩
  | succ n ih =>
    intro hn
    obtain ⟨σ, F, c, h, hle⟩ := ih (by omega)
    rw [skipped_succ]
    rcases F2.eq_zero_or_eq_one (pre s n) with h0 | h1
    · refine ⟨n :: σ, F, c, h.push h0, ?_⟩
      have hno : ¬ (pre s n = 1 ∧ s n = 1) := fun hc => zero_ne_one (h0.symm.trans hc.1)
      rw [ite_eq_right hno, defects, odds_cons, ite_eq_right (by omega)]
      split_ifs <;> omega
    · rcases F2.eq_zero_or_eq_one (s n) with hs | hs
      · have hno : ¬ (pre s n = 1 ∧ s n = 1) := fun hc => zero_ne_one (hs.symm.trans hc.2)
        rw [ite_eq_right hno, add_zero]
        exact h.closing h1 hs (by omega) hle
      · refine ⟨σ, F, c, h.succ, ?_⟩
        rw [ite_eq_left ⟨h1, hs⟩]
        cases σ with
        | nil => simp only [defects] at hle ⊢; omega
        | cons p σ =>
          rw [defects] at hle ⊢
          split_ifs at hle ⊢ <;> omega

/-- At the end the odd open points are matched with even points above `2 k`. -/
theorem State.finish (hs : ∀ i, 2 * k < i → s i = 0) (htot : pre s (2 * k + 1) = 1) :
    ∀ {σ : List ℕ} {n : ℕ} {F : List (ℤ × ℤ)}, State s k n σ F c → n % 2 = 1 → 2 * k < n →
      (∀ p ∈ σ, p ≤ 2 * k) →
      ∃ F' : List (ℤ × ℤ), (∀ a ∈ F', Good s k a) ∧ F'.Pairwise Sep ∧
        F.length + odds σ ≤ F'.length := by
  have hall : ∀ m, 2 * k < m → pre s m = 1 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact htot
    | succ m hm ih => rw [pre_succ, ih, hs m hm, add_zero]
  intro σ
  induction σ with
  | nil => exact fun h _ _ _ => ⟨_, h.good, h.sep, by simp [odds]⟩
  | cons p σ ih =>
    intro n F h hn hkn hσ
    have hσ' := fun q hq => hσ q (List.mem_cons_of_mem _ hq)
    by_cases hp : p % 2 = 1
    · have hpk := hσ p List.mem_cons_self
      have hst : State s k (n + 2) σ ((↑p, ↑(n + 1)) :: F) c := by
        refine h.close (Nat.le_succ n) (Nat.lt_succ_self _) ⟨by dsimp only; omega, ?_, Or.inr
          ⟨⟨p / 2, by dsimp only; omega⟩, ⟨(n + 1) / 2, by dsimp only; omega⟩,
            by dsimp only; omega, by dsimp only; omega⟩⟩
        have h1 : (((n + 1 : ℕ) : ℤ) + 1).toNat = n + 2 := by omega
        dsimp only
        rw [h1, Int.toNat_natCast, hall _ (by omega), h.isOpen p List.mem_cons_self, zero_add]
      obtain ⟨F', h1, h2, h3⟩ := ih hst (by omega) (by omega) hσ'
      refine ⟨F', h1, h2, ?_⟩
      rw [odds_cons, ite_eq_left hp]
      rw [List.length_cons] at h3
      omega
    · obtain ⟨F', h1, h2, h3⟩ := ih h.tail hn hkn hσ'
      refine ⟨F', h1, h2, ?_⟩
      rw [odds_cons, ite_eq_right hp]
      omega

/-- The number of points of `S` before `n` is twice the number of points left out, plus the
parity. -/
theorem card_eq_skipped (s : ℕ → F2) (n : ℕ) :
    ((Finset.range n).filter fun i => s i = 1).card = 2 * skipped s n + (pre s n).val := by
  induction n with
  | zero =>
    simp only [skipped, pre, Finset.range_zero, Finset.filter_empty, Finset.card_empty,
      Finset.sum_empty]
    rfl
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, skipped_succ, pre_succ]
    rcases F2.eq_zero_or_eq_one (s n) with hs | hs <;>
      rcases F2.eq_zero_or_eq_one (pre s n) with hp | hp <;>
      simp [hs, hp, ih, show (1 : F2) + 1 = 0 from rfl, ZMod.val_one]
    omega

/-- **Laminar intervals of odd content.** If `S ⊆ {0, …, 2 k}` has an odd number of points, there
are at least `(2 k + 1 - |S|) / 2` good intervals, any two of which are separated. -/
theorem exists_intervals (s : ℕ → F2) (k : ℕ) (hs : ∀ i, 2 * k < i → s i = 0)
    (hodd : pre s (2 * k + 1) = 1) : ∃ F : List (ℤ × ℤ), (∀ a ∈ F, Good s k a) ∧ F.Pairwise Sep ∧
      2 * k + 1 ≤ 2 * F.length + ((Finset.range (2 * k + 1)).filter fun i => s i = 1).card := by
  obtain ⟨σ, F, c, h, hle⟩ := exists_state s k (2 * k + 1) le_rfl
  obtain ⟨F', h1, h2, h3⟩ := h.finish hs hodd (by omega) (by omega)
    fun p hp => Nat.lt_succ_iff.1 (h.lt p hp)
  refine ⟨F', h1, h2, ?_⟩
  rw [card_eq_skipped, hodd, ZMod.val_one]
  omega

end OctagonCode
