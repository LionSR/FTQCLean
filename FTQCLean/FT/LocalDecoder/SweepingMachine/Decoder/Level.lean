/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Latency.LocalMemory

/-!
# One level of the sweeping decoder

A cellular automaton on the ring `ℤ/L` for charges that are inserted at arbitrary sites and times
(the changes of the outcomes of a repetition code). It has a width `w`. A site holds at most one
charge, with its age, and at most one *carrier* with a parity.

* A charge of age at least `2w` that sees no charge within distance `w` on its left becomes a
  carrier. Sight travels to the right with speed one.
* A carrier moves one site to the right in every round, absorbs the charges that it meets, and stops
  after `w` steps. If its parity is then odd, it hands one charge to the next level.
* A charge that reaches the age `4w + 1` is handed to the next level where it is.

The rule is the same at all sites and in all rounds.

* `conservation`: charges are conserved.
* `cover`: all activity, and all charges handed on, are within `w` sites to the right and `5w + 1`
  rounds after an insertion.
* `Isolated.out_eq_zero`: an even number of charges inserted in a box of width and duration `w`,
  with no other insertion near, is removed, and nothing is handed to the next level. The leftmost
  charge sweeps up all others.
-/

open Finset

namespace LocalDecoder.Sweep

/-- The state of a site. -/
@[ext] structure Cell where
  /-- the charge -/
  q : F2
  /-- the age of the charge -/
  age : ℕ
  /-- there is a carrier -/
  on : Bool
  /-- the parity of the carrier -/
  b : F2
  /-- the number of steps of the carrier -/
  n : ℕ
  /-- the distance to a charge seen on the left -/
  g : ℕ
  /-- the charge handed to the next level in the last round -/
  o : F2

/-- The age of the charge after an insertion `a`. -/
def newAge (a : F2) (s : Cell) : ℕ := if a = 0 then s.age + 1 else 0

/-- The distance to a charge seen on the left, from the state of the left neighbour. -/
def look (l : Cell) : ℕ := if l.q = 1 then 1 else l.g + 1

/-- **The rule**: the new state from the insertion, the state and that of the left neighbour. -/
def next (w : ℕ) (a : F2) (s l : Cell) : Cell :=
  if l.on = true ∧ l.n < w then
    ⟨0, 0, true, l.b + s.q + a, l.n + 1, look l, if l.n + 1 = w then l.b + s.q + a else 0⟩
  else if s.q + a = 1 ∧ 2 * w ≤ newAge a s ∧ w < look l then ⟨0, 0, true, 1, 0, look l, 0⟩
  else if s.q + a = 1 ∧ 4 * w + 1 ≤ newAge a s then ⟨0, 0, false, 0, 0, look l, 1⟩
  else ⟨s.q + a, newAge a s, false, 0, 0, look l, 0⟩

/-- The parity that moves to the right in the next round. -/
def moving (w : ℕ) (s : Cell) : F2 := if s.on = true ∧ s.n < w then s.b else 0

/-- The empty state; nothing is seen up to the distance `N`. -/
def empty (N : ℕ) : Cell := ⟨0, 0, false, 0, 0, N, 0⟩

/-- **Conservation of charge.** -/
theorem conservation {w : ℕ} (hw : 1 ≤ w) (a : F2) (s l : Cell) :
    a + (next w a s l).o =
      (next w a s l).q + s.q + moving w (next w a s l) + moving w l := by
  have key : ∀ b q a : F2, a + (b + q + a) = 0 + q + 0 + b := by decide
  have key' : ∀ b q a : F2, a + 0 = 0 + q + (b + q + a) + b := by decide
  have key1 : ∀ q a : F2, q + a = 1 → a + 0 = 0 + q + 1 + 0 := by decide
  have key2 : ∀ q a : F2, q + a = 1 → a + 1 = 0 + q + 0 + 0 := by decide
  have key3 : ∀ q a : F2, a + 0 = q + a + q + 0 + 0 := by decide
  unfold next
  split_ifs with h1 h h2 h3
  · simp only [moving, h1, h, and_self, ite_true, lt_irrefl, and_false, ite_false]
    exact key _ _ _
  · have h' : l.n + 1 < w := by omega
    simp only [moving, h1, h', and_self, ite_true]
    exact key' _ _ _
  · have h' : 0 < w := hw
    simp only [moving, h1, h', and_self, ite_true, ite_false]
    exact key1 _ _ h2.1
  · simp only [moving, h1, Bool.false_eq_true, false_and, ite_false]
    exact key2 _ _ h3.1
  · simp only [moving, h1, Bool.false_eq_true, false_and, ite_false]
    exact key3 _ _

variable {L : ℕ}

/-- **The run** on the insertions `I`: the states after the rounds `0, …, t - 1`. -/
def cells (w N : ℕ) (I : ℕ → ZMod L → F2) : ℕ → ZMod L → Cell
  | 0 => fun _ => empty N
  | t + 1 => fun x => next w (I t x) (cells w N I t x) (cells w N I t (x - 1))

/-! ### Activity is near insertions -/

/-- What is known about the state of `x` after `t` rounds. -/
structure Cover (w : ℕ) (I : ℕ → ZMod L → F2) (t : ℕ) (x : ZMod L) (s : Cell) : Prop where
  charge : s.q = 1 → s.age ≤ 4 * w ∧ ∃ t₀, t₀ + s.age + 1 = t ∧ I t₀ x = 1
  carrier : s.on = true → s.n ≤ w ∧
    ∃ t₀, I t₀ (x - (s.n : ZMod L)) = 1 ∧ t₀ + 1 ≤ t ∧ t ≤ t₀ + s.n + 4 * w + 2
  out : s.o = 1 → ∃ t₀ n : ℕ, n ≤ w ∧ I t₀ (x - (n : ZMod L)) = 1 ∧ t₀ + 1 ≤ t ∧
    t ≤ t₀ + 5 * w + 2

/-- **All activity is near insertions.** -/
theorem cover {w N : ℕ} (hw : 1 ≤ w) (I : ℕ → ZMod L → F2) (t : ℕ) :
    ∀ x, Cover w I t x (cells w N I t x) := by
  induction t with
  | zero =>
    intro x
    exact ⟨fun h => absurd h (by decide : (0 : F2) ≠ 1), fun h => absurd h Bool.false_ne_true,
      fun h => absurd h (by decide : (0 : F2) ≠ 1)⟩
  | succ t ih =>
    intro x
    have hx := ih x
    have hl := ih (x - 1)
    change Cover w I (t + 1) x (next w (I t x) (cells w N I t x) (cells w N I t (x - 1)))
    generalize cells w N I t x = s at hx ⊢
    generalize cells w N I t (x - 1) = l at hl ⊢
    -- a charge present after the insertion
    have hpres : s.q + I t x = 1 → newAge (I t x) s ≤ 4 * w + 1 ∧
        ∃ t₀, t₀ + newAge (I t x) s + 1 = t + 1 ∧ I t₀ x = 1 := by
      intro h
      unfold newAge
      rcases F2.eq_zero_or_eq_one (I t x) with ha | ha
      · rw [ha, add_zero] at h
        obtain ⟨h1, t₀, h2, h3⟩ := hx.charge h
        rw [ite_eq_left ha]
        exact ⟨by omega, t₀, by omega, h3⟩
      · rw [ite_eq_right (by rw [ha]; decide)]
        exact ⟨by omega, t, rfl, ha⟩
    have h01 : ¬ (0 : F2) = 1 := by decide
    unfold next
    split_ifs with h1 h4 h2 h3
    · -- a carrier arrives and stops
      obtain ⟨-, t₀, h5, h6, h7⟩ := hl.carrier h1.1
      have h8 : x - ((l.n + 1 : ℕ) : ZMod L) = x - 1 - (l.n : ZMod L) := by push_cast; ring
      refine ⟨fun h => absurd h h01, fun _ => ⟨h4.le, t₀, ?_, by omega, ?_⟩, fun _ =>
        ⟨t₀, l.n + 1, h4.le, ?_, by omega, by omega⟩⟩
      · simp only; rw [h8]; exact h5
      · simp only; omega
      · rw [h8]; exact h5
    · obtain ⟨-, t₀, h5, h6, h7⟩ := hl.carrier h1.1
      have h8 : x - ((l.n + 1 : ℕ) : ZMod L) = x - 1 - (l.n : ZMod L) := by push_cast; ring
      refine ⟨fun h => absurd h h01, fun _ => ⟨h1.2, t₀, ?_, by omega, ?_⟩,
        fun h => absurd h h01⟩
      · simp only; rw [h8]; exact h5
      · simp only; omega
    · obtain ⟨h5, t₀, h6, h7⟩ := hpres h2.1
      refine ⟨fun h => absurd h h01, fun _ => ⟨Nat.zero_le _, t₀, ?_, by omega, ?_⟩,
        fun h => absurd h h01⟩
      · simpa using h7
      · simp only; omega
    · obtain ⟨h5, t₀, h6, h7⟩ := hpres h3.1
      refine ⟨fun h => absurd h h01, fun h => absurd h Bool.false_ne_true, fun _ =>
        ⟨t₀, 0, Nat.zero_le _, by simpa using h7, by omega, by omega⟩⟩
    · refine ⟨fun h => ?_, fun h => absurd h Bool.false_ne_true, fun h => absurd h h01⟩
      obtain ⟨h5, h6⟩ := hpres h
      refine ⟨?_, h6⟩
      by_contra h7
      exact h3 ⟨h, by simp only at h7; omega⟩

/-! ### Sight -/

/-- **What a site sees**: a charge that was at distance `d ≤ w` on the left `d` rounds before. -/
theorem look_le_iff {w N : ℕ} (hN : w < N) (I : ℕ → ZMod L → F2) (t : ℕ) (x : ZMod L) :
    (cells w N I t x).g ≤ w ↔ ∃ d : ℕ, 1 ≤ d ∧ d ≤ w ∧ d ≤ t ∧
      (cells w N I (t - d) (x - (d : ZMod L))).q = 1 := by
  have hstep : ∀ t x, (cells w N I (t + 1) x).g = look (cells w N I t (x - 1)) := by
    intro t x
    change (next w _ _ _).g = _
    unfold next
    split_ifs <;> rfl
  have key : ∀ (k t : ℕ) (x : ZMod L), k ≤ w → ((cells w N I t x).g ≤ k ↔
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ k ∧ d ≤ t ∧ (cells w N I (t - d) (x - (d : ZMod L))).q = 1) := by
    intro k
    induction k with
    | zero =>
      intro t x _
      constructor
      · intro h
        cases t with
        | zero => change N ≤ 0 at h; omega
        | succ t =>
          rw [hstep] at h
          unfold look at h
          split_ifs at h <;> omega
      · rintro ⟨d, h1, h2, -⟩; omega
    | succ k ih =>
      intro t x hk
      cases t with
      | zero =>
        constructor
        · intro h; change N ≤ k + 1 at h; omega
        · rintro ⟨d, h1, -, h2, -⟩; omega
      | succ t =>
        rw [hstep]
        unfold look
        by_cases hq : (cells w N I t (x - 1)).q = 1
        · rw [ite_eq_left hq]
          refine ⟨fun _ => ⟨1, le_rfl, by omega, by omega, ?_⟩, fun _ => by omega⟩
          rw [Nat.add_sub_cancel, Nat.cast_one]; exact hq
        · rw [ite_eq_right hq, Nat.add_le_add_iff_right, ih t (x - 1) (by omega)]
          constructor
          · rintro ⟨d, h1, h2, h3, h4⟩
            refine ⟨d + 1, by omega, by omega, by omega, ?_⟩
            rw [show t + 1 - (d + 1) = t - d by omega,
              show x - ((d + 1 : ℕ) : ZMod L) = x - 1 - (d : ZMod L) by push_cast; ring]
            exact h4
          · rintro ⟨d, h1, h2, h3, h4⟩
            have hd : d ≠ 1 := by
              rintro rfl
              rw [Nat.add_sub_cancel, Nat.cast_one] at h4
              exact hq h4
            obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
            refine ⟨e, by omega, by omega, by omega, ?_⟩
            rw [show t + 1 - (e + 1) = t - e by omega,
              show x - ((e + 1 : ℕ) : ZMod L) = x - 1 - (e : ZMod L) by push_cast; ring] at h4
            exact h4
  exact key w t x le_rfl

/-! ### An isolated box -/

/-- **An isolated box**: near the site `a` and the round `s` all insertions lie at the sites
`a, …, a + w` in the rounds `s, …, s + w`, and their number is even. -/
structure Isolated (w X s : ℕ) (a : ZMod L) (I : ℕ → ZMod L → F2) : Prop where
  size : 8 * w + 3 ≤ X
  inside : ∀ (t : ℕ) (j : ℤ), I t (a + (j : ZMod L)) = 1 → -(X : ℤ) ≤ j → j ≤ X → s ≤ t + X →
    t ≤ s + X → 0 ≤ j ∧ j ≤ w ∧ s ≤ t ∧ t ≤ s + w
  even : ∑ n ∈ range (w + 1), ∑ i ∈ range (w + 1), I (s + i) (a + ((n : ℕ) : ZMod L)) = 0

section Box

variable {w N X s : ℕ} {a : ZMod L} {I : ℕ → ZMod L → F2}

/-- The state at the offset `j`. -/
def at' (w N : ℕ) (a : ZMod L) (I : ℕ → ZMod L → F2) (t : ℕ) (j : ℤ) : Cell :=
  cells w N I t (a + (j : ZMod L))

theorem at'_succ (t : ℕ) (j : ℤ) : at' w N a I (t + 1) j =
    next w (I t (a + (j : ZMod L))) (at' w N a I t j) (at' w N a I t (j - 1)) := by
  unfold at'
  rw [show a + ((j - 1 : ℤ) : ZMod L) = a + (j : ZMod L) - 1 by push_cast; ring]
  rfl

/-- There is no activity. -/
def Quiet (c : Cell) : Prop := c.q = 0 ∧ c.on = false

theorem next_of_quiet {a : F2} {s l : Cell} (hl : ¬ (l.on = true ∧ l.n < w)) (h : s.q + a = 0) :
    Quiet (next w a s l) ∧ (next w a s l).o = 0 := by
  have h01 : ¬ (0 : F2) = 1 := by decide
  unfold next
  rw [ite_eq_right hl, ite_eq_right (by rw [h]; exact fun h => h01 h.1),
    ite_eq_right (by rw [h]; exact fun h => h01 h.1)]
  exact ⟨⟨h, rfl⟩, rfl⟩

/-- A charge that stays. -/
theorem next_of_stay {a : F2} {s l : Cell} (hl : ¬ (l.on = true ∧ l.n < w))
    (h1 : 2 * w ≤ newAge a s → look l ≤ w) (h2 : newAge a s ≤ 4 * w) :
    next w a s l = ⟨s.q + a, newAge a s, false, 0, 0, look l, 0⟩ := by
  have h3 : ¬ (s.q + a = 1 ∧ 2 * w ≤ newAge a s ∧ w < look l) := fun h =>
    absurd (h1 h.2.1) (not_le.2 h.2.2)
  have h4 : ¬ (s.q + a = 1 ∧ 4 * w + 1 ≤ newAge a s) := fun h => absurd h.2 (by omega)
  unfold next
  rw [ite_eq_right hl, ite_eq_right h3, ite_eq_right h4]

variable (hw : 1 ≤ w) (h : Isolated w X s a I)

include hw h

omit hw in
/-- The insertion behind an activity in the box. -/
theorem Isolated.source {t t₀ n : ℕ} {j : ℤ} (hI : I t₀ (a + (j : ZMod L) - (n : ZMod L)) = 1)
    (hn : n ≤ w) (h1 : t₀ + 1 ≤ t) (h2 : t ≤ t₀ + 5 * w + 2) (hj : -(2 * w : ℤ) - 1 ≤ j)
    (hj' : j ≤ 2 * w) (hs : s ≤ t) (ht : t ≤ s + 6 * w + 4) :
    0 ≤ j - n ∧ j - n ≤ w ∧ s ≤ t₀ ∧ t₀ ≤ s + w := by
  have hX := h.size
  refine h.inside t₀ (j - n) ?_ (by omega) (by omega) (by omega) (by omega)
  push_cast
  rwa [add_sub_assoc] at hI

/-- Nothing happens on the left of the box, nor in the box at the beginning. -/
theorem Isolated.quiet {t : ℕ} {j : ℤ} (hj : -(2 * w : ℤ) - 1 ≤ j) (hj' : j ≤ 2 * w)
    (hs : s ≤ t) (ht : t ≤ s + 6 * w + 4) (hq : j < 0 ∨ t = s) : Quiet (at' w N a I t j) := by
  have hc := cover hw I (N := N) t (a + (j : ZMod L))
  constructor
  · by_contra h0
    obtain ⟨h1, t₀, h2, h3⟩ := hc.charge (F2.ne_zero_iff_eq_one.1 h0)
    have := h.source (n := 0) (j := j) (t := t) (by simpa using h3) (Nat.zero_le _)
      (by omega) (by omega) hj hj' hs ht
    omega
  · by_contra h0
    obtain ⟨h1, t₀, h2, h3, h4⟩ := hc.carrier (Bool.eq_true_of_not_eq_false h0)
    have := h.source h2 h1 h3 (by omega) hj hj' hs ht
    omega

/-- The age of a charge that is present after the insertion. -/
theorem Isolated.age_le {t : ℕ} {j : ℤ} (hj : 0 ≤ j) (hj' : j ≤ 2 * w)
    (hs : s ≤ t) (ht : t ≤ s + 6 * w + 3)
    (hq : (at' w N a I t j).q + I t (a + (j : ZMod L)) = 1) :
    newAge (I t (a + (j : ZMod L))) (at' w N a I t j) + s ≤ t := by
  unfold newAge
  rcases F2.eq_zero_or_eq_one (I t (a + (j : ZMod L))) with ha | ha
  · rw [ite_eq_left ha]
    rw [ha, add_zero] at hq
    have hc := cover hw I (N := N) t (a + (j : ZMod L))
    obtain ⟨h1, t₀, h2, h3⟩ := hc.charge hq
    have := h.source (n := 0) (j := j) (t := t) (by simpa using h3) (Nat.zero_le _)
      (by omega) (by omega) (by omega) hj' hs (by omega)
    change (at' w N a I t j).age ≤ _ at h1
    change t₀ + (at' w N a I t j).age + 1 = t at h2
    omega
  · rw [ite_eq_right (by rw [ha]; decide)]
    omega

/-- **While the charges are inserted**, nothing moves. -/
theorem Isolated.fill {i : ℕ} (hi : i ≤ w + 1) : ∀ j : ℤ, 0 ≤ j → j ≤ 2 * w →
    (at' w N a I (s + i) j).on = false ∧
      (at' w N a I (s + i) j).q = ∑ i' ∈ range i, I (s + i') (a + (j : ZMod L)) ∧
        (0 < i → (at' w N a I (s + i) j).o = 0) := by
  induction i with
  | zero =>
    intro j hj hj'
    have := h.quiet hw (N := N) (t := s) (j := j) (by omega) hj' le_rfl (by omega) (Or.inr rfl)
    exact ⟨this.2, by simpa using this.1, fun h => absurd h (lt_irrefl _)⟩
  | succ i ih =>
    intro j hj hj'
    obtain ⟨h1, h2, -⟩ := ih (by omega) j hj hj'
    have hl' : (at' w N a I (s + i) (j - 1)).on = false := by
      by_cases h0 : j = 0
      · exact (h.quiet hw (by omega) (by omega) (by omega) (by omega)
          (Or.inl (by omega))).2
      · exact (ih (by omega) (j - 1) (by omega) (by omega)).1
    have hl : ¬ ((at' w N a I (s + i) (j - 1)).on = true ∧ (at' w N a I (s + i) (j - 1)).n < w) :=
      fun h => by rw [hl'] at h; exact Bool.false_ne_true h.1
    rw [← add_assoc, at'_succ, sum_range_succ, ← h2]
    rcases F2.eq_zero_or_eq_one ((at' w N a I (s + i) j).q + I (s + i) (a + (j : ZMod L))) with hq |
      hq
    · obtain ⟨⟨h3, h4⟩, h5⟩ := next_of_quiet (w := w) hl hq
      exact ⟨h4, by rw [h3, hq], fun _ => h5⟩
    · have h3 := h.age_le hw hj hj' (by omega) (by omega) hq
      rw [next_of_stay hl (by omega) (by omega)]
      exact ⟨rfl, rfl, fun _ => rfl⟩

omit hw in
/-- After the round `s + w` there are no insertions. -/
theorem Isolated.no_insertion {t : ℕ} {j : ℤ} (hj : 0 ≤ j) (hj' : j ≤ 2 * w)
    (ht : s + w + 1 ≤ t) (ht' : t ≤ s + 6 * w + 3) : I t (a + (j : ZMod L)) = 0 := by
  by_contra h0
  have hX := h.size
  have := h.inside t j (F2.ne_zero_iff_eq_one.1 h0) (by omega) (by omega) (by omega) (by omega)
  omega

/-- An empty box stays empty. -/
theorem Isolated.stay_quiet {t₁ : ℕ} (h1 : s + w + 1 ≤ t₁)
    (hq : ∀ j : ℤ, 0 ≤ j → j ≤ 2 * w → (at' w N a I t₁ j).q = 0 ∧
      ¬ ((at' w N a I t₁ j).on = true ∧ (at' w N a I t₁ j).n < w)) (i : ℕ)
    (hi : t₁ + i + 1 ≤ s + 6 * w + 4) : ∀ j : ℤ, 0 ≤ j → j ≤ 2 * w →
      Quiet (at' w N a I (t₁ + i + 1) j) ∧ (at' w N a I (t₁ + i + 1) j).o = 0 := by
  have hstep : ∀ t, s + w + 1 ≤ t → t + 1 ≤ s + 6 * w + 4 →
      (∀ j : ℤ, 0 ≤ j → j ≤ 2 * w → (at' w N a I t j).q = 0 ∧
        ¬ ((at' w N a I t j).on = true ∧ (at' w N a I t j).n < w)) → ∀ j : ℤ, 0 ≤ j →
          j ≤ 2 * w → Quiet (at' w N a I (t + 1) j) ∧ (at' w N a I (t + 1) j).o = 0 := by
    intro t h2 h3 h4 j hj hj'
    rw [at'_succ, h.no_insertion hj hj' h2 (by omega)]
    refine next_of_quiet ?_ (by rw [(h4 j hj hj').1, add_zero])
    by_cases h0 : j = 0
    · rw [(h.quiet hw (t := t) (j := j - 1) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by omega))).2]
      exact fun h => Bool.false_ne_true h.1
    · exact (h4 (j - 1) (by omega) (by omega)).2
  induction i with
  | zero => exact hstep t₁ h1 hi hq
  | succ i ih =>
    refine hstep _ (by omega) (by omega) fun j hj hj' => ?_
    obtain ⟨⟨h2, h3⟩, -⟩ := ih (by omega) j hj hj'
    exact ⟨h2, fun h => Bool.false_ne_true (h3.symm.trans h.1)⟩

omit hw h in
theorem look_iff (hN : w < N) (t : ℕ) (j : ℤ) : look (at' w N a I t (j - 1)) ≤ w ↔
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ w ∧ d ≤ t + 1 ∧ (at' w N a I (t + 1 - d) (j - d)).q = 1 := by
  have h1 : look (at' w N a I t (j - 1)) = (at' w N a I (t + 1) j).g := by
    rw [at'_succ]; unfold next; split_ifs <;> rfl
  rw [h1]
  unfold at'
  rw [look_le_iff hN]
  simp only [Int.cast_sub, Int.cast_natCast, add_sub_assoc]

omit hw h in
/-- The charge at the offset `j` after the round `s + w`. -/
def settled (w N s : ℕ) (a : ZMod L) (I : ℕ → ZMod L → F2) (j : ℤ) : F2 :=
  (at' w N a I (s + (w + 1)) j).q

theorem Isolated.settled_right (j : ℤ) (h1 : w < j) (h2 : j ≤ 2 * w) :
    settled w N s a I j = 0 := by
  refine ((h.fill hw (N := N) (i := w + 1) le_rfl j (by omega) h2).2.1).trans
    (sum_eq_zero fun i hi => ?_)
  by_contra h0
  have hX := h.size
  have hi' := mem_range.1 hi
  have := h.inside _ j (F2.ne_zero_iff_eq_one.1 h0) (by omega) (by omega) (by omega) (by omega)
  omega

theorem Isolated.settled_sum :
    ∑ n ∈ range (w + 1), settled w N s a I (n : ℤ) = 0 := by
  refine (sum_congr rfl fun n hn => ?_).trans h.even
  have hn' := mem_range.1 hn
  have := (h.fill hw (N := N) (i := w + 1) le_rfl (n : ℤ) (by omega) (by omega)).2.1
  simpa [settled] using this

omit hw h in
/-- The leftmost charge is at the offset `n₀`, and starts `K + 1` rounds after the round `s + w`.
Until then nothing changes. -/
structure Front (w N s : ℕ) (a : ZMod L) (I : ℕ → ZMod L → F2) (n₀ K : ℕ) : Prop where
  le : n₀ ≤ w
  charge : settled w N s a I n₀ = 1
  min : ∀ j : ℤ, 0 ≤ j → j < n₀ → settled w N s a I j = 0
  lo : w ≤ K + 1
  hi : K + 1 ≤ 2 * w
  stay : ∀ i ≤ K, (∀ j : ℤ, 0 ≤ j → j ≤ 2 * w →
    (at' w N a I (s + (w + 1) + i) j).on = false ∧
      (at' w N a I (s + (w + 1) + i) j).q = settled w N s a I j ∧
        (at' w N a I (s + (w + 1) + i) j).o = 0) ∧
          (at' w N a I (s + (w + 1) + i) n₀).age + K + 1 = i + 2 * w

theorem Isolated.exists_front (hN : w < N) (hex : ∃ n : ℕ, n ≤ w ∧ settled w N s a I n = 1) :
    ∃ n₀ K, Front w N s a I n₀ K := by
  have hAw := h.settled_right hw (N := N)
  have hfill := fun i hi => h.fill hw (N := N) (i := i) hi
  set T₁ := s + (w + 1) with hT₁
  set A : ℤ → F2 := settled w N s a I with hA
  classical
  obtain ⟨n₀, ⟨hn₀, hA₀⟩, hmin⟩ : ∃ n₀ : ℕ, (n₀ ≤ w ∧ A n₀ = 1) ∧
      ∀ m < n₀, A (m : ℤ) = 0 := by
    refine ⟨Nat.find hex, Nat.find_spec hex, fun m hm => ?_⟩
    have h1 := Nat.find_min hex hm
    have h2 := (Nat.find_spec hex).1
    exact (F2.eq_zero_or_eq_one _).resolve_right fun h3 => h1 ⟨by omega, h3⟩
  have hmin' : ∀ j : ℤ, 0 ≤ j → j < n₀ → A j = 0 := fun j hj hj' => by
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    exact hmin m (by omega)
  set α := (at' w N a I T₁ n₀).age with hα
  have hαw : α ≤ w := by
    have hc := cover hw I (N := N) T₁ (a + ((n₀ : ℤ) : ZMod L))
    obtain ⟨h1, t₀, h2, h3⟩ := hc.charge hA₀
    have := h.source (n := 0) (j := (n₀ : ℤ)) (t := T₁) (by simpa using h3) (Nat.zero_le _)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h4 : t₀ + α + 1 = T₁ := h2
    omega
  have hstat : ∀ i, i + α < 2 * w → (∀ j : ℤ, 0 ≤ j → j ≤ 2 * w →
      (at' w N a I (T₁ + i) j).on = false ∧ (at' w N a I (T₁ + i) j).q = A j ∧
        (at' w N a I (T₁ + i) j).o = 0) ∧ (at' w N a I (T₁ + i) n₀).age = α + i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases i with _ | i
      · refine ⟨fun j hj hj' => ?_, rfl⟩
        obtain ⟨h1, -, h2⟩ := hfill (w + 1) le_rfl j hj hj'
        exact ⟨h1, rfl, h2 (by omega)⟩
      obtain ⟨h1, h2⟩ := ih i (by omega) (by omega)
      have key : ∀ j : ℤ, 0 ≤ j → j ≤ 2 * w → A j = 1 → at' w N a I (T₁ + (i + 1)) j =
          ⟨A j, (at' w N a I (T₁ + i) j).age + 1, false, 0, 0,
            look (at' w N a I (T₁ + i) (j - 1)), 0⟩ := by
        intro j hj hj' hAj
        obtain ⟨h3, h4, -⟩ := h1 j hj hj'
        have hins := h.no_insertion (t := T₁ + i) hj hj' (by omega) (by omega)
        have hage := h.age_le hw (N := N) (t := T₁ + i) hj hj' (by omega) (by omega)
          (by rw [hins, h4, hAj, add_zero])
        rw [← add_assoc, at'_succ]
        rw [hins] at hage ⊢
        rw [next_of_stay ?_ ?_ (by omega), h4, add_zero]
        · rfl
        · by_cases h0 : j = 0
          · rw [(h.quiet hw (t := T₁ + i) (j := j - 1) (by omega) (by omega) (by omega)
              (by omega) (Or.inl (by omega))).2]
            exact fun h => Bool.false_ne_true h.1
          · rw [(h1 (j - 1) (by omega) (by omega)).1]
            exact fun h => Bool.false_ne_true h.1
        · intro hlarge
          by_cases hjn : j = n₀
          · subst hjn
            change 2 * w ≤ (at' w N a I (T₁ + i) n₀).age + 1 at hlarge
            omega
          · have hjn' : (n₀ : ℤ) < j := by
              by_contra hlt
              rw [hmin' j hj (by omega)] at hAj
              exact absurd hAj (by decide)
            have hjw : j ≤ w := by
              by_contra hlt
              rw [hAw j (by omega) hj'] at hAj
              exact absurd hAj (by decide)
            rw [look_iff hN]
            refine ⟨(j - n₀).toNat, by omega, by omega, by omega, ?_⟩
            obtain ⟨i', hi'⟩ := Nat.exists_eq_add_of_le
              (show T₁ ≤ T₁ + i + 1 - (j - n₀).toNat by omega)
            rw [show j - ((j - n₀).toNat : ℤ) = n₀ by omega, hi']
            exact ((ih i' (by omega) (by omega)).1 n₀ (by omega) (by omega)).2.1.trans hA₀
      refine ⟨fun j hj hj' => ?_, ?_⟩
      · rcases F2.eq_zero_or_eq_one (A j) with hAj | hAj
        · obtain ⟨h3, h4, -⟩ := h1 j hj hj'
          rw [← add_assoc, at'_succ,
            h.no_insertion (t := T₁ + i) hj hj' (by omega) (by omega)]
          obtain ⟨⟨h5, h6⟩, h7⟩ := next_of_quiet (w := w) (a := 0)
            (s := at' w N a I (T₁ + i) j) (l := at' w N a I (T₁ + i) (j - 1)) (by
              by_cases h0 : j = 0
              · rw [(h.quiet hw (t := T₁ + i) (j := j - 1) (by omega) (by omega) (by omega)
                  (by omega) (Or.inl (by omega))).2]
                exact fun h => Bool.false_ne_true h.1
              · rw [(h1 (j - 1) (by omega) (by omega)).1]
                exact fun h => Bool.false_ne_true h.1) (by rw [h4, hAj, add_zero])
          exact ⟨h6, h5.trans hAj.symm, h7⟩
        · rw [key j hj hj' hAj]
          exact ⟨rfl, rfl, rfl⟩
      · rw [key n₀ (by omega) (by omega) hA₀]
        simp only
        omega
  refine ⟨n₀, 2 * w - α - 1, hn₀, hA₀, hmin', by omega, by omega, fun i hi => ?_⟩
  obtain ⟨h1, h2⟩ := hstat i (by omega)
  exact ⟨h1, by rw [h2]; omega⟩

/-- All charges but the leftmost one see it until the carrier arrives. -/
theorem Front.blocked (hN : w < N) {n₀ K : ℕ} (hF : Front w N s a I n₀ K) (t : ℕ) (j : ℤ)
    (_ : 0 ≤ j) (hj' : j ≤ 2 * w) (hAj : settled w N s a I j = 1) (hlt : (n₀ : ℤ) < j)
    (h1 : s + (w + 1) + (j - n₀).toNat ≤ t + 1)
    (h2 : t + 1 ≤ s + (w + 1) + K + (j - n₀).toNat) : look (at' w N a I t (j - 1)) ≤ w := by
  have hAw := h.settled_right hw (N := N)
  have hstat := hF.stay
  have hA₀ := hF.charge
  have hn₀ := hF.le
  set T₁ := s + (w + 1) with hT₁
  set A : ℤ → F2 := settled w N s a I with hA
  have hjw : j ≤ w := by
    by_contra hlt
    rw [hAw j (by omega) hj'] at hAj
    exact absurd hAj (by decide)
  rw [look_iff hN]
  refine ⟨(j - n₀).toNat, by omega, by omega, by omega, ?_⟩
  obtain ⟨i', hi'⟩ := Nat.exists_eq_add_of_le (show T₁ ≤ t + 1 - (j - n₀).toNat by omega)
  rw [show j - ((j - n₀).toNat : ℤ) = n₀ by omega, hi']
  exact ((hstat i' (by omega)).1 n₀ (by omega) (by omega)).2.1.trans hA₀

/-- Away from a moving carrier nothing changes. -/
theorem Isolated.rest (t : ℕ) (j : ℤ) (hj : 0 ≤ j) (hj' : j ≤ 2 * w) (h1 : s + (w + 1) ≤ t)
    (h2 : t ≤ s + 4 * w)
    (hl : ¬ ((at' w N a I t (j - 1)).on = true ∧ (at' w N a I t (j - 1)).n < w))
    (hb : (at' w N a I t j).q = 1 → look (at' w N a I t (j - 1)) ≤ w) :
    (at' w N a I (t + 1) j).on = false ∧ (at' w N a I (t + 1) j).o = 0 ∧
      (at' w N a I (t + 1) j).q = (at' w N a I t j).q := by
  have hins := h.no_insertion (t := t) hj hj' (by omega) (by omega)
  rw [at'_succ]
  rcases F2.eq_zero_or_eq_one ((at' w N a I t j).q) with hq | hq
  · obtain ⟨⟨h3, h4⟩, h5⟩ := next_of_quiet (w := w) hl
      (show (at' w N a I t j).q + I t (a + (j : ZMod L)) = 0 by rw [hins, hq, add_zero])
    exact ⟨h4, h5, h3.trans hq.symm⟩
  · have hage := h.age_le hw (N := N) (t := t) hj hj' (by omega) (by omega)
      (by rw [hins, hq, add_zero])
    rw [next_of_stay hl (fun _ => hb hq) (by omega), hins, add_zero]
    exact ⟨rfl, rfl, rfl⟩

/-- No carrier enters from the left. -/
theorem Isolated.left_quiet (t : ℕ) (h1 : s + (w + 1) ≤ t) (h2 : t ≤ s + 4 * w) (j : ℤ)
    (h0 : j = 0) :
    ¬ ((at' w N a I t (j - 1)).on = true ∧ (at' w N a I t (j - 1)).n < w) := by
  intro h3
  have := (h.quiet hw (N := N) (t := t) (j := j - 1) (by omega) (by omega) (by omega)
    (by omega) (Or.inl (by omega))).2
  exact Bool.false_ne_true (this.symm.trans h3.1)

omit hw h in
/-- The state `i` rounds after the start. -/
def Swept (w N s : ℕ) (a : ZMod L) (I : ℕ → ZMod L → F2) (n₀ K i : ℕ) (j : ℤ) : Prop :=
  (j = n₀ + i → (at' w N a I (s + (w + 1) + K + 1 + i) j).on = true ∧
    (at' w N a I (s + (w + 1) + K + 1 + i) j).n = i ∧
    (at' w N a I (s + (w + 1) + K + 1 + i) j).b =
      ∑ m ∈ range (n₀ + i + 1), settled w N s a I (m : ℤ) ∧
    (at' w N a I (s + (w + 1) + K + 1 + i) j).o =
      if i = w then ∑ m ∈ range (n₀ + i + 1), settled w N s a I (m : ℤ) else 0) ∧
  (j ≠ n₀ + i → (at' w N a I (s + (w + 1) + K + 1 + i) j).on = false ∧
    (at' w N a I (s + (w + 1) + K + 1 + i) j).o = 0) ∧
  (at' w N a I (s + (w + 1) + K + 1 + i) j).q =
    if j ≤ n₀ + i then 0 else settled w N s a I j

/-- The leftmost charge starts. -/
theorem Front.start (hN : w < N) {n₀ K : ℕ} (hF : Front w N s a I n₀ K) (j : ℤ) (hj : 0 ≤ j)
    (hj' : j ≤ 2 * w) : Swept w N s a I n₀ K 0 j := by
  have hAw := h.settled_right hw (N := N)
  have hstat := hF.stay
  have hA₀ := hF.charge
  have hn₀ := hF.le
  have hmin' := hF.min
  have hK1 := hF.lo
  have hK2 := hF.hi
  have hblk := hF.blocked hw h hN
  have hrest := h.rest hw (N := N)
  have hleft := h.left_quiet hw (N := N)
  unfold Swept
  set T₁ := s + (w + 1) with hT₁
  set A : ℤ → F2 := settled w N s a I with hA
  obtain ⟨hS, hSage⟩ := hstat K (by omega)
  obtain ⟨h1, h2, -⟩ := hS j hj hj'
  have hl : ¬ ((at' w N a I (T₁ + K) (j - 1)).on = true ∧
      (at' w N a I (T₁ + K) (j - 1)).n < w) := by
    by_cases h0 : j = 0
    · exact hleft _ (by omega) (by omega) j h0
    · intro h3
      exact Bool.false_ne_true ((hS (j - 1) (by omega) (by omega)).1.symm.trans h3.1)
  simp only [Nat.cast_zero, add_zero]
  by_cases hjn : j = n₀
  · -- the start
    subst hjn
    have hins := h.no_insertion (t := T₁ + K) hj hj' (by omega) (by omega)
    have hlook : w < look (at' w N a I (T₁ + K) ((n₀ : ℤ) - 1)) := by
      rw [← not_le, look_iff hN]
      rintro ⟨d, hd1, hd2, hd3, hd4⟩
      by_cases hneg : (n₀ : ℤ) - d < 0
      · rw [(h.quiet hw (N := N) (by omega) (by omega) (by omega) (by omega)
          (Or.inl hneg)).1] at hd4
        exact absurd hd4 (by decide)
      · obtain ⟨i', hi'⟩ := Nat.exists_eq_add_of_le (show T₁ ≤ T₁ + K + 1 - d by omega)
        rw [hi', ((hstat i' (by omega)).1 _ (by omega) (by omega)).2.1,
          hmin' _ (by omega) (by omega)] at hd4
        exact absurd hd4 (by decide)
    have hw0 : ¬ 0 = w := by omega
    have hcell : at' w N a I (T₁ + K + 1) n₀ =
        ⟨0, 0, true, 1, 0, look (at' w N a I (T₁ + K) ((n₀ : ℤ) - 1)), 0⟩ := by
      rw [at'_succ, hins]
      unfold next
      have hage : 2 * w ≤ newAge 0 (at' w N a I (T₁ + K) n₀) := by
        change 2 * w ≤ (at' w N a I (T₁ + K) n₀).age + 1
        omega
      rw [ite_eq_right hl, ite_eq_left ⟨by rw [h2, add_zero]; exact hA₀, hage, hlook⟩]
    have hsum0 : ∑ m ∈ range n₀, A (m : ℤ) = 0 := sum_eq_zero fun m hm =>
      hmin' (m : ℤ) (by omega) (by have := mem_range.1 hm; omega)
    have hb : ∑ m ∈ range (n₀ + 1), A (m : ℤ) = 1 := by
      rw [sum_range_succ, hsum0, zero_add]
      exact hA₀
    rw [hcell, hb, ite_eq_right hw0]
    exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h, (ite_eq_left le_rfl).symm⟩
  · obtain ⟨h3, h4, h5⟩ := hrest (T₁ + K) j hj hj' (by omega) (by omega) hl fun hq => by
      rw [h2] at hq
      have hlt : (n₀ : ℤ) < j := by
        by_contra hlt
        rw [hmin' j hj (by omega)] at hq
        exact absurd hq (by decide)
      exact hblk _ j hj hj' hq hlt (by
        have hjw : j ≤ w := by
          by_contra hlt
          rw [hAw j (by omega) hj'] at hq
          exact absurd hq (by decide)
        omega) (by omega)
    refine ⟨fun h => absurd h hjn, fun _ => ⟨h3, h4⟩, ?_⟩
    rw [h5, h2]
    split_ifs with hle
    · exact hmin' j hj (by omega)
    · rfl

/-- **The sweep.** -/
theorem Front.sweep (hN : w < N) {n₀ K : ℕ} (hF : Front w N s a I n₀ K) {i : ℕ} (hi : i ≤ w) :
    ∀ j : ℤ, 0 ≤ j → j ≤ 2 * w → Swept w N s a I n₀ K i j := by
  have hzero := hF.start hw h hN
  have hAw := h.settled_right hw (N := N)
  have hstat := hF.stay
  have hA₀ := hF.charge
  have hn₀ := hF.le
  have hmin' := hF.min
  have hK1 := hF.lo
  have hK2 := hF.hi
  have hblk := hF.blocked hw h hN
  have hrest := h.rest hw (N := N)
  have hleft := h.left_quiet hw (N := N)
  unfold Swept
  set T₁ := s + (w + 1) with hT₁
  set A : ℤ → F2 := settled w N s a I with hA
  induction i with
  | zero => exact hzero
  | succ i ih =>
    intro j hj hj'
    have ih := ih (by omega)
    obtain ⟨-, -, h2⟩ := ih j hj hj'
    rw [← add_assoc (T₁ + K + 1)]
    by_cases hjn : j = n₀ + (i + 1 : ℕ)
    · -- the carrier moves
      have hins := h.no_insertion (t := T₁ + K + 1 + i) hj hj' (by omega) (by omega)
      obtain ⟨h3, h4, h5, -⟩ := (ih (j - 1) (by omega) (by omega)).1 (by push_cast at hjn; omega)
      have hsum : ∑ m ∈ range (n₀ + (i + 1) + 1), A (m : ℤ) =
          ∑ m ∈ range (n₀ + i + 1), A (m : ℤ) + A j := by
        rw [show n₀ + (i + 1) + 1 = (n₀ + i + 1) + 1 by omega, sum_range_succ, hjn]
        congr 2
      have hcell : at' w N a I (T₁ + K + 1 + i + 1) j = ⟨0, 0, true,
          ∑ m ∈ range (n₀ + (i + 1) + 1), A (m : ℤ), i + 1,
            look (at' w N a I (T₁ + K + 1 + i) (j - 1)),
              if i + 1 = w then ∑ m ∈ range (n₀ + (i + 1) + 1), A (m : ℤ) else 0⟩ := by
        rw [at'_succ, hins, hsum]
        unfold next
        rw [ite_eq_left ⟨h3, by omega⟩, h4, h5, h2,
          ite_eq_right (show ¬ j ≤ n₀ + (i : ℤ) by push_cast at hjn; omega), add_zero]
      rw [hcell]
      exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd hjn h,
        (ite_eq_left (by omega)).symm⟩
    · have hl : ¬ ((at' w N a I (T₁ + K + 1 + i) (j - 1)).on = true ∧
          (at' w N a I (T₁ + K + 1 + i) (j - 1)).n < w) := by
        by_cases h0 : j = 0
        · exact hleft _ (by omega) (by omega) j h0
        · intro h3
          have h4 := ((ih (j - 1) (by omega) (by omega)).2.1 (by
            push_cast at hjn; omega)).1
          exact Bool.false_ne_true (h4.symm.trans h3.1)
      obtain ⟨h3, h4, h5⟩ := hrest (T₁ + K + 1 + i) j hj hj' (by omega) (by omega) hl
        fun hq => by
          rw [h2] at hq
          split_ifs at hq with hle
          · exact absurd hq (by decide)
          · have hjw : j ≤ w := by
              by_contra hlt
              rw [hAw j (by omega) hj'] at hq
              exact absurd hq (by decide)
            push_cast at hjn
            exact hblk _ j hj hj' hq (by omega) (by omega) (by omega)
      refine ⟨fun h => absurd h hjn, fun _ => ⟨h3, h4⟩, ?_⟩
      rw [h5, h2]
      push_cast at hjn ⊢
      by_cases hle : j ≤ n₀ + (i : ℤ)
      · rw [ite_eq_left hle, ite_eq_left (by omega)]
      · rw [ite_eq_right hle, ite_eq_right (by omega)]

/-- **An isolated box hands nothing to the next level.** -/
theorem Isolated.out_eq_zero (hN : w < N) {t : ℕ} {j : ℤ} (hj : 0 ≤ j) (hj' : j ≤ 2 * w)
    (hs : s < t) (ht : t ≤ s + 6 * w + 4) : (at' w N a I t j).o = 0 := by
  have hAw := h.settled_right hw (N := N)
  have hAsum := h.settled_sum hw (N := N)
  have hfill := fun i hi => h.fill hw (N := N) (i := i) hi
  set T₁ := s + (w + 1) with hT₁
  by_cases ht1 : t ≤ T₁
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hs.le
    exact (hfill i (by omega) j hj hj').2.2 (by omega)
  by_cases hex : ∃ n : ℕ, n ≤ w ∧ settled w N s a I n = 1
  swap
  · -- nothing is left
    push Not at hex
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show T₁ + 1 ≤ t by omega)
    rw [show T₁ + 1 + i = T₁ + i + 1 by omega]
    refine (h.stay_quiet hw (by omega) (fun j hj hj' => ⟨?_, fun h' => ?_⟩) i (by omega) j
      hj hj').2
    · by_cases hjw : j ≤ w
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
        exact (F2.eq_zero_or_eq_one _).resolve_right (hex n (by omega))
      · exact hAw j (by omega) hj'
    · rw [(hfill (w + 1) le_rfl j hj hj').1] at h'
      exact Bool.false_ne_true h'.1
  obtain ⟨n₀, K, hF⟩ := h.exists_front hw hN hex
  have hstat := hF.stay
  have hn₀ := hF.le
  have hK1 := hF.lo
  have hK2 := hF.hi
  have hsw := fun i (hi : i ≤ w) => hF.sweep hw h hN hi
  set A : ℤ → F2 := settled w N s a I with hA
  -- the end
  have hfinal : ∑ m ∈ range (n₀ + w + 1), A (m : ℤ) = 0 := by
    rw [← hAsum]
    refine (sum_subset (range_subset_range.2 (by omega)) fun m hm hm' => ?_).symm
    have h1 := mem_range.1 hm
    have h2 : ¬ m < w + 1 := fun h => hm' (mem_range.2 h)
    exact hAw m (by omega) (by omega)
  by_cases ht2 : t ≤ T₁ + K
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show T₁ ≤ t by omega)
    exact ((hstat i (by omega)).1 j hj hj').2.2
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show T₁ + K + 1 ≤ t by omega)
  by_cases hiw : i ≤ w
  · obtain ⟨h1, h2, -⟩ := hsw i hiw j hj hj'
    by_cases hjn : j = n₀ + i
    · rw [(h1 hjn).2.2.2]
      split_ifs with h3
      · rw [h3]; exact hfinal
      · rfl
    · exact (h2 hjn).2
  · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (show w + 1 ≤ i by omega)
    rw [show T₁ + K + 1 + (w + 1 + i') = T₁ + K + 1 + w + i' + 1 by omega]
    refine (h.stay_quiet hw (by omega) (fun j hj hj' => ?_) i' (by omega) j hj hj').2
    obtain ⟨h1, h2, h3⟩ := hsw w le_rfl j hj hj'
    refine ⟨?_, fun h4 => ?_⟩
    · rw [h3]
      split_ifs with h5
      · rfl
      · exact hAw j (by omega) hj'
    · by_cases hjn : j = n₀ + w
      · have h5 : (at' w N a I (T₁ + K + 1 + w) j).n = w := (h1 hjn).2.1
        omega
      · exact Bool.false_ne_true ((h2 hjn).1.symm.trans h4.1)


end Box

end LocalDecoder.Sweep
