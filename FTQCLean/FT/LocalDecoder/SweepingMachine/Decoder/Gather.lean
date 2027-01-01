/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Decoder.Level

/-!
# Gathering a cluster of the plane in one column

The first half of a level of the sweeping decoder on the torus `(ℤ/L)²`; the second half is the
level of `Level.lean` in every column. A site holds at most one charge with its age, at most one
*carrier* that moves to the right, and at most one *seed* in each vertical direction.

* A charge of age at least `3w` starts a *wave* if it sees no charge in the `w` columns on its left,
  up to `w` rows away, nor in its own column below it.
* The wave consists of two seeds that run `w` steps up and down the column. Where a seed passes, and
  at the start, a carrier starts, which runs `w` steps to the right, absorbs the charges in its row,
  and hands its parity on.
* A charge of age `6w + 1` is handed on where it is.

Sight and wave spread with the same speed: both need `d + |e|` rounds for `d` columns and `e` rows.
So the charges in an isolated box wait until the wave of the first one, in the lexicographic order,
arrives. All of them are then handed on in one column, `w` steps to the right of the first charge
(`Isolated₂.gathered`).
-/

open Finset

namespace LocalDecoder.Sweep

/-- **What is seen in one direction**: a counter that is `1` next to `P`, and grows by one with
every step, is at most `w` if and only if `P` was true at some distance `d ≤ w` a time `d`
before. -/
theorem sight_iff {L w : ℕ} (c : ZMod L) {f : ℕ → ZMod L → ℕ} {P : ℕ → ZMod L → Prop}
    (h0 : ∀ x, w < f 0 x) (h1 : ∀ t x, P t (x - c) → f (t + 1) x = 1)
    (h2 : ∀ t x, ¬ P t (x - c) → f (t + 1) x = f t (x - c) + 1) (t : ℕ) (x : ZMod L) :
    f t x ≤ w ↔ ∃ d : ℕ, 1 ≤ d ∧ d ≤ w ∧ d ≤ t ∧ P (t - d) (x - d * c) := by
  have key : ∀ (k t : ℕ) (x : ZMod L), k ≤ w → (f t x ≤ k ↔
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ k ∧ d ≤ t ∧ P (t - d) (x - d * c)) := by
    intro k
    induction k with
    | zero =>
      intro t x _
      constructor
      · intro h
        cases t with
        | zero => have := h0 x; omega
        | succ t =>
          by_cases hP : P t (x - c)
          · rw [h1 t x hP] at h; omega
          · rw [h2 t x hP] at h; omega
      · rintro ⟨d, h1, h2, -⟩; omega
    | succ k ih =>
      intro t x hk
      cases t with
      | zero =>
        constructor
        · intro h; have := h0 x; omega
        · rintro ⟨d, h1, -, h2, -⟩; omega
      | succ t =>
        by_cases hP : P t (x - c)
        · rw [h1 t x hP]
          refine ⟨fun _ => ⟨1, le_rfl, by omega, by omega, ?_⟩, fun _ => by omega⟩
          rw [Nat.add_sub_cancel, Nat.cast_one, one_mul]; exact hP
        · rw [h2 t x hP, Nat.add_le_add_iff_right, ih t (x - c) (by omega)]
          constructor
          · rintro ⟨d, h1, h2, h3, h4⟩
            refine ⟨d + 1, by omega, by omega, by omega, ?_⟩
            rw [show t + 1 - (d + 1) = t - d by omega,
              show x - ((d + 1 : ℕ) : ZMod L) * c = x - c - (d : ZMod L) * c by push_cast; ring]
            exact h4
          · rintro ⟨d, h1, h2, h3, h4⟩
            have hd : d ≠ 1 := by
              rintro rfl
              rw [Nat.add_sub_cancel, Nat.cast_one, one_mul] at h4
              exact hP h4
            obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
            refine ⟨e, by omega, by omega, by omega, ?_⟩
            rw [show t + 1 - (e + 1) = t - e by omega, show x - ((e + 1 : ℕ) : ZMod L) * c =
              x - c - (e : ZMod L) * c by push_cast; ring] at h4
            exact h4
  exact key w t x le_rfl

/-! ### The rule -/

/-- The state of a site. -/
@[ext] structure GCell where
  /-- the charge -/
  q : F2
  /-- the age of the charge -/
  age : ℕ
  /-- the carrier: its parity and the number of its steps -/
  car : Option (F2 × ℕ)
  /-- the seed that runs up, and the number of its steps -/
  up : Option ℕ
  /-- the seed that runs down -/
  dn : Option ℕ
  /-- the distance to a charge seen below -/
  u : ℕ
  /-- the distance to a charge seen above -/
  d : ℕ
  /-- the distance to a column on the left with a charge -/
  h : ℕ
  /-- the charge handed on in the last round -/
  o : F2

/-- A seed makes a step. -/
def seedStep (w : ℕ) : Option ℕ → Option ℕ
  | some e => if e < w then some (e + 1) else none
  | none => none

/-- A carrier makes a step. -/
def carStep (w : ℕ) : Option (F2 × ℕ) → Option (F2 × ℕ)
  | some (b, n) => if n < w then some (b, n + 1) else none
  | none => none

/-- The age of the charge after an insertion. -/
def gAge (a : F2) (s : GCell) : ℕ := if a = 0 then s.age + 1 else 0

/-- One step of sight. -/
def see (P : Prop) [Decidable P] (n : ℕ) : ℕ := if P then 1 else n + 1

/-- A charge is seen in the column. -/
def Col (w : ℕ) (s : GCell) : Prop := s.q = 1 ∨ s.u ≤ w ∨ s.d ≤ w

instance (w : ℕ) (s : GCell) : Decidable (Col w s) := by unfold Col; infer_instance

/-- Something of a wave arrives: from the left `l`, from below `b` or from above `t`. -/
def Arrives (w : ℕ) (l b t : GCell) : Prop :=
  carStep w l.car ≠ none ∨ seedStep w b.up ≠ none ∨ seedStep w t.dn ≠ none

instance (w : ℕ) (l b t : GCell) : Decidable (Arrives w l b t) := by
  unfold Arrives; infer_instance

/-- The charge sees no other charge before it. -/
def Free₂ (w : ℕ) (l b : GCell) : Prop := w < see (b.q = 1) b.u ∧ w < see (Col w l) l.h

instance (w : ℕ) (l b : GCell) : Decidable (Free₂ w l b) := by unfold Free₂; infer_instance

/-- The charge that is handed on by a carrier. -/
def carOut (w : ℕ) : Option (F2 × ℕ) → F2
  | some (b, n) => if n = w then b else 0
  | none => 0

/-- **The rule**: the new state from the insertion `a`, the state `s` and the states of the
neighbours on the left `l`, below `b` and above `t`. -/
def gnext (w : ℕ) (a : F2) (s l b t : GCell) : GCell :=
  let u' := see (b.q = 1) b.u
  let d' := see (t.q = 1) t.d
  let h' := see (Col w l) l.h
  if Arrives w l b t then
    let car := match carStep w l.car with
      | some (β, n) => (β + s.q + a, n)
      | none => (s.q + a, 0)
    ⟨0, 0, some car, seedStep w b.up, seedStep w t.dn, u', d', h', carOut w (some car)⟩
  else if s.q + a = 1 ∧ 3 * w ≤ gAge a s ∧ Free₂ w l b then
    ⟨0, 0, some (1, 0), some 0, some 0, u', d', h', carOut w (some (1, 0))⟩
  else if s.q + a = 1 ∧ 6 * w + 1 ≤ gAge a s then ⟨0, 0, none, none, none, u', d', h', 1⟩
  else ⟨s.q + a, gAge a s, none, none, none, u', d', h', 0⟩

/-- The parity that moves to the right in the next round. -/
def gmoving (w : ℕ) (s : GCell) : F2 :=
  match s.car with
  | some (b, n) => if n < w then b else 0
  | none => 0

/-- The empty state. -/
def gempty (N : ℕ) : GCell := ⟨0, 0, none, none, none, N, N, N, 0⟩

theorem carStep_eq_some {w : ℕ} {c : Option (F2 × ℕ)} {b : F2} {n : ℕ}
    (h : carStep w c = some (b, n)) : ∃ m, c = some (b, m) ∧ m < w ∧ n = m + 1 := by
  rcases c with _ | ⟨b', m⟩
  · exact absurd h (by simp [carStep])
  · dsimp only [carStep] at h
    split_ifs at h with hm
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨m, rfl, hm, rfl⟩

theorem seedStep_eq_some {w : ℕ} {c : Option ℕ} {n : ℕ} (h : seedStep w c = some n) :
    ∃ m, c = some m ∧ m < w ∧ n = m + 1 := by
  rcases c with _ | m
  · exact absurd h (by simp [seedStep])
  · dsimp only [seedStep] at h
    split_ifs at h with hm
    simp only [Option.some.injEq] at h
    exact ⟨m, rfl, hm, h.symm⟩

/-- The parity moving in from the left. -/
theorem gmoving_eq (w : ℕ) (l : GCell) : gmoving w l =
    match carStep w l.car with
    | some (b, _) => b
    | none => 0 := by
  unfold gmoving
  rcases l.car with _ | ⟨b, n⟩
  · rfl
  · simp only [carStep]
    split_ifs <;> rfl

/-- **Conservation of charge.** -/
theorem gconservation (w : ℕ) (a : F2) (s l b t : GCell) :
    a + (gnext w a s l b t).o =
      (gnext w a s l b t).q + s.q + gmoving w (gnext w a s l b t) + gmoving w l := by
  have hsplit : ∀ (β : F2) (n : ℕ), n ≤ w →
      carOut w (some (β, n)) + (if n < w then β else 0) = β := by
    intro β n hn
    unfold carOut
    by_cases h : n = w
    · simp [h]
    · simp [h, show n < w by omega]
  have key : ∀ β q a o m : F2, o + m = β + q + a → a + o = 0 + q + m + β := by decide
  have key0 : ∀ q a o m : F2, o + m = q + a → a + o = 0 + q + m + 0 := by decide
  have key1 : ∀ q a o m : F2, q + a = 1 → o + m = 1 → a + o = 0 + q + m + 0 := by decide
  have key2 : ∀ q a : F2, q + a = 1 → a + 1 = 0 + q + 0 + 0 := by decide
  have key3 : ∀ q a : F2, a + 0 = q + a + q + 0 + 0 := by decide
  rw [gmoving_eq w l]
  unfold gnext
  by_cases h1 : Arrives w l b t
  · simp only [h1, ite_true]
    rcases hc : carStep w l.car with _ | ⟨β, n⟩
    · exact key0 _ _ _ _ (hsplit _ 0 (Nat.zero_le _))
    · obtain ⟨m, -, hm, rfl⟩ := carStep_eq_some hc
      exact key _ _ _ _ _ (hsplit _ (m + 1) hm)
  · have hc : carStep w l.car = none := by
      by_contra hc; exact h1 (Or.inl hc)
    simp only [h1, ite_false, hc]
    split_ifs with h2 h3
    · exact key1 _ _ _ _ h2.1 (hsplit 1 0 (Nat.zero_le _))
    · exact key2 _ _ h3.1
    · exact key3 _ _

variable {L : ℕ}

/-- **The run** on the insertions `I`: the states after the rounds `0, …, t - 1`. -/
def gcells (w N : ℕ) (I : ℕ → ZMod L → ZMod L → F2) : ℕ → ZMod L → ZMod L → GCell
  | 0 => fun _ _ => gempty N
  | t + 1 => fun x y => gnext w (I t x y) (gcells w N I t x y) (gcells w N I t (x - 1) y)
      (gcells w N I t x (y - 1)) (gcells w N I t x (y + 1))

/-! ### Activity is near insertions -/

/-- What is known about the state of `(x, y)` after `t` rounds. -/
structure GCover (w : ℕ) (I : ℕ → ZMod L → ZMod L → F2) (t : ℕ) (x y : ZMod L) (s : GCell) :
    Prop where
  charge : s.q = 1 → s.age ≤ 6 * w ∧ ∃ t₀, t₀ + s.age + 1 = t ∧ I t₀ x y = 1
  carrier : ∀ b n, s.car = some (b, n) → n ≤ w ∧ ∃ (t₀ : ℕ) (e : ℤ), |e| ≤ w ∧
    I t₀ (x - (n : ZMod L)) (y - (e : ZMod L)) = 1 ∧ t₀ + 1 ≤ t ∧ t ≤ t₀ + 7 * w + n + 2
  parity : ∀ n, s.car = some (1, n) → ∃ t₀ m : ℕ, m ≤ n ∧ I t₀ (x - (m : ZMod L)) y = 1 ∧
    t₀ + 1 ≤ t ∧ t ≤ t₀ + 6 * w + m + 2
  up : ∀ e, s.up = some e → e ≤ w ∧ ∃ t₀, I t₀ x (y - (e : ZMod L)) = 1 ∧ t₀ + 1 ≤ t ∧
    t ≤ t₀ + 6 * w + e + 2
  dn : ∀ e, s.dn = some e → e ≤ w ∧ ∃ t₀, I t₀ x (y + (e : ZMod L)) = 1 ∧ t₀ + 1 ≤ t ∧
    t ≤ t₀ + 6 * w + e + 2
  out : s.o = 1 → ∃ t₀ m : ℕ, m ≤ w ∧ I t₀ (x - (m : ZMod L)) y = 1 ∧ t₀ + 1 ≤ t ∧
    t ≤ t₀ + 7 * w + 2

/-- **All activity is near insertions**, and parities come from the same row. -/
theorem gcover {w : ℕ} (N : ℕ) (hw : 1 ≤ w) (I : ℕ → ZMod L → ZMod L → F2) (t : ℕ) :
    ∀ x y, GCover w I t x y (gcells w N I t x y) := by
  have h01 : ¬ (0 : F2) = 1 := by decide
  induction t with
  | zero =>
    intro x y
    exact ⟨fun h => absurd h h01, fun _ _ h => absurd h (by simp [gcells, gempty]),
      fun _ h => absurd h (by simp [gcells, gempty]),
      fun _ h => absurd h (by simp [gcells, gempty]),
      fun _ h => absurd h (by simp [gcells, gempty]), fun h => absurd h h01⟩
  | succ t ih =>
    intro x y
    have hx := ih x y
    have hl := ih (x - 1) y
    have hb := ih x (y - 1)
    have ha := ih x (y + 1)
    change GCover w I (t + 1) x y (gnext w (I t x y) (gcells w N I t x y)
      (gcells w N I t (x - 1) y) (gcells w N I t x (y - 1)) (gcells w N I t x (y + 1)))
    generalize gcells w N I t x y = s at hx ⊢
    generalize gcells w N I t (x - 1) y = l at hl ⊢
    generalize gcells w N I t x (y - 1) = b at hb ⊢
    generalize gcells w N I t x (y + 1) = a at ha ⊢
    -- a charge present after the insertion
    have hpres : s.q + I t x y = 1 → gAge (I t x y) s ≤ 6 * w + 1 ∧
        ∃ t₀, t₀ + gAge (I t x y) s + 1 = t + 1 ∧ I t₀ x y = 1 := by
      intro h
      unfold gAge
      rcases F2.eq_zero_or_eq_one (I t x y) with hI | hI
      · rw [hI, add_zero] at h
        obtain ⟨h1, t₀, h2, h3⟩ := hx.charge h
        rw [ite_eq_left hI]
        exact ⟨by omega, t₀, by omega, h3⟩
      · rw [ite_eq_right (by rw [hI]; decide)]
        exact ⟨by omega, t, rfl, hI⟩
    have hup : ∀ e, seedStep w b.up = some e → e ≤ w ∧ ∃ t₀, I t₀ x (y - (e : ZMod L)) = 1 ∧
        t₀ + 1 ≤ t + 1 ∧ t + 1 ≤ t₀ + 6 * w + e + 2 := by
      intro e he
      obtain ⟨m, h1, h2, rfl⟩ := seedStep_eq_some he
      obtain ⟨-, t₀, h3, h4, h5⟩ := hb.up m h1
      refine ⟨h2, t₀, ?_, by omega, by omega⟩
      rw [show y - ((m + 1 : ℕ) : ZMod L) = y - 1 - (m : ZMod L) by push_cast; ring]
      exact h3
    have hdn : ∀ e, seedStep w a.dn = some e → e ≤ w ∧ ∃ t₀, I t₀ x (y + (e : ZMod L)) = 1 ∧
        t₀ + 1 ≤ t + 1 ∧ t + 1 ≤ t₀ + 6 * w + e + 2 := by
      intro e he
      obtain ⟨m, h1, h2, rfl⟩ := seedStep_eq_some he
      obtain ⟨-, t₀, h3, h4, h5⟩ := ha.dn m h1
      refine ⟨h2, t₀, ?_, by omega, by omega⟩
      rw [show y + ((m + 1 : ℕ) : ZMod L) = y + 1 + (m : ZMod L) by push_cast; ring]
      exact h3
    have hout : ∀ β n, carOut w (some (β, n)) = 1 → n = w ∧ β = 1 := by
      intro β n h
      dsimp only [carOut] at h
      split_ifs at h with h1
      · exact ⟨h1, h⟩
      · exact absurd h h01
    have hsum : ∀ β q i : F2, β + q + i = 1 → β = 1 ∨ q + i = 1 := by decide
    unfold gnext
    split_ifs with h1 h2 h3
    · -- a wave arrives
      rcases hc : carStep w l.car with _ | ⟨β, n⟩
      · -- a carrier starts at a seed
        have hpar : s.q + I t x y = 1 → ∃ t₀ m : ℕ, m ≤ 0 ∧ I t₀ (x - (m : ZMod L)) y = 1 ∧
            t₀ + 1 ≤ t + 1 ∧ t + 1 ≤ t₀ + 6 * w + m + 2 := by
          intro h
          obtain ⟨h4, t₀, h5, h6⟩ := hpres h
          exact ⟨t₀, 0, le_rfl, by simpa using h6, by omega, by omega⟩
        refine ⟨fun h => absurd h h01, fun b' n' hcar => ?_, fun n' hcar => ?_, hup, hdn,
          fun h => ?_⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at hcar
          obtain ⟨-, rfl⟩ := hcar
          refine ⟨Nat.zero_le _, ?_⟩
          rcases h1 with h1 | h1 | h1
          · exact absurd hc h1
          · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 h1
            obtain ⟨h4, t₀, h5, h6, h7⟩ := hup e he
            exact ⟨t₀, e, by rw [Nat.abs_cast]; exact_mod_cast h4, by simpa using h5, by omega,
              by omega⟩
          · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 h1
            obtain ⟨h4, t₀, h5, h6, h7⟩ := hdn e he
            exact ⟨t₀, -e, by rw [abs_neg, Nat.abs_cast]; exact_mod_cast h4, by simpa using h5,
              by omega, by omega⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at hcar
          obtain ⟨h4, rfl⟩ := hcar
          exact hpar h4
        · obtain ⟨h4, h5⟩ := hout _ _ h
          omega
      · -- a carrier moves on
        obtain ⟨m, h4, h5, rfl⟩ := carStep_eq_some hc
        have hshift : ∀ k : ℕ, x - ((k + 1 : ℕ) : ZMod L) = x - 1 - (k : ZMod L) := fun k => by
          push_cast; ring
        have hpar : β + s.q + I t x y = 1 → ∃ t₀ m' : ℕ, m' ≤ m + 1 ∧
            I t₀ (x - (m' : ZMod L)) y = 1 ∧ t₀ + 1 ≤ t + 1 ∧
              t + 1 ≤ t₀ + 6 * w + m' + 2 := by
          intro h
          rcases hsum _ _ _ h with h | h
          · obtain ⟨t₀, m', h6, h7, h8, h9⟩ := hl.parity m (h ▸ h4)
            exact ⟨t₀, m' + 1, by omega, by rw [hshift]; exact h7, by omega, by omega⟩
          · obtain ⟨h6, t₀, h7, h8⟩ := hpres h
            exact ⟨t₀, 0, by omega, by simpa using h8, by omega, by omega⟩
        refine ⟨fun h => absurd h h01, fun b' n' hcar => ?_, fun n' hcar => ?_, hup, hdn,
          fun h => ?_⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at hcar
          obtain ⟨-, rfl⟩ := hcar
          obtain ⟨-, t₀, e, h6, h7, h8, h9⟩ := hl.carrier β m h4
          exact ⟨h5, t₀, e, h6, by rw [hshift]; exact h7, by omega, by omega⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at hcar
          obtain ⟨h6, rfl⟩ := hcar
          exact hpar h6
        · obtain ⟨h6, h7⟩ := hout _ _ h
          obtain ⟨t₀, m', h8, h9, h10, h11⟩ := hpar h7
          exact ⟨t₀, m', by omega, h9, h10, by omega⟩
    · -- a wave starts
      obtain ⟨h4, t₀, h5, h6⟩ := hpres h2.1
      refine ⟨fun h => absurd h h01, fun b' n' hcar => ?_, fun n' hcar => ?_, fun e he => ?_,
        fun e he => ?_, fun h => ?_⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at hcar
        obtain ⟨-, rfl⟩ := hcar
        exact ⟨Nat.zero_le _, t₀, 0, by simp, by simpa using h6, by omega, by omega⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at hcar
        obtain ⟨-, rfl⟩ := hcar
        exact ⟨t₀, 0, le_rfl, by simpa using h6, by omega, by omega⟩
      · obtain rfl := Option.some.inj he
        exact ⟨Nat.zero_le _, t₀, by simpa using h6, by omega, by omega⟩
      · obtain rfl := Option.some.inj he
        exact ⟨Nat.zero_le _, t₀, by simpa using h6, by omega, by omega⟩
      · have := (hout _ _ h).1
        omega
    · -- a charge is handed on
      obtain ⟨h4, t₀, h5, h6⟩ := hpres h3.1
      exact ⟨fun h => absurd h h01, fun _ _ h => absurd h (by simp), fun _ h => absurd h (by simp),
        fun _ h => absurd h (by simp), fun _ h => absurd h (by simp),
        fun _ => ⟨t₀, 0, Nat.zero_le _, by simpa using h6, by omega, by omega⟩⟩
    · refine ⟨fun h => ?_, fun _ _ h => absurd h (by simp), fun _ h => absurd h (by simp),
        fun _ h => absurd h (by simp), fun _ h => absurd h (by simp), fun h => absurd h h01⟩
      obtain ⟨h5, h6⟩ := hpres h
      refine ⟨?_, h6⟩
      by_contra h7
      exact h3 ⟨h, by simp only at h7; omega⟩

end LocalDecoder.Sweep
