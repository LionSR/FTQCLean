/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Decoder.Level

/-!
# From one level to the next

A *chain* on the space-time of the ring `ℤ/L` consists of errors `H t x` on the edges `(x, x + 1)`
in the round `t` and of time-like edges `V t x`, wrong outcomes or waiting charges. Its boundary
`bdy H V` is a set of charges inserted in space-time.

`level_step`: let `H, V` be a chain within distance `D` of a set `E` of points, and let its boundary
be the input of a level. Let `E' ⊆ E`, and let every point `u` of `E` outside `E'` be *isolated*:
all points of `E` within distance `M` of `u` are within distance `r` of `u`. Then the charges that
the level hands on are the boundary of a chain within distance `11 D + 10 r + 12` of `E'`. The sum
over time of the new chain is that of the old chain and of the corrections of the level.

So the level removes the errors near isolated points, and what it does near the other points stays
near them.
-/

open Finset

namespace LocalDecoder.Sweep

variable {L : ℕ}

/-- The points of space-time: a round and a site. -/
abbrev Pt (L : ℕ) : Type := ℕ × ZMod L

/-- The points are within distance `ρ` in time and in space. -/
def Nr (ρ : ℕ) (u v : Pt L) : Prop :=
  u.1 ≤ v.1 + ρ ∧ v.1 ≤ u.1 + ρ ∧ ∃ k : ℤ, |k| ≤ ρ ∧ v.2 = u.2 + (k : ZMod L)

theorem Nr.symm {ρ : ℕ} {u v : Pt L} (h : Nr ρ u v) : Nr ρ v u := by
  obtain ⟨h1, h2, k, hk, h3⟩ := h
  exact ⟨h2, h1, -k, by rwa [abs_neg], by rw [h3]; push_cast; ring⟩

theorem Nr.trans {ρ ρ' : ℕ} {u v x : Pt L} (h : Nr ρ u v) (h' : Nr ρ' v x) :
    Nr (ρ + ρ') u x := by
  obtain ⟨h1, h2, k, hk, h3⟩ := h
  obtain ⟨h1', h2', k', hk', h3'⟩ := h'
  exact ⟨by omega, by omega, k + k', (abs_add_le k k').trans (by push_cast; omega),
    by rw [h3', h3]; push_cast; ring⟩

theorem Nr.mono {ρ ρ' : ℕ} (hρ : ρ ≤ ρ') {u v : Pt L} (h : Nr ρ u v) : Nr ρ' u v := by
  obtain ⟨h1, h2, k, hk, h3⟩ := h
  exact ⟨by omega, by omega, k, by omega, h3⟩

theorem nr_refl (ρ : ℕ) (u : Pt L) : Nr ρ u u :=
  ⟨by omega, by omega, 0, by simp, by simp⟩

/-- Small integers are determined by their classes. -/
theorem eq_of_cast_eq {i j : ℤ} (h : (i : ZMod L) = j) (hij : |i - j| < L) : i = j := by
  have h1 : ((i - j : ℤ) : ZMod L) = 0 := by push_cast; rw [h, sub_self]
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
  have := Int.eq_zero_of_abs_lt_dvd h2 hij
  omega

/-- **The boundary** of a chain. -/
def bdy (H V : ℕ → ZMod L → F2) (t : ℕ) (x : ZMod L) : F2 :=
  H t x + H t (x - 1) + V t x + if t = 0 then 0 else V (t - 1) x

theorem bdy_add (H V H' V' : ℕ → ZMod L → F2) (t : ℕ) (x : ZMod L) :
    bdy (fun t x => H t x + H' t x) (fun t x => V t x + V' t x) t x =
      bdy H V t x + bdy H' V' t x := by
  unfold bdy
  split_ifs <;> ring

/-- The point carries an edge of the chain. -/
def On (H V : ℕ → ZMod L → F2) (p : Pt L) : Prop := H p.1 p.2 = 1 ∨ V p.1 p.2 = 1

/-- A boundary point is next to the chain. -/
theorem exists_on_of_bdy {H V : ℕ → ZMod L → F2} {t : ℕ} {x : ZMod L} (h : bdy H V t x = 1) :
    ∃ p : Pt L, On H V p ∧ Nr 1 p (t, x) := by
  by_contra hno
  push Not at hno
  have h0 : ∀ p : Pt L, Nr 1 p (t, x) → H p.1 p.2 = 0 ∧ V p.1 p.2 = 0 := fun p hp =>
    ⟨(F2.eq_zero_or_eq_one _).resolve_right fun h => hno p (Or.inl h) hp,
      (F2.eq_zero_or_eq_one _).resolve_right fun h => hno p (Or.inr h) hp⟩
  have h1 := h0 (t, x) (nr_refl _ _)
  have h2 := h0 (t, x - 1) ⟨by simp, by simp, 1, by simp, by simp⟩
  unfold bdy at h
  rw [h1.1, h2.1, h1.2] at h
  split_ifs at h with ht
  · exact absurd h (by decide)
  · have h3 := h0 (t - 1, x) ⟨by simp only; omega, by simp only; omega, 0, by simp, by simp⟩
    rw [h3.2] at h
    exact absurd h (by decide)

/-! ### Removing a closed part -/

open Classical in
/-- The chain outside the box of radius `K` around `u`. -/
noncomputable def cut (K : ℕ) (u : Pt L) (H : ℕ → ZMod L → F2) (t : ℕ) (x : ZMod L) : F2 :=
  if Nr K u (t, x) then 0 else H t x

theorem cut_sub {K : ℕ} {u : Pt L} {H : ℕ → ZMod L → F2} {t : ℕ} {x : ZMod L}
    (h : cut K u H t x = 1) : H t x = 1 ∧ ¬ Nr K u (t, x) := by
  unfold cut at h
  split_ifs at h with h1
  · exact absurd h (by decide)
  · exact ⟨h, h1⟩

section Cut

variable {K : ℕ} {u : Pt L} {H V : ℕ → ZMod L → F2}
  (h1 : ∀ p : Pt L, On H V p → Nr (K + 2) u p → Nr K u p)
  (h2 : ∀ t x, Nr (K + 1) u (t, x) → bdy H V t x = 0)

include h1 h2

/-- A part without boundary can be removed. -/
theorem bdy_cut (t : ℕ) (x : ZMod L) :
    bdy (cut K u H) (cut K u V) t x = bdy H V t x := by
  have hn1 : Nr 1 (t, x) ((t, x - 1) : Pt L) :=
    ⟨by simp, by simp, -1, by simp, by simp [sub_eq_add_neg]⟩
  have hn2 : t ≠ 0 → Nr 1 (t, x) ((t - 1, x) : Pt L) := fun ht =>
    ⟨by simp only; omega, by simp only; omega, 0, by simp, by simp⟩
  by_cases hin : Nr (K + 1) u (t, x)
  · rw [h2 t x hin]
    have hH : ∀ p : Pt L, Nr 1 (t, x) p → cut K u H p.1 p.2 = 0 ∧ cut K u V p.1 p.2 = 0 := by
      intro p hp
      have hp' := hin.trans hp
      constructor
      · refine (F2.eq_zero_or_eq_one _).resolve_right fun h => ?_
        exact (cut_sub h).2 (h1 p (Or.inl (cut_sub h).1) hp')
      · refine (F2.eq_zero_or_eq_one _).resolve_right fun h => ?_
        exact (cut_sub h).2 (h1 p (Or.inr (cut_sub h).1) hp')
    unfold bdy
    rw [(hH (t, x) (nr_refl _ _)).1, (hH (t, x - 1) hn1).1, (hH (t, x) (nr_refl _ _)).2]
    split_ifs with ht
    · decide
    · rw [(hH (t - 1, x) (hn2 ht)).2]; decide
  · have hout : ∀ p : Pt L, Nr 1 (t, x) p → ¬ Nr K u p := fun p hp h => hin (h.trans hp.symm)
    unfold bdy cut
    rw [ite_eq_right (hout _ (nr_refl _ _)), ite_eq_right (hout _ hn1),
      ite_eq_right (hout _ (nr_refl _ _))]
    split_ifs with ht h3
    · rfl
    · exact absurd h3 (hout _ (hn2 ht))
    · rfl

/-- The removed part does not wind around the ring, and so its sum over time is zero. -/
theorem sum_cut [NeZero L] (hL : 2 * K + 2 ≤ L) {S : ℕ} (hS : u.1 + K + 2 ≤ S) (x : ZMod L) :
    ∑ t ∈ range S, cut K u H t x = ∑ t ∈ range S, H t x := by
  -- the removed part
  set G : ℕ → ZMod L → F2 := fun t x => H t x + cut K u H t x with hG
  set W : ℕ → ZMod L → F2 := fun t x => V t x + cut K u V t x with hW
  have hsupp : ∀ (F : ℕ → ZMod L → F2) t x, F t x + cut K u F t x = 1 → Nr K u (t, x) := by
    intro F t x h
    by_contra hno
    unfold cut at h
    rw [ite_eq_right hno, F2.add_self] at h
    exact absurd h (by decide)
  have hclosed : ∀ t x, bdy G W t x = 0 := fun t x => by
    rw [hG, hW, bdy_add, bdy_cut h1 h2, F2.add_self]
  have htel : ∀ (f : ℕ → F2) (S : ℕ),
      ∑ t ∈ range (S + 1), (f t + if t = 0 then 0 else f (t - 1)) = f S := by
    intro f S
    induction S with
    | zero => simp
    | succ S ih =>
      rw [sum_range_succ, ih, ite_eq_right (Nat.succ_ne_zero S), Nat.add_sub_cancel, add_comm,
        add_assoc, F2.add_self, add_zero]
  set y : ZMod L → F2 := fun x => ∑ t ∈ range S, G t x with hy
  have hstep : ∀ x, y x = y (x - 1) := by
    intro x
    obtain ⟨S', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ S by omega)
    have h3 : ∑ t ∈ range (S' + 1), bdy G W t x = 0 := sum_eq_zero fun t _ => hclosed t x
    have h4 : ∑ t ∈ range (S' + 1), bdy G W t x = y x + y (x - 1) + W S' x := by
      rw [← htel (fun t => W t x) S', hy]
      simp only [← sum_add_distrib]
      exact sum_congr rfl fun t _ => by unfold bdy; ring
    have h5 : W S' x = 0 := (F2.eq_zero_or_eq_one _).resolve_right fun h => by
      have := (hsupp V S' x h).2.1
      simp only at this
      omega
    rw [h4, h5, add_zero] at h3
    have h6 := F2.add_self (y (x - 1))
    linear_combination h3 - h6
  have hconst : ∀ (n : ℕ) (x : ZMod L), y (x + n) = y x := by
    intro n x
    induction n with
    | zero => rw [Nat.cast_zero, add_zero]
    | succ n ih =>
      rw [hstep, ← ih]
      congr 1
      push_cast
      ring
  have hzero : y (u.2 + ((K + 1 : ℕ) : ZMod L)) = 0 := by
    refine sum_eq_zero fun t _ => (F2.eq_zero_or_eq_one _).resolve_right fun h => ?_
    obtain ⟨-, -, k, hk, h3⟩ := hsupp H t _ h
    have h4 : (((K + 1 : ℕ) : ℤ) : ZMod L) = (k : ZMod L) := by
      simpa using h3
    rw [abs_le] at hk
    have := eq_of_cast_eq h4 (by rw [abs_lt]; push_cast; omega)
    push_cast at this
    omega
  have hall : y x = 0 := by
    have h3 := hconst (x - (u.2 + ((K + 1 : ℕ) : ZMod L))).val (u.2 + ((K + 1 : ℕ) : ZMod L))
    rw [ZMod.natCast_zmod_val, add_sub_cancel, hzero] at h3
    exact h3
  have h3 : ∑ t ∈ range S, H t x + ∑ t ∈ range S, cut K u H t x = 0 := by
    rw [← sum_add_distrib]; exact hall
  have h4 := F2.add_self (∑ t ∈ range S, H t x)
  linear_combination h3 - h4

end Cut

/-! ### One level -/

/-- The charges handed on by the level of width `w` in the round `t`. -/
def handed (w N : ℕ) (I : ℕ → ZMod L → F2) (t : ℕ) (x : ZMod L) : F2 := (cells w N I (t + 1) x).o

/-- The corrections of the level on the edges `(x, x + 1)` in the round `t`. -/
def moves (w N : ℕ) (I : ℕ → ZMod L → F2) (t : ℕ) (x : ZMod L) : F2 :=
  moving w (cells w N I (t + 1) x)

/-- The time-like part of the world lines of the charges. -/
def waits (w N : ℕ) (I : ℕ → ZMod L → F2) (t : ℕ) (x : ZMod L) : F2 :=
  (cells w N I (t + 1) x).q + moves w N I t (x - 1)

/-- **The world lines join the insertions to the charges handed on.** -/
theorem bdy_worldlines {w : ℕ} (N : ℕ) (hw : 1 ≤ w) (I : ℕ → ZMod L → F2) (t : ℕ) (x : ZMod L) :
    bdy (moves w N I) (waits w N I) t x = I t x + handed w N I t x := by
  have h := conservation hw (I t x) (cells w N I t x) (cells w N I t (x - 1))
  change I t x + handed w N I t x = (cells w N I (t + 1) x).q + (cells w N I t x).q +
    moves w N I t x + moving w (cells w N I t (x - 1)) at h
  rw [h]
  have h1 := F2.add_self (moves w N I t (x - 1))
  unfold bdy waits
  cases t with
  | zero =>
    have h2 : (cells w N I 0 x).q = 0 := rfl
    have h3 : moving w (cells w N I 0 (x - 1)) = 0 := by
      unfold moving; exact ite_eq_right fun h => Bool.false_ne_true h.1
    rw [h2, h3, ite_eq_left rfl]
    linear_combination h1
  | succ t =>
    rw [ite_eq_right (Nat.succ_ne_zero t), Nat.add_sub_cancel]
    change _ = _ + moves w N I t (x - 1)
    linear_combination h1

theorem of_moves {w : ℕ} (N : ℕ) (hw : 1 ≤ w) (I : ℕ → ZMod L → F2) {t : ℕ} {x : ZMod L}
    (h : moves w N I t x = 1) : ∃ t₀ n : ℕ, n < w ∧ I t₀ (x - (n : ZMod L)) = 1 ∧ t₀ ≤ t ∧
      t ≤ t₀ + 5 * w := by
  unfold moves moving at h
  split_ifs at h with h1
  · obtain ⟨-, t₀, h2, h3, h4⟩ := (cover hw I (N := N) (t + 1) x).carrier h1.1
    exact ⟨t₀, _, h1.2, h2, by omega, by omega⟩
  · exact absurd h (by decide)

/-- World lines are near insertions. -/
theorem near_worldlines {w : ℕ} (N : ℕ) (hw : 1 ≤ w) (I : ℕ → ZMod L → F2) {p : Pt L}
    (h : On (moves w N I) (waits w N I) p) :
    ∃ q : Pt L, I q.1 q.2 = 1 ∧ Nr (5 * w + 1) q p := by
  obtain ⟨t, x⟩ := p
  have hmov : ∀ y, moves w N I t y = 1 → ∀ e : ℕ, e ≤ 1 → x = y + (e : ZMod L) →
      ∃ q : Pt L, I q.1 q.2 = 1 ∧ Nr (5 * w + 1) q (t, x) := by
    intro y hy e he hxy
    obtain ⟨t₀, n, h1, h2, h3, h4⟩ := of_moves N hw I hy
    refine ⟨(t₀, _), h2, by simp only; omega, by simp only; omega, ((n + e : ℕ) : ℤ), ?_, ?_⟩
    · rw [abs_of_nonneg (by positivity)]; push_cast; omega
    · rw [hxy]; push_cast; ring
  rcases h with h | h
  · exact hmov x h 0 (Nat.zero_le _) (by simp)
  · by_cases h1 : moves w N I t (x - 1) = 1
    · exact hmov _ h1 1 le_rfl (by simp)
    · have h2 : (cells w N I (t + 1) x).q = 1 := by
        have h3 : _ + moves w N I t (x - 1) = 1 := h
        rwa [(F2.eq_zero_or_eq_one _).resolve_right h1, add_zero] at h3
      obtain ⟨h3, t₀, h4, h5⟩ := (cover hw I (N := N) (t + 1) x).charge h2
      exact ⟨(t₀, x), h5, by simp only; omega, by simp only; omega, 0,
        by rw [abs_zero]; positivity, by simp⟩

/-- A charge handed on is near an insertion. -/
theorem near_handed {w : ℕ} (N : ℕ) (hw : 1 ≤ w) (I : ℕ → ZMod L → F2) {t : ℕ} {x : ZMod L}
    (h : handed w N I t x = 1) : ∃ t₀ n : ℕ, n ≤ w ∧ I t₀ (x - (n : ZMod L)) = 1 ∧ t₀ ≤ t ∧
      t ≤ t₀ + 5 * w + 1 := by
  obtain ⟨t₀, n, h1, h2, h3, h4⟩ := (cover hw I (N := N) (t + 1) x).out h
  exact ⟨t₀, n, h1, h2, by omega, by omega⟩

/-- The assumptions on a level: the errors `H, V` are within distance `D` of `E`, and the points of
`E` outside `E'` are isolated. -/
structure StepData (ρ D r M N : ℕ) (E E' : Finset (Pt L)) (H V I : ℕ → ZMod L → F2) : Prop where
  hρ : ρ = r + D + 1
  hM : 21 * ρ + D + 5 ≤ M
  hL : 22 * ρ + 6 ≤ L
  hN : 2 * ρ < N
  isolated : ∀ u ∈ E, u ∉ E' → ∀ v ∈ E, Nr M u v → Nr r u v
  boundary : ∀ t x, bdy H V t x = I t x
  near : ∀ p, On H V p → ∃ v ∈ E, Nr D v p

section Step

variable {ρ D r M N : ℕ} {E E' : Finset (Pt L)} {H V I : ℕ → ZMod L → F2}

theorem StepData.near_insertion (h : StepData ρ D r M N E E' H V I) {p : Pt L}
    (hp : I p.1 p.2 = 1) : ∃ v ∈ E, Nr (D + 1) v p := by
  rw [← h.boundary] at hp
  obtain ⟨q, h1, h2⟩ := exists_on_of_bdy hp
  obtain ⟨v, hv, h3⟩ := h.near q h1
  exact ⟨v, hv, h3.trans h2⟩

/-- Near an isolated point all insertions are within distance `ρ`. -/
theorem StepData.insertion_near (h : StepData ρ D r M N E E' H V I) {u p : Pt L} (hu : u ∈ E)
    (hu' : u ∉ E') {m : ℕ} (hm : m + D + 1 ≤ M) (hup : Nr m u p) (hp : I p.1 p.2 = 1) :
    Nr ρ u p := by
  obtain ⟨v, hv, h1⟩ := h.near_insertion hp
  have h2 := h.isolated u hu hu' v hv ((hup.trans h1.symm).mono (by omega))
  exact (h2.trans h1).mono (by have := h.hρ; omega)

/-- Near an isolated point the chain and the world lines are within distance `11 ρ + 1`. -/
theorem StepData.shell (h : StepData ρ D r M N E E' H V I) {u p : Pt L} (hu : u ∈ E)
    (hu' : u ∉ E')
    (hp : On H V p ∨ On (moves (2 * ρ) N I) (waits (2 * ρ) N I) p)
    (hup : Nr (11 * ρ + 1 + 2) u p) : Nr (11 * ρ + 1) u p := by
  have hρ := h.hρ
  have hM := h.hM
  rcases hp with hp | hp
  · obtain ⟨v, hv, h1⟩ := h.near p hp
    have h2 := h.isolated u hu hu' v hv ((hup.trans h1.symm).mono (by omega))
    exact (h2.trans h1).mono (by omega)
  · obtain ⟨q, hq, h1⟩ := near_worldlines N (by omega) I hp
    have h2 := h.insertion_near hu hu' (m := 11 * ρ + 1 + 2 + (5 * (2 * ρ) + 1)) (by omega)
      (hup.trans h1.symm) hq
    exact (h2.trans h1).mono (by omega)

/-- **The box around an isolated point is isolated.** -/
theorem StepData.isolated_box (h : StepData ρ D r M N E E' H V I) {u : Pt L} (hu : u ∈ E)
    (hu' : u ∉ E') :
    Isolated (2 * ρ) (16 * ρ + 3) (u.1 - ρ) (u.2 - (ρ : ZMod L)) I := by
  have hρ := h.hρ
  have hM := h.hM
  have hL := h.hL
  refine ⟨by omega, fun t j hI hj1 hj2 ht1 ht2 => ?_, ?_⟩
  · have h1 : Nr (17 * ρ + 3) u (t, u.2 - (ρ : ZMod L) + (j : ZMod L)) :=
      ⟨by simp only; omega, by simp only; omega, j - ρ, by rw [abs_le]; push_cast; omega,
        by push_cast; ring⟩
    obtain ⟨h2, h3, k, hk, h4⟩ := h.insertion_near hu hu' (by omega) h1 hI
    simp only at h2 h3 h4
    have h5 : ((j : ℤ) : ZMod L) = ((ρ + k : ℤ) : ZMod L) := by
      push_cast
      linear_combination h4
    rw [abs_le] at hk
    have := eq_of_cast_eq h5 (by rw [abs_lt]; omega)
    push_cast
    omega
  · -- the number of insertions is even
    have hH : ∀ t j, u.1 - ρ ≤ t → t ≤ u.1 - ρ + 2 * ρ → (j = -1 ∨ j = 2 * (ρ : ℤ)) →
        H t (u.2 - (ρ : ZMod L) + (j : ZMod L)) = 0 := by
      intro t j h1 h2 hj
      refine (F2.eq_zero_or_eq_one _).resolve_right fun h3 => ?_
      obtain ⟨v, hv, h4⟩ := h.near (t, _) (Or.inl h3)
      have h5 : Nr (2 * ρ + 1) u (t, u.2 - (ρ : ZMod L) + (j : ZMod L)) :=
        ⟨by simp only; omega, by simp only; omega, j - ρ, by rw [abs_le]; push_cast; omega,
          by push_cast; ring⟩
      obtain ⟨-, -, k, hk, h6⟩ :=
        (h.isolated u hu hu' v hv ((h5.trans h4.symm).mono (by omega))).trans h4
      have h7 : ((j : ℤ) : ZMod L) = ((ρ + k : ℤ) : ZMod L) := by
        push_cast
        simp only at h6
        linear_combination h6
      rw [abs_le] at hk
      have := eq_of_cast_eq h7 (by rw [abs_lt]; push_cast at hk ⊢; omega)
      push_cast at hk
      omega
    have hV : ∀ t j, (t + ρ + 1 = u.1 ∨ t = u.1 - ρ + 2 * ρ) → 0 ≤ j → j ≤ 2 * (ρ : ℤ) →
        V t (u.2 - (ρ : ZMod L) + (j : ZMod L)) = 0 := by
      intro t j ht h1 h2
      refine (F2.eq_zero_or_eq_one _).resolve_right fun h3 => ?_
      obtain ⟨v, hv, h4⟩ := h.near (t, _) (Or.inr h3)
      have h5 : Nr (2 * ρ + 1) u (t, u.2 - (ρ : ZMod L) + (j : ZMod L)) :=
        ⟨by simp only; omega, by simp only; omega, j - ρ, by rw [abs_le]; push_cast; omega,
          by push_cast; ring⟩
      obtain ⟨h6, h7, -⟩ :=
        (h.isolated u hu hu' v hv ((h5.trans h4.symm).mono (by omega))).trans h4
      simp only at h6 h7
      omega
    have htelH : ∀ (f : ℤ → F2) (m : ℕ),
        ∑ n ∈ range m, (f (n : ℤ) + f ((n : ℤ) - 1)) = f ((m : ℤ) - 1) + f (-1) := by
      intro f m
      induction m with
      | zero => simp [F2.add_self]
      | succ m ih =>
        rw [sum_range_succ, ih]
        push_cast
        rw [add_sub_cancel_right]
        have := F2.add_self (f ((m : ℤ) - 1))
        linear_combination this
    have htelV : ∀ (f : ℕ → F2) (s m : ℕ), (s = 0 ∨ f (s - 1) = 0) →
        ∑ i ∈ range (m + 1), (f (s + i) + if s + i = 0 then 0 else f (s + i - 1)) =
          f (s + m) := by
      intro f s m hs
      induction m with
      | zero =>
        rw [zero_add, sum_range_one, add_zero]
        split_ifs with h0
        · rw [add_zero]
        · rw [hs.resolve_left h0, add_zero]
      | succ m ih =>
        rw [sum_range_succ, ih, ite_eq_right (by omega),
          show s + (m + 1) - 1 = s + m by omega]
        have := F2.add_self (f (s + m))
        linear_combination this
    set s := u.1 - ρ with hs
    set a := u.2 - (ρ : ZMod L) with ha
    have hA : ∑ n ∈ range (2 * ρ + 1), ∑ i ∈ range (2 * ρ + 1),
        (H (s + i) (a + ((n : ℕ) : ZMod L)) + H (s + i) (a + ((n : ℕ) : ZMod L) - 1)) = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun i hi => ?_
      have hi' := mem_range.1 hi
      have h1 := htelH (fun j => H (s + i) (a + (j : ZMod L))) (2 * ρ + 1)
      simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, ← add_sub_assoc] at h1
      rw [h1]
      have h2 := hH (s + i) (2 * (ρ : ℤ)) (by omega) (by omega) (Or.inr rfl)
      have h3 := hH (s + i) (-1) (by omega) (by omega) (Or.inl rfl)
      rw [h3, add_zero]
      convert h2 using 2
      push_cast
      ring
    have hB : ∑ n ∈ range (2 * ρ + 1), ∑ i ∈ range (2 * ρ + 1),
        (V (s + i) (a + ((n : ℕ) : ZMod L)) +
          if s + i = 0 then 0 else V (s + i - 1) (a + ((n : ℕ) : ZMod L))) = 0 := by
      refine sum_eq_zero fun n hn => ?_
      have hn' := mem_range.1 hn
      rw [htelV (fun t => V t (a + ((n : ℕ) : ZMod L))) s (2 * ρ) ?_]
      · have := hV (s + 2 * ρ) (n : ℤ) (Or.inr rfl) (by omega) (by omega)
        simpa using this
      · by_cases h0 : s = 0
        · exact Or.inl h0
        · have := hV (s - 1) (n : ℤ) (Or.inl (by omega)) (by omega) (by omega)
          exact Or.inr (by simpa using this)
    calc ∑ n ∈ range (2 * ρ + 1), ∑ i ∈ range (2 * ρ + 1), I (s + i) (a + ((n : ℕ) : ZMod L))
        = 0 + 0 := by
          nth_rewrite 1 [← hA]
          rw [← hB]
          simp only [← sum_add_distrib]
          refine sum_congr rfl fun n _ => sum_congr rfl fun i _ => ?_
          rw [← h.boundary]
          unfold bdy
          ring
      _ = 0 := add_zero 0

/-- **Near an isolated point nothing is handed on.** -/
theorem StepData.handed_eq_zero (h : StepData ρ D r M N E E' H V I) {u : Pt L} (hu : u ∈ E)
    (hu' : u ∉ E') {t : ℕ} {x : ZMod L} (hup : Nr (11 * ρ + 1 + 1) u (t, x)) :
    handed (2 * ρ) N I t x = 0 := by
  have hρ := h.hρ
  have hM := h.hM
  refine (F2.eq_zero_or_eq_one _).resolve_right fun h1 => ?_
  obtain ⟨t₀, n, hn, h2, h3, h4⟩ := near_handed N (by omega) I h1
  have h5 : Nr (5 * (2 * ρ) + 1) (t, x) (t₀, x - (n : ZMod L)) :=
    ⟨by simp only; omega, by simp only; omega, -(n : ℤ), by rw [abs_neg, Nat.abs_cast]; omega,
      by push_cast; ring⟩
  obtain ⟨h6, h7, k, hk, h8⟩ := h.insertion_near hu hu' (by omega) (hup.trans h5) h2
  simp only at h6 h7 h8
  rw [abs_le] at hk
  have h9 := (h.isolated_box hu hu').out_eq_zero (N := N) (by omega) h.hN (t := t + 1)
    (j := ρ + k + n) (by omega) (by push_cast; omega) (by omega) (by omega)
  have h10 : x = u.2 - (ρ : ZMod L) + ((ρ + k + n : ℤ) : ZMod L) := by
    push_cast
    linear_combination h8
  unfold at' at h9
  rw [← h10] at h9
  unfold handed at h1
  rw [h9] at h1
  exact absurd h1 (by decide)

/-- **One level.** The charges handed on are the boundary of a chain near `E'`, whose sum over time
is that of the errors and the corrections. -/
theorem level_step [NeZero L] (h : StepData ρ D r M N E E' H V I) :
    ∃ H' V' : ℕ → ZMod L → F2,
      (∀ t x, bdy H' V' t x = handed (2 * ρ) N I t x) ∧
      (∀ p, On H' V' p → ∃ v ∈ E', Nr (11 * D + 10 * r + 12) v p) ∧
      ∀ S, (∀ v ∈ E, v.1 + (11 * ρ + 1) + 2 ≤ S) → ∀ x, ∑ t ∈ range S, H' t x =
        ∑ t ∈ range S, H t x + ∑ t ∈ range S, moves (2 * ρ) N I t x := by
  classical
  have hρ := h.hρ
  have hM := h.hM
  have hL := h.hL
  set H₀ : ℕ → ZMod L → F2 := fun t x => H t x + moves (2 * ρ) N I t x with hH₀
  set V₀ : ℕ → ZMod L → F2 := fun t x => V t x + waits (2 * ρ) N I t x with hV₀
  have hon : ∀ p, On H₀ V₀ p →
      On H V p ∨ On (moves (2 * ρ) N I) (waits (2 * ρ) N I) p := by
    have key : ∀ a b : F2, a + b = 1 → a = 1 ∨ b = 1 := by decide
    rintro p (hp | hp)
    · exact (key _ _ hp).imp Or.inl Or.inl
    · exact (key _ _ hp).imp Or.inr Or.inr
  have hbd₀ : ∀ t x, bdy H₀ V₀ t x = handed (2 * ρ) N I t x := fun t x => by
    rw [hH₀, hV₀, bdy_add, h.boundary, bdy_worldlines N (by omega), ← add_assoc, F2.add_self,
      zero_add]
  -- remove the boxes one by one
  have key : ∀ F : Finset (Pt L), (∀ u ∈ F, u ∈ E ∧ u ∉ E') → ∃ H' V' : ℕ → ZMod L → F2,
      (∀ t x, bdy H' V' t x = handed (2 * ρ) N I t x) ∧
      (∀ p, On H' V' p → On H₀ V₀ p ∧ ∀ u ∈ F, ¬ Nr (11 * ρ + 1) u p) ∧
      ∀ S, (∀ v ∈ E, v.1 + (11 * ρ + 1) + 2 ≤ S) → ∀ x, ∑ t ∈ range S, H' t x =
        ∑ t ∈ range S, H₀ t x := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact fun _ => ⟨H₀, V₀, hbd₀, fun p hp => ⟨hp, by simp⟩, fun _ _ _ => rfl⟩
    | insert u F _ ih =>
      intro hF
      obtain ⟨hu, hu'⟩ := hF u (mem_insert_self _ _)
      obtain ⟨H', V', h1, h2, h3⟩ := ih fun v hv => hF v (mem_insert_of_mem hv)
      have hc1 : ∀ p : Pt L, On H' V' p → Nr (11 * ρ + 1 + 2) u p → Nr (11 * ρ + 1) u p :=
        fun p hp => h.shell hu hu' (hon p (h2 p hp).1)
      have hc2 : ∀ t x, Nr (11 * ρ + 1 + 1) u (t, x) → bdy H' V' t x = 0 := fun t x hx => by
        rw [h1]; exact h.handed_eq_zero hu hu' hx
      refine ⟨cut (11 * ρ + 1) u H', cut (11 * ρ + 1) u V',
        fun t x => (bdy_cut hc1 hc2 t x).trans (h1 t x), fun p hp => ?_, fun S hS x => ?_⟩
      · have h4 : On H' V' p ∧ ¬ Nr (11 * ρ + 1) u p := by
          rcases hp with hp | hp
          · exact ⟨Or.inl (cut_sub hp).1, (cut_sub hp).2⟩
          · exact ⟨Or.inr (cut_sub hp).1, (cut_sub hp).2⟩
        refine ⟨(h2 p h4.1).1, fun v hv => ?_⟩
        rcases mem_insert.1 hv with rfl | hv
        · exact h4.2
        · exact (h2 p h4.1).2 v hv
      · rw [sum_cut hc1 hc2 (by omega) (hS u hu) x, h3 S hS x]
  obtain ⟨H', V', h1, h2, h3⟩ := key (E \ E') fun u hu => mem_sdiff.1 hu
  refine ⟨H', V', h1, fun p hp => ?_, fun S hS x => ?_⟩
  · obtain ⟨h4, h5⟩ := h2 p hp
    have hnear : ∃ v ∈ E, Nr (11 * D + 10 * r + 12) v p := by
      rcases hon p h4 with h6 | h6
      · obtain ⟨v, hv, h7⟩ := h.near p h6
        exact ⟨v, hv, h7.mono (by omega)⟩
      · obtain ⟨q, hq, h7⟩ := near_worldlines N (by omega) I h6
        obtain ⟨v, hv, h8⟩ := h.near_insertion hq
        exact ⟨v, hv, (h8.trans h7).mono (by omega)⟩
    obtain ⟨v, hv, h6⟩ := hnear
    refine ⟨v, ?_, h6⟩
    by_contra hv'
    exact h5 v (mem_sdiff.2 ⟨hv, hv'⟩) (h6.mono (by omega))
  · rw [h3 S hS x, hH₀, sum_add_distrib]

end Step

end LocalDecoder.Sweep
