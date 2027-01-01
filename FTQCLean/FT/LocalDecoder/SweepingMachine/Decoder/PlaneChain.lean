/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Decoder.Chain

/-!
# Chains on the space-time of the torus `(ℤ/L)²`

The plane version of the first half of `Chain.lean`. A chain has edges in both directions of the
plane and time-like edges.

* `Chain₂.sum_bdy_eq_zero`: a part of a chain without connection to the rest has an even number of
  boundary points.
* `Chain₂.bdy_cut`, `Chain₂.trivial_box`: a part without boundary can be removed. Its sum over time
  is a cycle of the torus that does not wind around it (`Trivial₂`).
-/

open Finset

namespace LocalDecoder.Sweep

variable {L : ℕ}

/-- The points of space-time: a round and a site. -/
abbrev Pt₂ (L : ℕ) : Type := ℕ × ZMod L × ZMod L

/-- The points are within distance `ρ` in time and in both directions. -/
def Nr₂ (ρ : ℕ) (u v : Pt₂ L) : Prop :=
  u.1 ≤ v.1 + ρ ∧ v.1 ≤ u.1 + ρ ∧ (∃ k : ℤ, |k| ≤ ρ ∧ v.2.1 = u.2.1 + (k : ZMod L)) ∧
    ∃ k : ℤ, |k| ≤ ρ ∧ v.2.2 = u.2.2 + (k : ZMod L)

theorem shift_symm {ρ : ℕ} {a b : ZMod L} (h : ∃ k : ℤ, |k| ≤ ρ ∧ b = a + (k : ZMod L)) :
    ∃ k : ℤ, |k| ≤ ρ ∧ a = b + (k : ZMod L) := by
  obtain ⟨k, hk, h⟩ := h
  exact ⟨-k, by rwa [abs_neg], by rw [h]; push_cast; ring⟩

theorem shift_trans {ρ ρ' : ℕ} {a b c : ZMod L} (h : ∃ k : ℤ, |k| ≤ ρ ∧ b = a + (k : ZMod L))
    (h' : ∃ k : ℤ, |k| ≤ ρ' ∧ c = b + (k : ZMod L)) :
    ∃ k : ℤ, |k| ≤ (ρ + ρ' : ℕ) ∧ c = a + (k : ZMod L) := by
  obtain ⟨k, hk, h⟩ := h
  obtain ⟨k', hk', h'⟩ := h'
  exact ⟨k + k', (abs_add_le k k').trans (by push_cast; omega), by rw [h', h]; push_cast; ring⟩

theorem Nr₂.symm {ρ : ℕ} {u v : Pt₂ L} (h : Nr₂ ρ u v) : Nr₂ ρ v u :=
  ⟨h.2.1, h.1, shift_symm h.2.2.1, shift_symm h.2.2.2⟩

theorem Nr₂.trans {ρ ρ' : ℕ} {u v x : Pt₂ L} (h : Nr₂ ρ u v) (h' : Nr₂ ρ' v x) :
    Nr₂ (ρ + ρ') u x :=
  ⟨by have := h.1; have := h'.1; omega, by have := h.2.1; have := h'.2.1; omega,
    shift_trans h.2.2.1 h'.2.2.1, shift_trans h.2.2.2 h'.2.2.2⟩

theorem Nr₂.mono {ρ ρ' : ℕ} (hρ : ρ ≤ ρ') {u v : Pt₂ L} (h : Nr₂ ρ u v) : Nr₂ ρ' u v := by
  obtain ⟨h1, h2, ⟨k, hk, h3⟩, l, hl, h4⟩ := h
  exact ⟨by omega, by omega, ⟨k, by omega, h3⟩, l, by omega, h4⟩

theorem shift_zero (ρ : ℕ) (a : ZMod L) : ∃ k : ℤ, |k| ≤ ρ ∧ a = a + (k : ZMod L) :=
  ⟨0, by simp, by simp⟩

theorem nr₂_refl (ρ : ℕ) (u : Pt₂ L) : Nr₂ ρ u u :=
  ⟨by omega, by omega, shift_zero _ _, shift_zero _ _⟩

/-- Functions on space-time. -/
abbrev Fn (L : ℕ) : Type := ℕ → ZMod L → ZMod L → F2

/-- A chain: edges `(x, y) - (x + 1, y)`, edges `(x, y) - (x, y + 1)`, and time-like edges. -/
structure Chain₂ (L : ℕ) where
  /-- the edges in the first direction -/
  h₁ : Fn L
  /-- the edges in the second direction -/
  h₂ : Fn L
  /-- the time-like edges -/
  v : Fn L

namespace Chain₂

/-- **The boundary**. -/
def bdy (c : Chain₂ L) : Fn L := fun t x y =>
  c.h₁ t x y + c.h₁ t (x - 1) y + (c.h₂ t x y + c.h₂ t x (y - 1)) +
    (c.v t x y + if t = 0 then 0 else c.v (t - 1) x y)

/-- The sum of two chains. -/
def add (c c' : Chain₂ L) : Chain₂ L where
  h₁ t x y := c.h₁ t x y + c'.h₁ t x y
  h₂ t x y := c.h₂ t x y + c'.h₂ t x y
  v t x y := c.v t x y + c'.v t x y

theorem bdy_add (c c' : Chain₂ L) (t : ℕ) (x y : ZMod L) :
    (c.add c').bdy t x y = c.bdy t x y + c'.bdy t x y := by
  unfold bdy add
  split_ifs <;> ring

/-- The point carries an edge of the chain. -/
def On (c : Chain₂ L) (p : Pt₂ L) : Prop :=
  c.h₁ p.1 p.2.1 p.2.2 = 1 ∨ c.h₂ p.1 p.2.1 p.2.2 = 1 ∨ c.v p.1 p.2.1 p.2.2 = 1

theorem on_add {c c' : Chain₂ L} {p : Pt₂ L} (h : (c.add c').On p) : c.On p ∨ c'.On p := by
  have key : ∀ a b : F2, a + b = 1 → a = 1 ∨ b = 1 := by decide
  rcases h with h | h | h
  · exact (key _ _ h).imp Or.inl Or.inl
  · exact (key _ _ h).imp (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inl)
  · exact (key _ _ h).imp (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inr)

theorem eq_zero_of_not_on {c : Chain₂ L} {p : Pt₂ L} (h : ¬ c.On p) :
    c.h₁ p.1 p.2.1 p.2.2 = 0 ∧ c.h₂ p.1 p.2.1 p.2.2 = 0 ∧ c.v p.1 p.2.1 p.2.2 = 0 :=
  ⟨(F2.eq_zero_or_eq_one _).resolve_right fun h' => h (Or.inl h'),
    (F2.eq_zero_or_eq_one _).resolve_right fun h' => h (Or.inr (Or.inl h')),
    (F2.eq_zero_or_eq_one _).resolve_right fun h' => h (Or.inr (Or.inr h'))⟩

/-- The points whose edges enter the boundary at `(t, x, y)`. -/
theorem nr₂_left (t : ℕ) (x y : ZMod L) : Nr₂ 1 ((t, x, y) : Pt₂ L) (t, x - 1, y) :=
  ⟨by simp, by simp, ⟨-1, by simp, by simp [sub_eq_add_neg]⟩, shift_zero _ _⟩

theorem nr₂_below (t : ℕ) (x y : ZMod L) : Nr₂ 1 ((t, x, y) : Pt₂ L) (t, x, y - 1) :=
  ⟨by simp, by simp, shift_zero _ _, ⟨-1, by simp, by simp [sub_eq_add_neg]⟩⟩

theorem nr₂_before {t : ℕ} (_ : t ≠ 0) (x y : ZMod L) :
    Nr₂ 1 ((t, x, y) : Pt₂ L) (t - 1, x, y) :=
  ⟨by simp only; omega, by simp only; omega, shift_zero _ _, shift_zero _ _⟩

/-- The boundary at a point depends only on the edges at the points next to it. -/
theorem bdy_congr {c c' : Chain₂ L} {t : ℕ} {x y : ZMod L} (h : ∀ p : Pt₂ L, Nr₂ 1 (t, x, y) p →
    c.h₁ p.1 p.2.1 p.2.2 = c'.h₁ p.1 p.2.1 p.2.2 ∧ c.h₂ p.1 p.2.1 p.2.2 = c'.h₂ p.1 p.2.1 p.2.2 ∧
      c.v p.1 p.2.1 p.2.2 = c'.v p.1 p.2.1 p.2.2) : c.bdy t x y = c'.bdy t x y := by
  have h0 := h _ (nr₂_refl _ _)
  have h1 := (h _ (nr₂_left t x y)).1
  have h2 := (h _ (nr₂_below t x y)).2.1
  simp only at h0 h1 h2
  unfold bdy
  rw [h0.1, h0.2.1, h0.2.2, h1, h2]
  split_ifs with ht
  · rfl
  · have h3 := (h _ (nr₂_before ht x y)).2.2
    simp only at h3
    rw [h3]

/-- A boundary point is next to the chain. -/
theorem exists_on_of_bdy {c : Chain₂ L} {t : ℕ} {x y : ZMod L} (h : c.bdy t x y = 1) :
    ∃ p : Pt₂ L, c.On p ∧ Nr₂ 1 p (t, x, y) := by
  by_contra hno
  push Not at hno
  have h1 : c.bdy t x y = (⟨0, 0, 0⟩ : Chain₂ L).bdy t x y := bdy_congr fun p hp =>
    eq_zero_of_not_on fun h => hno p h hp.symm
  rw [h1] at h
  have h2 : (⟨0, 0, 0⟩ : Chain₂ L).bdy t x y = 0 := by simp [bdy]
  rw [h2] at h
  exact absurd h (by decide)

open Classical in
/-- The part of a function in the box of radius `K` around `u`. -/
noncomputable def inBox (K : ℕ) (u : Pt₂ L) (f : Fn L) : Fn L := fun t x y =>
  if Nr₂ K u (t, x, y) then f t x y else 0

/-- The part of a chain in a box. -/
noncomputable def box (K : ℕ) (u : Pt₂ L) (c : Chain₂ L) : Chain₂ L where
  h₁ := inBox K u c.h₁
  h₂ := inBox K u c.h₂
  v := inBox K u c.v

theorem inBox_of {K : ℕ} {u : Pt₂ L} {f : Fn L} {t : ℕ} {x y : ZMod L}
    (h : Nr₂ K u (t, x, y)) : inBox K u f t x y = f t x y := ite_eq_left h

theorem inBox_of_not {K : ℕ} {u : Pt₂ L} {f : Fn L} {t : ℕ} {x y : ZMod L}
    (h : ¬ Nr₂ K u (t, x, y)) : inBox K u f t x y = 0 := ite_eq_right h

/-- The chain outside the box. -/
noncomputable def cut (K : ℕ) (u : Pt₂ L) (c : Chain₂ L) : Chain₂ L := c.add (c.box K u)

theorem on_cut {K : ℕ} {u : Pt₂ L} {c : Chain₂ L} {p : Pt₂ L} (h : (c.cut K u).On p) :
    c.On p ∧ ¬ Nr₂ K u p := by
  have h01 : ¬ (0 : F2) = 1 := by decide
  have key : ∀ f : Fn L, f p.1 p.2.1 p.2.2 + inBox K u f p.1 p.2.1 p.2.2 = 1 →
      f p.1 p.2.1 p.2.2 = 1 ∧ ¬ Nr₂ K u p := by
    intro f hf
    by_cases hp : Nr₂ K u p
    · rw [inBox_of hp, F2.add_self] at hf
      exact absurd hf h01
    · rw [inBox_of_not hp, add_zero] at hf
      exact ⟨hf, hp⟩
  rcases h with h | h | h
  · exact ⟨Or.inl (key _ h).1, (key _ h).2⟩
  · exact ⟨Or.inr (Or.inl (key _ h).1), (key _ h).2⟩
  · exact ⟨Or.inr (Or.inr (key _ h).1), (key _ h).2⟩

section Box

variable {K : ℕ} {u : Pt₂ L} {c : Chain₂ L}
  (h1 : ∀ p : Pt₂ L, c.On p → Nr₂ (K + 2) u p → Nr₂ K u p)

include h1

/-- The boundary of a part without connection to the rest. -/
theorem bdy_box (t : ℕ) (x y : ZMod L) : (c.box K u).bdy t x y = inBox (K + 1) u c.bdy t x y := by
  by_cases hin : Nr₂ (K + 1) u (t, x, y)
  · rw [inBox_of hin]
    refine bdy_congr fun p hp => ?_
    by_cases hp' : Nr₂ K u p
    · exact ⟨inBox_of hp', inBox_of hp', inBox_of hp'⟩
    · obtain ⟨h2, h3, h4⟩ := eq_zero_of_not_on fun hon => hp' (h1 p hon (hin.trans hp))
      exact ⟨(inBox_of_not hp').trans h2.symm, (inBox_of_not hp').trans h3.symm,
        (inBox_of_not hp').trans h4.symm⟩
  · rw [inBox_of_not hin]
    have h2 : (⟨0, 0, 0⟩ : Chain₂ L).bdy t x y = 0 := by simp [bdy]
    rw [← h2]
    refine bdy_congr fun p hp => ?_
    have hp' : ¬ Nr₂ K u p := fun h => hin (h.trans hp.symm)
    exact ⟨inBox_of_not hp', inBox_of_not hp', inBox_of_not hp'⟩

/-- **The boundary of a part without connection to the rest is even.** -/
theorem sum_bdy_eq_zero [NeZero L] {S : ℕ} (hS : u.1 + K + 2 ≤ S) :
    ∑ t ∈ range S, ∑ x, ∑ y, inBox (K + 1) u c.bdy t x y = 0 := by
  simp only [← bdy_box h1]
  set G := c.box K u
  have hshift : ∀ f : ZMod L → F2, ∑ x, f (x - 1) = ∑ x, f x := fun f =>
    Fintype.sum_equiv (Equiv.subRight 1) _ _ fun _ => rfl
  have hspace : ∀ t, ∑ x, ∑ y, G.bdy t x y =
      ∑ x, ∑ y, (G.v t x y + if t = 0 then 0 else G.v (t - 1) x y) := by
    intro t
    unfold bdy
    simp only [sum_add_distrib]
    have e1 : ∑ x, ∑ y, G.h₁ t (x - 1) y = ∑ x, ∑ y, G.h₁ t x y :=
      hshift fun x => ∑ y, G.h₁ t x y
    have e2 : ∑ x, ∑ y, G.h₂ t x (y - 1) = ∑ x, ∑ y, G.h₂ t x y :=
      sum_congr rfl fun x _ => hshift fun y => G.h₂ t x y
    rw [e1, e2, F2.add_self, F2.add_self, zero_add, zero_add]
  simp only [hspace, sum_add_distrib]
  have htel : ∀ (f : ℕ → F2) (S : ℕ),
      ∑ t ∈ range (S + 1), (f t + if t = 0 then 0 else f (t - 1)) = f S := by
    intro f S
    induction S with
    | zero => simp
    | succ S ih =>
      rw [sum_range_succ, ih, ite_eq_right (Nat.succ_ne_zero S), Nat.add_sub_cancel, add_comm,
        add_assoc, F2.add_self, add_zero]
  obtain ⟨S', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ S by omega)
  have h2 := htel (fun t => ∑ x, ∑ y, G.v t x y) S'
  have h3 : ∑ x, ∑ y, G.v S' x y = 0 := sum_eq_zero fun x _ => sum_eq_zero fun y _ =>
    inBox_of_not fun h => by have := h.2.1; simp only at this; omega
  rw [h3] at h2
  rw [← sum_add_distrib]
  refine Eq.trans (sum_congr rfl fun t _ => ?_) h2
  congr 1
  split_ifs <;> simp

end Box

end Chain₂

/-! ### Cycles of the torus without winding -/

/-- A cycle of the torus that does not wind around it. -/
structure Trivial₂ (a b : ZMod L → ZMod L → F2) [NeZero L] : Prop where
  closed : ∀ x y, a x y + a (x - 1) y + (b x y + b x (y - 1)) = 0
  flux₁ : ∑ y, a 0 y = 0
  flux₂ : ∑ x, b x 0 = 0

theorem Trivial₂.add [NeZero L] {a b a' b' : ZMod L → ZMod L → F2} (h : Trivial₂ a b)
    (h' : Trivial₂ a' b') : Trivial₂ (fun x y => a x y + a' x y) fun x y => b x y + b' x y where
  closed x y := by
    have h1 := h.closed x y
    have h2 := h'.closed x y
    linear_combination h1 + h2
  flux₁ := by rw [sum_add_distrib, h.flux₁, h'.flux₁, add_zero]
  flux₂ := by rw [sum_add_distrib, h.flux₂, h'.flux₂, add_zero]

/-- A periodic function that is constant along steps of `1`. -/
theorem const_of_step [NeZero L] {f : ZMod L → F2} (h : ∀ x, f x = f (x - 1)) (x y : ZMod L) :
    f x = f y := by
  have hn : ∀ (n : ℕ) (x : ZMod L), f (x + n) = f x := by
    intro n x
    induction n with
    | zero => rw [Nat.cast_zero, add_zero]
    | succ n ih => rw [h, ← ih]; congr 1; push_cast; ring
  have h1 := hn (x - y).val y
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h1

namespace Chain₂

variable [NeZero L] {K : ℕ} {u : Pt₂ L} {c : Chain₂ L}
  (h1 : ∀ p : Pt₂ L, c.On p → Nr₂ (K + 2) u p → Nr₂ K u p)
  (h2 : ∀ t x y, Nr₂ (K + 1) u (t, x, y) → c.bdy t x y = 0)

include h1 h2

omit [NeZero L] in
/-- A part without boundary can be removed. -/
theorem bdy_cut (t : ℕ) (x y : ZMod L) : (c.cut K u).bdy t x y = c.bdy t x y := by
  unfold cut
  rw [bdy_add, bdy_box h1]
  by_cases h : Nr₂ (K + 1) u (t, x, y)
  · rw [inBox_of h, h2 t x y h, add_zero]
  · rw [inBox_of_not h, add_zero]

/-- **The removed part does not wind around the torus.** -/
theorem trivial_box (hL : 2 * K + 2 ≤ L) {S : ℕ} (hS : u.1 + K + 2 ≤ S) :
    Trivial₂ (fun x y => ∑ t ∈ range S, (c.box K u).h₁ t x y)
      fun x y => ∑ t ∈ range S, (c.box K u).h₂ t x y := by
  set G := c.box K u with hG
  have hclosed : ∀ t x y, G.bdy t x y = 0 := fun t x y => by
    rw [hG, bdy_box h1]
    by_cases h : Nr₂ (K + 1) u (t, x, y)
    · rw [inBox_of h, h2 t x y h]
    · exact inBox_of_not h
  have htel : ∀ (f : ℕ → F2) (S : ℕ),
      ∑ t ∈ range (S + 1), (f t + if t = 0 then 0 else f (t - 1)) = f S := by
    intro f S
    induction S with
    | zero => simp
    | succ S ih =>
      rw [sum_range_succ, ih, ite_eq_right (Nat.succ_ne_zero S), Nat.add_sub_cancel, add_comm,
        add_assoc, F2.add_self, add_zero]
  have hcyc : ∀ x y, ∑ t ∈ range S, G.h₁ t x y + ∑ t ∈ range S, G.h₁ t (x - 1) y +
      (∑ t ∈ range S, G.h₂ t x y + ∑ t ∈ range S, G.h₂ t x (y - 1)) = 0 := by
    intro x y
    obtain ⟨S', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ S by omega)
    have h3 : ∑ t ∈ range (S' + 1), G.bdy t x y = 0 := sum_eq_zero fun t _ => hclosed t x y
    have h4 := htel (fun t => G.v t x y) S'
    have h5 : G.v S' x y = 0 := inBox_of_not fun h => by
      have := h.2.1; simp only at this; omega
    unfold bdy at h3
    simp only [sum_add_distrib] at h3 h4
    rw [h4, h5, add_zero] at h3
    exact h3
  -- a line that the box does not meet
  have hfar : ∀ (a : ZMod L), ¬ ∃ k : ℤ, |k| ≤ K ∧
      a + ((K + 1 : ℕ) : ZMod L) = a + (k : ZMod L) := by
    rintro a ⟨k, hk, h3⟩
    have h4 : (((K + 1 : ℕ) : ℤ) : ZMod L) = (k : ZMod L) := by simpa using h3
    rw [abs_le] at hk
    have := eq_of_cast_eq h4 (by rw [abs_lt]; push_cast; omega)
    push_cast at this
    omega
  have hshift : ∀ f : ZMod L → F2, ∑ x, f (x - 1) = ∑ x, f x := fun f =>
    Fintype.sum_equiv (Equiv.subRight 1) _ _ fun _ => rfl
  refine ⟨hcyc, ?_, ?_⟩
  · have hstep : ∀ x, ∑ y, ∑ t ∈ range S, G.h₁ t x y =
        ∑ y, ∑ t ∈ range S, G.h₁ t (x - 1) y := by
      intro x
      have h3 : ∑ y, (∑ t ∈ range S, G.h₁ t x y + ∑ t ∈ range S, G.h₁ t (x - 1) y +
        (∑ t ∈ range S, G.h₂ t x y + ∑ t ∈ range S, G.h₂ t x (y - 1))) = 0 :=
        sum_eq_zero fun y _ => hcyc x y
      simp only [sum_add_distrib] at h3
      rw [hshift fun y => ∑ t ∈ range S, G.h₂ t x y, F2.add_self, add_zero] at h3
      have h4 := F2.add_self (∑ y, ∑ t ∈ range S, G.h₁ t (x - 1) y)
      linear_combination h3 - h4
    refine (const_of_step hstep 0 (u.2.1 + ((K + 1 : ℕ) : ZMod L))).trans ?_
    exact sum_eq_zero fun y _ => sum_eq_zero fun t _ =>
      inBox_of_not fun h => hfar _ h.2.2.1
  · have hstep : ∀ y, ∑ x, ∑ t ∈ range S, G.h₂ t x y =
        ∑ x, ∑ t ∈ range S, G.h₂ t x (y - 1) := by
      intro y
      have h3 : ∑ x, (∑ t ∈ range S, G.h₁ t x y + ∑ t ∈ range S, G.h₁ t (x - 1) y +
        (∑ t ∈ range S, G.h₂ t x y + ∑ t ∈ range S, G.h₂ t x (y - 1))) = 0 :=
        sum_eq_zero fun x _ => hcyc x y
      simp only [sum_add_distrib] at h3
      rw [hshift fun x => ∑ t ∈ range S, G.h₁ t x y, F2.add_self, zero_add] at h3
      have h4 := F2.add_self (∑ x, ∑ t ∈ range S, G.h₂ t x (y - 1))
      linear_combination h3 - h4
    refine (const_of_step hstep 0 (u.2.2 + ((K + 1 : ℕ) : ZMod L))).trans ?_
    exact sum_eq_zero fun x _ => sum_eq_zero fun t _ =>
      inBox_of_not fun h => hfar _ h.2.2.2

end Chain₂

end LocalDecoder.Sweep
