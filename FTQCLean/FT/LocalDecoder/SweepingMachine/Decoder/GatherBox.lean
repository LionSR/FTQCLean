/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Decoder.Gather

/-!
# An isolated box in the plane

Let there be no insertions near a box of width, height and duration `w` except those in the box.
This file describes the rule of `Gather.lean` in and around the box before the first wave starts:
nothing moves while the charges are inserted (`Isolated₂.fill`), and nothing happens outside the
reach of the box (`Isolated₂.outside`). The wave is in `GatherWave.lean`.
-/

open Finset

namespace LocalDecoder.Sweep

variable {L : ℕ}

/-- The box: near the corner `(a₁, a₂)` and the round `s` all insertions lie at the offsets
`0, …, w` in both directions and in the rounds `s, …, s + w`. -/
structure Isolated₂ (w X s : ℕ) (a₁ a₂ : ZMod L) (I : ℕ → ZMod L → ZMod L → F2) : Prop where
  size : 9 * w + 4 ≤ X
  inside : ∀ (t : ℕ) (j l : ℤ), I t (a₁ + (j : ZMod L)) (a₂ + (l : ZMod L)) = 1 →
    -(X : ℤ) ≤ j → j ≤ X → -(X : ℤ) ≤ l → l ≤ X → s ≤ t + X → t ≤ s + X →
      (0 ≤ j ∧ j ≤ w) ∧ (0 ≤ l ∧ l ≤ w) ∧ s ≤ t ∧ t ≤ s + w

/-- There is no wave at the site. -/
def Idle (c : GCell) : Prop := c.car = none ∧ c.up = none ∧ c.dn = none

theorem not_arrives {w : ℕ} {l b t : GCell} (hl : l.car = none) (hb : b.up = none)
    (ht : t.dn = none) : ¬ Arrives w l b t := by
  unfold Arrives
  rw [hl, hb, ht]
  simp [carStep, seedStep]

/-- Without a wave, and if no charge starts or is handed on, nothing changes. -/
theorem gnext_of_rest {w : ℕ} {a : F2} {s l b t : GCell} (h : ¬ Arrives w l b t)
    (h1 : s.q + a = 1 → 3 * w ≤ gAge a s → ¬ Free₂ w l b)
    (h2 : s.q + a = 1 → gAge a s ≤ 6 * w) :
    (gnext w a s l b t).q = s.q + a ∧ Idle (gnext w a s l b t) ∧ (gnext w a s l b t).o = 0 ∧
      (gnext w a s l b t).age = gAge a s := by
  have h3 : ¬ (s.q + a = 1 ∧ 3 * w ≤ gAge a s ∧ Free₂ w l b) := fun h => h1 h.1 h.2.1 h.2.2
  have h4 : ¬ (s.q + a = 1 ∧ 6 * w + 1 ≤ gAge a s) := fun h => by have := h2 h.1; omega
  have h5 : gnext w a s l b t = ⟨s.q + a, gAge a s, none, none, none, see (b.q = 1) b.u,
      see (t.q = 1) t.d, see (Col w l) l.h, 0⟩ := by
    unfold gnext
    simp only [h, h3, h4, ite_false]
  rw [h5]
  exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

section Sight

variable {w N : ℕ} (hN : w < N) (I : ℕ → ZMod L → ZMod L → F2)

theorem gnext_sight (w : ℕ) (a : F2) (s l b t : GCell) :
    (gnext w a s l b t).u = see (b.q = 1) b.u ∧ (gnext w a s l b t).d = see (t.q = 1) t.d ∧
      (gnext w a s l b t).h = see (Col w l) l.h := by
  unfold gnext
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

include hN

theorem u_iff (t : ℕ) (x y : ZMod L) : (gcells w N I t x y).u ≤ w ↔
    ∃ e : ℕ, 1 ≤ e ∧ e ≤ w ∧ e ≤ t ∧ (gcells w N I (t - e) x (y - (e : ZMod L))).q = 1 := by
  have h := sight_iff (w := w) (1 : ZMod L) (f := fun t y => (gcells w N I t x y).u)
    (P := fun t y => (gcells w N I t x y).q = 1) (fun _ => hN)
    (fun t y hP => (gnext_sight w _ _ _ _ _).1.trans (ite_eq_left hP))
    (fun t y hP => (gnext_sight w _ _ _ _ _).1.trans (ite_eq_right hP)) t y
  simpa only [mul_one] using h

theorem d_iff (t : ℕ) (x y : ZMod L) : (gcells w N I t x y).d ≤ w ↔
    ∃ e : ℕ, 1 ≤ e ∧ e ≤ w ∧ e ≤ t ∧ (gcells w N I (t - e) x (y + (e : ZMod L))).q = 1 := by
  have h := sight_iff (w := w) (-1 : ZMod L) (f := fun t y => (gcells w N I t x y).d)
    (P := fun t y => (gcells w N I t x y).q = 1) (fun _ => hN)
    (fun t y hP => (gnext_sight w _ _ _ _ _).2.1.trans
      (ite_eq_left (by rwa [sub_neg_eq_add] at hP)))
    (fun t y hP => (gnext_sight w _ _ _ _ _).2.1.trans
      ((ite_eq_right (by rwa [sub_neg_eq_add] at hP)).trans (by rw [sub_neg_eq_add]))) t y
  simpa only [mul_neg, mul_one, sub_neg_eq_add] using h

theorem h_iff (t : ℕ) (x y : ZMod L) : (gcells w N I t x y).h ≤ w ↔
    ∃ e : ℕ, 1 ≤ e ∧ e ≤ w ∧ e ≤ t ∧ Col w (gcells w N I (t - e) (x - (e : ZMod L)) y) := by
  have h := sight_iff (w := w) (1 : ZMod L) (f := fun t x => (gcells w N I t x y).h)
    (P := fun t x => Col w (gcells w N I t x y)) (fun _ => hN)
    (fun t x hP => (gnext_sight w _ _ _ _ _).2.2.trans (ite_eq_left hP))
    (fun t x hP => (gnext_sight w _ _ _ _ _).2.2.trans (ite_eq_right hP)) t x
  simpa only [mul_one] using h

end Sight

section Box

variable {w N X s : ℕ} {a₁ a₂ : ZMod L} {I : ℕ → ZMod L → ZMod L → F2}

/-- The state at the offset `(j, l)`. -/
def gat (w N : ℕ) (a₁ a₂ : ZMod L) (I : ℕ → ZMod L → ZMod L → F2) (t : ℕ) (j l : ℤ) : GCell :=
  gcells w N I t (a₁ + (j : ZMod L)) (a₂ + (l : ZMod L))

/-- The insertion at the offset `(j, l)`. -/
def iat (a₁ a₂ : ZMod L) (I : ℕ → ZMod L → ZMod L → F2) (t : ℕ) (j l : ℤ) : F2 :=
  I t (a₁ + (j : ZMod L)) (a₂ + (l : ZMod L))

theorem gat_succ (t : ℕ) (j l : ℤ) : gat w N a₁ a₂ I (t + 1) j l =
    gnext w (iat a₁ a₂ I t j l) (gat w N a₁ a₂ I t j l) (gat w N a₁ a₂ I t (j - 1) l)
      (gat w N a₁ a₂ I t j (l - 1)) (gat w N a₁ a₂ I t j (l + 1)) := by
  unfold gat iat
  rw [show a₁ + ((j - 1 : ℤ) : ZMod L) = a₁ + (j : ZMod L) - 1 by push_cast; ring,
    show a₂ + ((l - 1 : ℤ) : ZMod L) = a₂ + (l : ZMod L) - 1 by push_cast; ring,
    show a₂ + ((l + 1 : ℤ) : ZMod L) = a₂ + (l : ZMod L) + 1 by push_cast; ring]
  rfl

/-- **Which charges are not free.** -/
theorem not_free_iff (hN : w < N) (t : ℕ) (j l : ℤ) :
    ¬ Free₂ w (gat w N a₁ a₂ I t (j - 1) l) (gat w N a₁ a₂ I t j (l - 1)) ↔
      (∃ e : ℕ, 1 ≤ e ∧ e ≤ w ∧ e ≤ t + 1 ∧ (gat w N a₁ a₂ I (t + 1 - e) j (l - e)).q = 1) ∨
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ w ∧ d ≤ t + 1 ∧ ((gat w N a₁ a₂ I (t + 1 - d) (j - d) l).q = 1 ∨
        (∃ e : ℕ, 1 ≤ e ∧ e ≤ w ∧ e ≤ t + 1 - d ∧
          (gat w N a₁ a₂ I (t + 1 - d - e) (j - d) (l - e)).q = 1) ∨
        ∃ e : ℕ, 1 ≤ e ∧ e ≤ w ∧ e ≤ t + 1 - d ∧
          (gat w N a₁ a₂ I (t + 1 - d - e) (j - d) (l + e)).q = 1) := by
  have hs := gnext_sight w (iat a₁ a₂ I t j l) (gat w N a₁ a₂ I t j l)
    (gat w N a₁ a₂ I t (j - 1) l) (gat w N a₁ a₂ I t j (l - 1)) (gat w N a₁ a₂ I t j (l + 1))
  rw [← gat_succ] at hs
  unfold Free₂
  rw [← hs.1, ← hs.2.2, not_and_or, not_lt, not_lt]
  unfold gat
  rw [u_iff hN, h_iff hN]
  unfold Col
  simp only [u_iff hN, d_iff hN, Int.cast_sub, Int.cast_add, Int.cast_natCast, add_sub_assoc,
    add_assoc]

variable (hw : 1 ≤ w) (h : Isolated₂ w X s a₁ a₂ I)

include h

/-- The insertion behind an activity. -/
theorem Isolated₂.source {t t₀ n : ℕ} {j l e : ℤ}
    (hI : I t₀ (a₁ + (j : ZMod L) - (n : ZMod L)) (a₂ + (l : ZMod L) - (e : ZMod L)) = 1)
    (hn : n ≤ w) (he : |e| ≤ w) (h1 : t₀ + 1 ≤ t) (h2 : t ≤ t₀ + 8 * w + 2)
    (hj : -(w : ℤ) - 1 ≤ j) (hj' : j ≤ 2 * w + 1) (hl : -(2 * w : ℤ) - 1 ≤ l)
    (hl' : l ≤ 2 * w + 1) (hs : s ≤ t) (ht : t ≤ s + 8 * w + 3) :
    (0 ≤ j - n ∧ j - n ≤ w) ∧ (0 ≤ l - e ∧ l - e ≤ w) ∧ s ≤ t₀ ∧ t₀ ≤ s + w := by
  have hX := h.size
  rw [abs_le] at he
  refine h.inside t₀ (j - n) (l - e) ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  push_cast
  rwa [add_sub_assoc, add_sub_assoc] at hI

include hw

/-- **Outside the reach of the box, and before the insertions, nothing happens.** -/
theorem Isolated₂.outside {t : ℕ} {j l : ℤ} (hj : -(w : ℤ) - 1 ≤ j) (hj' : j ≤ 2 * w + 1)
    (hl : -(2 * w : ℤ) - 1 ≤ l) (hl' : l ≤ 2 * w + 1) (hs : s ≤ t) (ht : t ≤ s + 8 * w + 3)
    (hq : j < 0 ∨ 2 * w < j ∨ l < -w ∨ 2 * w < l ∨ t = s) :
    (gat w N a₁ a₂ I t j l).q = 0 ∧ Idle (gat w N a₁ a₂ I t j l) := by
  have hc := gcover N hw I t (a₁ + (j : ZMod L)) (a₂ + (l : ZMod L))
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (F2.eq_zero_or_eq_one _).resolve_right fun h0 => ?_
    obtain ⟨h1, t₀, h2, h3⟩ := hc.charge h0
    have := h.source (n := 0) (e := 0) (j := j) (l := l) (t := t) (by simpa using h3)
      (Nat.zero_le _) (by simp) (by omega) (by omega) hj hj' hl hl' hs ht
    omega
  · by_contra h0
    obtain ⟨⟨b, n⟩, h1⟩ := Option.ne_none_iff_exists'.1 h0
    obtain ⟨h2, t₀, e, h3, h4, h5, h6⟩ := hc.carrier b n h1
    have := h.source h4 h2 h3 h5 (by omega) hj hj' hl hl' hs ht
    rw [abs_le] at h3
    omega
  · by_contra h0
    obtain ⟨e, h1⟩ := Option.ne_none_iff_exists'.1 h0
    obtain ⟨h2, t₀, h3, h4, h5⟩ := hc.up e h1
    have := h.source (n := 0) (e := e) (j := j) (l := l) (t := t) (by simpa using h3)
      (Nat.zero_le _) (by rw [Nat.abs_cast]; exact_mod_cast h2) h4 (by omega) hj hj' hl hl' hs ht
    omega
  · by_contra h0
    obtain ⟨e, h1⟩ := Option.ne_none_iff_exists'.1 h0
    obtain ⟨h2, t₀, h3, h4, h5⟩ := hc.dn e h1
    have := h.source (n := 0) (e := -e) (j := j) (l := l) (t := t) (by simpa using h3)
      (Nat.zero_le _) (by rw [abs_neg, Nat.abs_cast]; exact_mod_cast h2) h4 (by omega) hj hj' hl
      hl' hs ht
    omega

/-- The age of a charge that is present after the insertion. -/
theorem Isolated₂.age_le {t : ℕ} {j l : ℤ} (hj : 0 ≤ j) (hj' : j ≤ 2 * w)
    (hl : -(w : ℤ) ≤ l) (hl' : l ≤ 2 * w) (hs : s ≤ t) (ht : t ≤ s + 8 * w + 3)
    (hq : (gat w N a₁ a₂ I t j l).q + iat a₁ a₂ I t j l = 1) :
    gAge (iat a₁ a₂ I t j l) (gat w N a₁ a₂ I t j l) + s ≤ t := by
  unfold gAge
  rcases F2.eq_zero_or_eq_one (iat a₁ a₂ I t j l) with ha | ha
  · rw [ite_eq_left ha]
    rw [ha, add_zero] at hq
    have hc := gcover N hw I t (a₁ + (j : ZMod L)) (a₂ + (l : ZMod L))
    obtain ⟨h1, t₀, h2, h3⟩ := hc.charge hq
    have := h.source (n := 0) (e := 0) (j := j) (l := l) (t := t) (by simpa using h3)
      (Nat.zero_le _) (by simp) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) hs ht
    change (gat w N a₁ a₂ I t j l).age ≤ _ at h1
    change t₀ + (gat w N a₁ a₂ I t j l).age + 1 = t at h2
    omega
  · rw [ite_eq_right (by rw [ha]; decide)]
    omega

omit hw in
/-- After the round `s + w` there are no insertions. -/
theorem Isolated₂.no_insertion {t : ℕ} {j l : ℤ} (hj : 0 ≤ j) (hj' : j ≤ 2 * w)
    (hl : -(w : ℤ) ≤ l) (hl' : l ≤ 2 * w) (ht : s + w + 1 ≤ t) (ht' : t ≤ s + 8 * w + 3) :
    iat a₁ a₂ I t j l = 0 := by
  refine (F2.eq_zero_or_eq_one _).resolve_right fun h0 => ?_
  have hX := h.size
  have := h.inside t j l h0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

/-- If there are no waves in the reach of the box, none arrives. -/
theorem Isolated₂.not_arrives_of_idle {t : ℕ} (hs : s ≤ t) (ht : t ≤ s + 8 * w + 3)
    (hidle : ∀ j l : ℤ, 0 ≤ j → j ≤ 2 * w → -(w : ℤ) ≤ l → l ≤ 2 * w →
      Idle (gat w N a₁ a₂ I t j l)) {j l : ℤ} (hj : 0 ≤ j) (hj' : j ≤ 2 * w)
    (hl : -(w : ℤ) ≤ l) (hl' : l ≤ 2 * w) :
    ¬ Arrives w (gat w N a₁ a₂ I t (j - 1) l) (gat w N a₁ a₂ I t j (l - 1))
      (gat w N a₁ a₂ I t j (l + 1)) := by
  refine not_arrives ?_ ?_ ?_
  · by_cases h0 : j = 0
    · exact (h.outside hw (by omega) (by omega) (by omega) (by omega) hs ht
        (Or.inl (by omega))).2.1
    · exact (hidle _ _ (by omega) (by omega) hl hl').1
  · by_cases h0 : l = -w
    · exact (h.outside hw (by omega) (by omega) (by omega) (by omega) hs ht
        (Or.inr (Or.inr (Or.inl (by omega))))).2.2.1
    · exact (hidle _ _ hj hj' (by omega) (by omega)).2.1
  · by_cases h0 : l = 2 * w
    · exact (h.outside hw (by omega) (by omega) (by omega) (by omega) hs ht
        (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))).2.2.2
    · exact (hidle _ _ hj hj' (by omega) (by omega)).2.2

/-- **While the charges are inserted**, nothing moves. -/
theorem Isolated₂.fill {i : ℕ} (hi : i ≤ w + 1) : ∀ j l : ℤ, 0 ≤ j → j ≤ 2 * w →
    -(w : ℤ) ≤ l → l ≤ 2 * w → Idle (gat w N a₁ a₂ I (s + i) j l) ∧
      (0 < i → (gat w N a₁ a₂ I (s + i) j l).o = 0) := by
  induction i with
  | zero =>
    intro j l hj hj' hl hl'
    exact ⟨(h.outside hw (N := N) (t := s) (j := j) (l := l) (by omega) (by omega) (by omega)
      (by omega) le_rfl (by omega) (by omega)).2, fun h => absurd h (lt_irrefl _)⟩
  | succ i ih =>
    intro j l hj hj' hl hl'
    have ih := ih (by omega)
    have h1 := h.not_arrives_of_idle hw (N := N) (t := s + i) (by omega) (by omega)
      (fun j l hj hj' hl hl' => (ih j l hj hj' hl hl').1) hj hj' hl hl'
    have h2 := h.age_le hw (N := N) (t := s + i) hj hj' hl hl' (by omega) (by omega)
    rw [← add_assoc, gat_succ]
    obtain ⟨-, h3, h4, -⟩ := gnext_of_rest h1 (fun hq hage => by have := h2 hq; omega)
      (fun hq => by have := h2 hq; omega)
    exact ⟨h3, fun _ => h4⟩

/-- **Without charges and waves nothing happens any more.** -/
theorem Isolated₂.stay_quiet {t₁ : ℕ} (h1 : s + w + 1 ≤ t₁)
    (hq : ∀ j l : ℤ, 0 ≤ j → j ≤ 2 * w → -(w : ℤ) ≤ l → l ≤ 2 * w →
      (gat w N a₁ a₂ I t₁ j l).q = 0 ∧ Idle (gat w N a₁ a₂ I t₁ j l)) (i : ℕ)
    (hi : t₁ + i + 1 ≤ s + 8 * w + 4) : ∀ j l : ℤ, 0 ≤ j → j ≤ 2 * w → -(w : ℤ) ≤ l →
      l ≤ 2 * w → ((gat w N a₁ a₂ I (t₁ + i + 1) j l).q = 0 ∧
        Idle (gat w N a₁ a₂ I (t₁ + i + 1) j l)) ∧
          (gat w N a₁ a₂ I (t₁ + i + 1) j l).o = 0 := by
  have hstep : ∀ t, s + w + 1 ≤ t → t + 1 ≤ s + 8 * w + 4 →
      (∀ j l : ℤ, 0 ≤ j → j ≤ 2 * w → -(w : ℤ) ≤ l → l ≤ 2 * w →
        (gat w N a₁ a₂ I t j l).q = 0 ∧ Idle (gat w N a₁ a₂ I t j l)) → ∀ j l : ℤ, 0 ≤ j →
        j ≤ 2 * w → -(w : ℤ) ≤ l → l ≤ 2 * w → ((gat w N a₁ a₂ I (t + 1) j l).q = 0 ∧
          Idle (gat w N a₁ a₂ I (t + 1) j l)) ∧ (gat w N a₁ a₂ I (t + 1) j l).o = 0 := by
    intro t h2 h3 h4 j l hj hj' hl hl'
    have h5 := h.not_arrives_of_idle hw (N := N) (t := t) (by omega) (by omega)
      (fun j l hj hj' hl hl' => (h4 j l hj hj' hl hl').2) hj hj' hl hl'
    have h6 : (gat w N a₁ a₂ I t j l).q + iat a₁ a₂ I t j l = 0 := by
      rw [(h4 j l hj hj' hl hl').1, h.no_insertion hj hj' hl hl' h2 (by omega), add_zero]
    have h01 : ¬ (0 : F2) = 1 := by decide
    rw [gat_succ]
    obtain ⟨h7, h8, h9, -⟩ := gnext_of_rest h5 (fun hq => absurd (h6.symm.trans hq) h01)
      (fun hq => absurd (h6.symm.trans hq) h01)
    exact ⟨⟨h7.trans h6, h8⟩, h9⟩
  induction i with
  | zero => exact hstep t₁ h1 hi hq
  | succ i ih =>
    exact hstep _ (by omega) (by omega) fun j l hj hj' hl hl' =>
      (ih (by omega) j l hj hj' hl hl').1

end Box

end LocalDecoder.Sweep
