/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Decoder.GatherWave
import FTQCLean.FT.LocalDecoder.SweepingMachine.Decoder.PlaneChain

/-!
# One level of the sweeping decoder on the torus `(ℤ/L)²`

A level of width `w` is the rule of `Gather.lean` followed by the rule of `Level.lean` in every
column: what the first hands on is the input of the second.

* `Stage`: a rule that conserves charge and acts only near insertions, with its world lines as a
  chain. Two stages compose (`Stage.comp`).
* `gather`, `columns`, `planeLevel`: the two halves, and the level.
* `clear_box`: if the insertions near a point lie in a small box, and what the first half hands on
  there is even, then the level hands on nothing there. The first half gathers all charges in one
  column, and the second half sweeps them up.
-/

open Finset

namespace LocalDecoder.Sweep

variable {L : ℕ}

/-- **A stage** with range `K`. -/
structure Stage (L K : ℕ) where
  /-- the charges handed on -/
  out : Fn L → Fn L
  /-- the world lines -/
  lines : Fn L → Chain₂ L
  /-- charge is conserved -/
  bdy : ∀ I t x y, (lines I).bdy t x y = I t x y + out I t x y
  /-- world lines are near insertions -/
  near : ∀ I p, (lines I).On p → ∃ q : Pt₂ L, I q.1 q.2.1 q.2.2 = 1 ∧ Nr₂ K q p
  /-- charges handed on are near insertions -/
  near_out : ∀ I (p : Pt₂ L), out I p.1 p.2.1 p.2.2 = 1 →
    ∃ q : Pt₂ L, I q.1 q.2.1 q.2.2 = 1 ∧ Nr₂ K q p

/-- **One stage after the other.** -/
def Stage.comp {K K' : ℕ} (A : Stage L K) (B : Stage L K') : Stage L (K + K') where
  out I := B.out (A.out I)
  lines I := (A.lines I).add (B.lines (A.out I))
  bdy I t x y := by
    rw [Chain₂.bdy_add, A.bdy, B.bdy]
    have := F2.add_self (A.out I t x y)
    linear_combination this
  near I p hp := by
    rcases Chain₂.on_add hp with h | h
    · obtain ⟨q, h1, h2⟩ := A.near I p h
      exact ⟨q, h1, h2.mono (Nat.le_add_right _ _)⟩
    · obtain ⟨q, h1, h2⟩ := B.near _ p h
      obtain ⟨q', h3, h4⟩ := A.near_out I q h1
      exact ⟨q', h3, h4.trans h2⟩
  near_out I p hp := by
    obtain ⟨q, h1, h2⟩ := B.near_out _ p hp
    obtain ⟨q', h3, h4⟩ := A.near_out I q h1
    exact ⟨q', h3, h4.trans h2⟩

/-! ### The first half -/

/-- What the first half hands on. -/
def gout (w N : ℕ) (I : Fn L) : Fn L := fun t x y => (gcells w N I (t + 1) x y).o

/-- The corrections of the first half on the edges `(x, y) - (x + 1, y)`. -/
def gmoves (w N : ℕ) (I : Fn L) : Fn L := fun t x y => gmoving w (gcells w N I (t + 1) x y)

/-- The world lines of the first half. -/
def glines (w N : ℕ) (I : Fn L) : Chain₂ L where
  h₁ := gmoves w N I
  h₂ _ _ _ := 0
  v t x y := (gcells w N I (t + 1) x y).q + gmoves w N I t (x - 1) y

theorem gmoving_eq_one {w : ℕ} {s : GCell} (h : gmoving w s = 1) :
    ∃ n < w, s.car = some (1, n) := by
  have h01 : ¬ (0 : F2) = 1 := by decide
  unfold gmoving at h
  rcases hc : s.car with _ | ⟨b, n⟩
  · rw [hc] at h; exact absurd h h01
  · rw [hc] at h
    dsimp only at h
    split_ifs at h with hn
    · exact ⟨n, hn, by rw [h]⟩
    · exact absurd h h01

theorem glines_bdy (w N : ℕ) (I : Fn L) (t : ℕ) (x y : ZMod L) :
    (glines w N I).bdy t x y = I t x y + gout w N I t x y := by
  have h := gconservation w (I t x y) (gcells w N I t x y) (gcells w N I t (x - 1) y)
    (gcells w N I t x (y - 1)) (gcells w N I t x (y + 1))
  change I t x y + gout w N I t x y = (gcells w N I (t + 1) x y).q + (gcells w N I t x y).q +
    gmoves w N I t x y + gmoving w (gcells w N I t (x - 1) y) at h
  rw [h]
  have h1 := F2.add_self (gmoves w N I t (x - 1) y)
  unfold Chain₂.bdy glines
  cases t with
  | zero =>
    have h2 : (gcells w N I 0 x y).q = 0 := rfl
    have h3 : gmoving w (gcells w N I 0 (x - 1) y) = 0 := rfl
    rw [h2, h3, ite_eq_left rfl]
    linear_combination h1
  | succ t =>
    rw [ite_eq_right (Nat.succ_ne_zero t), Nat.add_sub_cancel]
    change _ = _ + gmoves w N I t (x - 1) y
    linear_combination h1

/-- **The first half of a level.** -/
def gather (w N : ℕ) (hw : 1 ≤ w) : Stage L (7 * w + 3) where
  out := gout w N
  lines := glines w N
  bdy := glines_bdy w N
  near I p hp := by
    obtain ⟨t, x, y⟩ := p
    have hmov : ∀ x', gmoves w N I t x' y = 1 → ∀ e : ℕ, e ≤ 1 → x = x' + (e : ZMod L) →
        ∃ q : Pt₂ L, I q.1 q.2.1 q.2.2 = 1 ∧ Nr₂ (7 * w + 3) q (t, x, y) := by
      intro x' hx' e he hxx
      obtain ⟨n, hn, hc⟩ := gmoving_eq_one hx'
      obtain ⟨t₀, m, h1, h2, h3, h4⟩ := (gcover N hw I (t + 1) x' y).parity n hc
      refine ⟨(t₀, _, y), h2, by simp only; omega, by simp only; omega,
        ⟨((m + e : ℕ) : ℤ), ?_, ?_⟩, shift_zero _ _⟩
      · rw [Nat.abs_cast]; push_cast; omega
      · rw [hxx]; push_cast; ring
    rcases hp with h | h | h
    · exact hmov x h 0 (Nat.zero_le _) (by simp)
    · exact absurd h (by decide : ¬ (0 : F2) = 1)
    · by_cases h1 : gmoves w N I t (x - 1) y = 1
      · exact hmov _ h1 1 le_rfl (by simp)
      · have h2 : (gcells w N I (t + 1) x y).q = 1 := by
          have h3 : _ + gmoves w N I t (x - 1) y = 1 := h
          rwa [(F2.eq_zero_or_eq_one _).resolve_right h1, add_zero] at h3
        obtain ⟨h3, t₀, h4, h5⟩ := (gcover N hw I (t + 1) x y).charge h2
        exact ⟨(t₀, x, y), h5, by simp only; omega, by simp only; omega, shift_zero _ _,
          shift_zero _ _⟩
  near_out I p hp := by
    obtain ⟨t, x, y⟩ := p
    obtain ⟨t₀, m, h1, h2, h3, h4⟩ := (gcover N hw I (t + 1) x y).out hp
    refine ⟨(t₀, _, y), h2, by simp only; omega, by simp only; omega, ⟨(m : ℤ), ?_, ?_⟩,
      shift_zero _ _⟩
    · rw [Nat.abs_cast]; push_cast; omega
    · push_cast; ring

/-! ### The second half -/

/-- **The second half of a level**: the rule on the ring in every column. -/
def columns (w N : ℕ) (hw : 1 ≤ w) : Stage L (5 * w + 1) where
  out I t x y := handed w N (fun t y => I t x y) t y
  lines I :=
    { h₁ := fun _ _ _ => 0
      h₂ := fun t x y => moves w N (fun t y => I t x y) t y
      v := fun t x y => waits w N (fun t y => I t x y) t y }
  bdy I t x y := by
    have h := bdy_worldlines N hw (fun t y => I t x y) t y
    rw [← h]
    unfold Chain₂.bdy Sweep.bdy
    ring
  near I p hp := by
    obtain ⟨t, x, y⟩ := p
    have hon : On (moves w N fun t y => I t x y) (waits w N fun t y => I t x y) (t, y) := by
      rcases hp with h | h | h
      · exact absurd h (by decide : ¬ (0 : F2) = 1)
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨⟨t₀, y₀⟩, h1, h2, h3, h4⟩ := near_worldlines N hw _ hon
    exact ⟨(t₀, x, y₀), h1, h2, h3, shift_zero _ _, h4⟩
  near_out I p hp := by
    obtain ⟨t, x, y⟩ := p
    obtain ⟨t₀, n, h1, h2, h3, h4⟩ := near_handed N hw _ hp
    refine ⟨(t₀, x, y - (n : ZMod L)), h2, by simp only; omega, by simp only; omega, shift_zero _ _,
      ⟨(n : ℤ), ?_, ?_⟩⟩
    · rw [Nat.abs_cast]; push_cast; omega
    · push_cast; ring

/-- **A level of width `w`.** -/
def planeLevel (w N : ℕ) (hw : 1 ≤ w) : Stage L (7 * w + 3 + (5 * w + 1)) :=
  (gather w N hw).comp (columns w N hw)

/-! ### An isolated box is cleared -/

/-- The offset of a point near `u`, from the corner at distance `ρ`. -/
theorem offset_of_near {ρ : ℕ} {a b : ZMod L} (h : ∃ k : ℤ, |k| ≤ ρ ∧ b = a + (k : ZMod L)) :
    ∃ j : ℤ, 0 ≤ j ∧ j ≤ 2 * ρ ∧ b = a - (ρ : ZMod L) + (j : ZMod L) := by
  obtain ⟨k, hk, h⟩ := h
  rw [abs_le] at hk
  exact ⟨k + ρ, by omega, by omega, by rw [h]; push_cast; ring⟩

theorem near_of_offset {ρ R : ℕ} (a : ZMod L) {j : ℤ} (h1 : -(R : ℤ) ≤ j - ρ) (h2 : j - ρ ≤ R) :
    ∃ k : ℤ, |k| ≤ R ∧ a - (ρ : ZMod L) + (j : ZMod L) = a + (k : ZMod L) :=
  ⟨j - ρ, abs_le.2 ⟨h1, h2⟩, by push_cast; ring⟩

section Clear

variable {ρ N : ℕ} {I : Fn L} {u : Pt₂ L} (hρ : 1 ≤ ρ) (hN : 2 * ρ < N) (hL : 60 * ρ + 10 ≤ L)
  (hiso : ∀ p : Pt₂ L, I p.1 p.2.1 p.2.2 = 1 → Nr₂ (49 * ρ + 7) u p → Nr₂ ρ u p)

include hρ hL hiso in
/-- The box around `u` is isolated. -/
theorem isolated₂_of_near : Isolated₂ (2 * ρ) (18 * ρ + 4) (u.1 - ρ) (u.2.1 - (ρ : ZMod L))
    (u.2.2 - (ρ : ZMod L)) I := by
  refine ⟨by omega, fun t j l hI hj1 hj2 hl1 hl2 ht1 ht2 => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hiso (t, _, _) hI ⟨by simp only; omega, by simp only; omega,
    near_of_offset _ (by push_cast; omega) (by push_cast; omega),
    near_of_offset _ (by push_cast; omega) (by push_cast; omega)⟩
  have key : ∀ (a : ZMod L) (j : ℤ), -((18 * ρ + 4 : ℕ) : ℤ) ≤ j → j ≤ (18 * ρ + 4 : ℕ) →
      (∃ k : ℤ, |k| ≤ ρ ∧ a - (ρ : ZMod L) + (j : ZMod L) = a + (k : ZMod L)) →
        0 ≤ j ∧ j ≤ (2 * ρ : ℕ) := by
    rintro a j h5 h6 ⟨k, hk, h7⟩
    have h8 : ((j : ℤ) : ZMod L) = ((ρ + k : ℤ) : ZMod L) := by
      push_cast; linear_combination h7
    rw [abs_le] at hk
    have := eq_of_cast_eq h8 (by rw [abs_lt]; push_cast at h5 h6 ⊢; omega)
    push_cast
    omega
  simp only at h1 h2
  exact ⟨key _ _ hj1 hj2 h3, key _ _ hl1 hl2 h4, by omega, by omega⟩

include hρ hN hL hiso in
/-- **What the first half hands on near `u`** lies in one column and in a short time. -/
theorem gathered_near : ∃ c s' : ℕ, c ≤ 4 * ρ ∧ u.1 - ρ ≤ s' ∧ s' ≤ u.1 - ρ + 10 * ρ ∧
    ∀ p : Pt₂ L, gout (2 * ρ) N I p.1 p.2.1 p.2.2 = 1 → Nr₂ (35 * ρ + 6) u p →
      p.2.1 = u.2.1 - (ρ : ZMod L) + (c : ZMod L) ∧
        (∃ l : ℕ, l ≤ 2 * ρ ∧ p.2.2 = u.2.2 - (ρ : ZMod L) + (l : ZMod L)) ∧
          s' ≤ p.1 ∧ p.1 ≤ s' + 2 * ρ := by
  have hbox := isolated₂_of_near hρ hL hiso
  obtain ⟨c, s', h1, h2, h3, h4⟩ := hbox.gathered (N := N) (by omega) hN
  refine ⟨c, s', by omega, h2, by omega, ?_⟩
  rintro ⟨t, x, y⟩ hp hup
  obtain ⟨t₀, m, h5, h6, h7, h8⟩ := (gcover N (by omega : 1 ≤ 2 * ρ) I (t + 1) x y).out hp
  have h9 : Nr₂ (14 * ρ + 1) (t, x, y) (t₀, x - (m : ZMod L), y) :=
    ⟨by simp only; omega, by simp only; omega,
      ⟨-(m : ℤ), by rw [abs_neg, Nat.abs_cast]; push_cast; omega, by push_cast; ring⟩,
      shift_zero _ _⟩
  obtain ⟨g1, g2, g3, g4⟩ := hiso _ h6 ((hup.trans h9).mono (by omega))
  obtain ⟨j, hj1, hj2, hj3⟩ := offset_of_near g3
  obtain ⟨l, hl1, hl2, hl3⟩ := offset_of_near g4
  simp only at g1 g2 hj3 hl3
  obtain ⟨l', rfl⟩ := Int.eq_ofNat_of_zero_le hl1
  have hx : x = u.2.1 - (ρ : ZMod L) + ((j + m : ℤ) : ZMod L) := by
    push_cast; linear_combination hj3
  have hout : (gat (2 * ρ) N (u.2.1 - (ρ : ZMod L)) (u.2.2 - (ρ : ZMod L)) I (t + 1) (j + m)
      (l' : ℤ)).o = 1 := by
    unfold gat
    rw [← hx, ← hl3]
    exact hp
  obtain ⟨g5, g6, g7⟩ := h4 t (j + m) l' (by omega) (by push_cast; omega) (by omega)
    (by push_cast; omega) (by omega) (by omega) hout
  refine ⟨?_, ⟨l', by omega, by simpa using hl3⟩, g6, g7⟩
  simp only
  rw [hx, g5, Int.cast_natCast]

include hρ hN hL hiso in
/-- **An isolated box is cleared**, if the charges handed on by the first half are even. -/
theorem clear_box [NeZero L] (hw : 1 ≤ 2 * ρ) {S R : ℕ} (hS : u.1 + 12 * ρ + 1 ≤ S)
    (hR : 12 * ρ ≤ R) (hR' : R ≤ 35 * ρ + 6)
    (heven : ∑ t ∈ range S, ∑ x, ∑ y, Chain₂.inBox R u (gout (2 * ρ) N I) t x y = 0) {p : Pt₂ L}
    (hp : Nr₂ (25 * ρ + 5) u p) : (planeLevel (2 * ρ) N hw).out I p.1 p.2.1 p.2.2 = 0 := by
  obtain ⟨c, s', h1, h2, h3, h4⟩ := gathered_near hρ hN hL hiso
  set a₂ := u.2.2 - (ρ : ZMod L) with ha₂
  set xc := u.2.1 - (ρ : ZMod L) + (c : ZMod L) with hxc
  set J := gout (2 * ρ) N I with hJ
  -- the column
  have hcol : ∃ k : ℤ, |k| ≤ (4 * ρ : ℕ) ∧ xc = u.2.1 + (k : ZMod L) :=
    ⟨c - ρ, by rw [abs_le]; push_cast; omega, by rw [hxc]; push_cast; ring⟩
  have hbox : Isolated (2 * ρ) (16 * ρ + 3) s' a₂ fun t y => J t xc y := by
    refine ⟨by omega, fun t j hI hj1 hj2 ht1 ht2 => ?_, ?_⟩
    · obtain ⟨-, ⟨l, hl, h5⟩, h6, h7⟩ := h4 (t, xc, a₂ + (j : ZMod L)) hI
        ⟨by simp only; omega, by simp only; omega,
          (by obtain ⟨k, hk, h⟩ := hcol; exact ⟨k, by push_cast at hk ⊢; omega, h⟩),
          near_of_offset _ (by push_cast; omega) (by push_cast; omega)⟩
      simp only at h5 h6 h7
      have h8 : ((j : ℤ) : ZMod L) = ((l : ℤ) : ZMod L) := by
        rw [Int.cast_natCast]; exact add_left_cancel h5
      have := eq_of_cast_eq h8 (by rw [abs_lt]; push_cast at hj1 hj2 ⊢; omega)
      push_cast
      omega
    · -- the sum over the box
      rw [← sum_product', ← heven]
      simp only [← sum_product']
      refine sum_of_injOn (fun a : ℕ × ℕ => ((s' + a.2, xc, a₂ + ((a.1 : ℕ) : ZMod L)) : Pt₂ L))
        ?_ ?_ ?_ ?_
      · rintro ⟨n, i⟩ hn ⟨n', i'⟩ hn' heq
        have hn1 := mem_product.1 (mem_coe.1 hn)
        have hn2 := mem_product.1 (mem_coe.1 hn')
        simp only [mem_range] at hn1 hn2
        simp only [Prod.mk.injEq, true_and] at heq
        obtain ⟨h5, h6⟩ := heq
        have h7 : ((n : ℤ) : ZMod L) = ((n' : ℤ) : ZMod L) := by
          simpa using add_left_cancel h6
        have := eq_of_cast_eq h7 (by rw [abs_lt]; omega)
        simp only [Prod.mk.injEq]
        omega
      · rintro ⟨n, i⟩ hn
        have hn1 := mem_product.1 (mem_coe.1 hn)
        simp only [mem_range] at hn1
        simp only [coe_product, coe_range, coe_univ, Set.mem_prod, Set.mem_Iio, Set.mem_univ,
          and_true]
        omega
      · rintro ⟨t, x, y⟩ - hnot
        by_contra hne
        have h5 : Nr₂ R u (t, x, y) := by
          by_contra h5; exact hne (Chain₂.inBox_of_not h5)
        have h6 : J t x y = 1 := by
          rw [← F2.ne_zero_iff_eq_one]
          have := Chain₂.inBox_of (f := J) h5
          rwa [this] at hne
        obtain ⟨h7, ⟨l, hl, h8⟩, h9, h10⟩ := h4 (t, x, y) h6 (h5.mono hR')
        simp only at h7 h8 h9 h10
        refine hnot ⟨(l, t - s'), ?_, ?_⟩
        · exact mem_coe.2 (mem_product.2 ⟨mem_range.2 (by simp only; omega),
            mem_range.2 (by simp only; omega)⟩)
        · simp only [Prod.mk.injEq]
          exact ⟨by omega, h7.symm, h8.symm⟩
      · rintro ⟨n, i⟩ hn
        obtain ⟨hn1, hn2⟩ := mem_product.1 hn
        have hn1 := mem_range.1 hn1
        have hn2 := mem_range.1 hn2
        simp only at hn1 hn2
        refine (Chain₂.inBox_of ⟨by simp only; omega, by simp only; omega, ?_, ?_⟩).symm
        · obtain ⟨k, hk, h⟩ := hcol
          exact ⟨k, by push_cast at hk ⊢; omega, h⟩
        · have := near_of_offset (ρ := ρ) (R := R) u.2.2 (j := (n : ℤ)) (by omega) (by omega)
          simpa using this
  -- a charge handed on
  obtain ⟨t, x, y⟩ := p
  refine (F2.eq_zero_or_eq_one _).resolve_right fun hone => ?_
  have hone' : handed (2 * ρ) N (fun t y => J t x y) t y = 1 := hone
  obtain ⟨t₀, n, h5, h6, h7, h8⟩ := near_handed N hw _ hone'
  have h9 : Nr₂ (10 * ρ + 1) (t, x, y) (t₀, x, y - (n : ZMod L)) :=
    ⟨by simp only; omega, by simp only; omega, shift_zero _ _,
      ⟨-(n : ℤ), by rw [abs_neg, Nat.abs_cast]; push_cast; omega, by push_cast; ring⟩⟩
  obtain ⟨g1, ⟨l, hl, g2⟩, g3, g4⟩ := h4 _ h6 ((hp.trans h9).mono (by omega))
  simp only at g1 g2 g3 g4
  have h10 := hbox.out_eq_zero (N := N) hw hN (t := t + 1) (j := l + n) (by omega)
    (by push_cast; omega) (by omega) (by omega)
  have h11 : a₂ + ((l + n : ℤ) : ZMod L) = y := by push_cast; linear_combination -g2
  unfold at' at h10
  rw [h11] at h10
  unfold handed at hone'
  rw [g1] at hone'
  exact absurd (h10.symm.trans hone') (by decide)

end Clear

end LocalDecoder.Sweep
