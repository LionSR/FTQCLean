/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Decoder.PlaneLevel

/-!
# From one level to the next on the torus `(ℤ/L)²`

`level_step₂`: let a chain within distance `D` of a set `E` of points have the input of a level as
its boundary, let `E' ⊆ E`, and let every point of `E` outside `E'` have the points of `E` within
distance `M` already within distance `r`. Then the charges that the level hands on are the boundary
of a chain within distance `25 D + 24 r + 29` of `E'`, and summed over time the old chain, the
corrections of the level and the new chain differ by a cycle that does not wind around the torus.
-/

open Finset

namespace LocalDecoder.Sweep

variable {L : ℕ}

/-- The assumptions on a level: the chain `c` is within distance `D` of `E`, and the points of `E`
outside `E'` are isolated. -/
structure StepData₂ (ρ D r M N : ℕ) (E E' : Finset (Pt₂ L)) (c : Chain₂ L) (I : Fn L) : Prop where
  hρ : ρ = r + D + 1
  hM : 49 * ρ + D + 11 ≤ M
  hL : 60 * ρ + 10 ≤ L
  hN : 2 * ρ < N
  isolated : ∀ u ∈ E, u ∉ E' → ∀ v ∈ E, Nr₂ M u v → Nr₂ r u v
  boundary : ∀ t x y, c.bdy t x y = I t x y
  near : ∀ p, c.On p → ∃ v ∈ E, Nr₂ D v p

namespace StepData₂

variable {ρ D r M N : ℕ} {E E' : Finset (Pt₂ L)} {c : Chain₂ L} {I : Fn L}

theorem near_insertion (h : StepData₂ ρ D r M N E E' c I) {p : Pt₂ L}
    (hp : I p.1 p.2.1 p.2.2 = 1) : ∃ v ∈ E, Nr₂ (D + 1) v p := by
  rw [← h.boundary] at hp
  obtain ⟨q, h1, h2⟩ := Chain₂.exists_on_of_bdy hp
  obtain ⟨v, hv, h3⟩ := h.near q h1
  exact ⟨v, hv, h3.trans h2⟩

/-- Near an isolated point all insertions are within distance `ρ`. -/
theorem insertion_near (h : StepData₂ ρ D r M N E E' c I) {u p : Pt₂ L} (hu : u ∈ E)
    (hu' : u ∉ E') {m : ℕ} (hm : m + D + 1 ≤ M) (hup : Nr₂ m u p)
    (hp : I p.1 p.2.1 p.2.2 = 1) : Nr₂ ρ u p := by
  obtain ⟨v, hv, h1⟩ := h.near_insertion hp
  have h2 := h.isolated u hu hu' v hv ((hup.trans h1.symm).mono (by omega))
  exact (h2.trans h1).mono (by have := h.hρ; omega)

/-- Near an isolated point the chain and the world lines of a stage are close to it. -/
theorem shell (h : StepData₂ ρ D r M N E E' c I) {K : ℕ} (A : Stage L K)
    (hK : ρ + 2 * K + D + 3 ≤ M) {u p : Pt₂ L} (hu : u ∈ E) (hu' : u ∉ E')
    (hp : (c.add (A.lines I)).On p) (hup : Nr₂ (ρ + K + 2) u p) : Nr₂ (ρ + K) u p := by
  have hρ := h.hρ
  rcases Chain₂.on_add hp with hp | hp
  · obtain ⟨v, hv, h1⟩ := h.near p hp
    have h2 := h.isolated u hu hu' v hv ((hup.trans h1.symm).mono (by omega))
    exact (h2.trans h1).mono (by omega)
  · obtain ⟨q, hq, h1⟩ := A.near I p hp
    have h2 := h.insertion_near hu hu' (m := ρ + K + 2 + K) (by omega) (hup.trans h1.symm) hq
    exact h2.trans h1

theorem bdy_lines (h : StepData₂ ρ D r M N E E' c I) {K : ℕ} (A : Stage L K) (t : ℕ)
    (x y : ZMod L) : (c.add (A.lines I)).bdy t x y = A.out I t x y := by
  rw [Chain₂.bdy_add, h.boundary, A.bdy, ← add_assoc, F2.add_self, zero_add]

/-- **Near an isolated point nothing is handed on.** -/
theorem out_eq_zero [NeZero L] (h : StepData₂ ρ D r M N E E' c I) (hw : 1 ≤ 2 * ρ) {u : Pt₂ L}
    (hu : u ∈ E) (hu' : u ∉ E') {t : ℕ} {x y : ZMod L} (hup : Nr₂ (25 * ρ + 5) u (t, x, y)) :
    (planeLevel (2 * ρ) N hw).out I t x y = 0 := by
  have hM := h.hM
  have hshell := fun p => h.shell (gather (2 * ρ) N hw) (by omega) (u := u) (p := p) hu hu'
  have heven := Chain₂.sum_bdy_eq_zero (S := u.1 + (ρ + (7 * (2 * ρ) + 3)) + 2) hshell (by omega)
  refine clear_box (p := (t, x, y)) (by omega) h.hN h.hL (fun p hp hup' =>
    h.insertion_near hu hu' (by omega) hup' hp) hw (R := ρ + (7 * (2 * ρ) + 3) + 1)
      (S := u.1 + (ρ + (7 * (2 * ρ) + 3)) + 2) (by omega) (by omega) (by omega) ?_ hup
  rw [← heven]
  refine sum_congr rfl fun t _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold Chain₂.inBox
  rw [h.bdy_lines]
  rfl

end StepData₂

variable {ρ D r M N : ℕ} {E E' : Finset (Pt₂ L)} {c : Chain₂ L} {I : Fn L}

/-- The sum over time of the first and the second component. -/
def total₁ (S : ℕ) (c : Chain₂ L) (x y : ZMod L) : F2 := ∑ t ∈ range S, c.h₁ t x y

/-- The sum over time of the edges in the second direction. -/
def total₂ (S : ℕ) (c : Chain₂ L) (x y : ZMod L) : F2 := ∑ t ∈ range S, c.h₂ t x y

theorem total₁_add (S : ℕ) (c c' : Chain₂ L) (x y : ZMod L) :
    total₁ S (c.add c') x y = total₁ S c x y + total₁ S c' x y := sum_add_distrib

theorem total₂_add (S : ℕ) (c c' : Chain₂ L) (x y : ZMod L) :
    total₂ S (c.add c') x y = total₂ S c x y + total₂ S c' x y := sum_add_distrib

theorem trivial₂_zero [NeZero L] : Trivial₂ (fun _ _ : ZMod L => 0) fun _ _ => 0 :=
  ⟨by simp, by simp, by simp⟩

/-- **One level.** -/
theorem level_step₂ [NeZero L] (h : StepData₂ ρ D r M N E E' c I) (hw : 1 ≤ 2 * ρ) :
    ∃ c' : Chain₂ L,
      (∀ t x y, c'.bdy t x y = (planeLevel (2 * ρ) N hw).out I t x y) ∧
      (∀ p, c'.On p → ∃ v ∈ E', Nr₂ (25 * D + 24 * r + 29) v p) ∧
      ∀ S, (∀ v ∈ E, v.1 + (25 * ρ + 4) + 2 ≤ S) →
        Trivial₂ (fun x y => total₁ S c' x y +
            (total₁ S c x y + total₁ S ((planeLevel (2 * ρ) N hw).lines I) x y))
          fun x y => total₂ S c' x y +
            (total₂ S c x y + total₂ S ((planeLevel (2 * ρ) N hw).lines I) x y) := by
  classical
  have hρ := h.hρ
  have hM := h.hM
  have hL := h.hL
  set A := planeLevel (L := L) (2 * ρ) N hw with hA
  set K := ρ + (7 * (2 * ρ) + 3 + (5 * (2 * ρ) + 1)) with hK
  set c₀ := c.add (A.lines I) with hc₀
  have key : ∀ F : Finset (Pt₂ L), (∀ u ∈ F, u ∈ E ∧ u ∉ E') → ∃ c' : Chain₂ L,
      (∀ t x y, c'.bdy t x y = A.out I t x y) ∧
      (∀ p, c'.On p → c₀.On p ∧ ∀ u ∈ F, ¬ Nr₂ K u p) ∧
      ∀ S, (∀ v ∈ E, v.1 + (25 * ρ + 4) + 2 ≤ S) →
        Trivial₂ (fun x y => total₁ S c' x y + total₁ S c₀ x y)
          fun x y => total₂ S c' x y + total₂ S c₀ x y := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      refine fun _ => ⟨c₀, h.bdy_lines A, fun p hp => ⟨hp, by simp⟩, fun S _ => ?_⟩
      simp only [F2.add_self]
      exact trivial₂_zero
    | insert u F _ ih =>
      intro hF
      obtain ⟨hu, hu'⟩ := hF u (mem_insert_self _ _)
      obtain ⟨c', h1, h2, h3⟩ := ih fun v hv => hF v (mem_insert_of_mem hv)
      have hc1 : ∀ p : Pt₂ L, c'.On p → Nr₂ (K + 2) u p → Nr₂ K u p :=
        fun p hp => h.shell A (by omega) hu hu' (h2 p hp).1
      have hc2 : ∀ t x y, Nr₂ (K + 1) u (t, x, y) → c'.bdy t x y = 0 := fun t x y hx => by
        rw [h1]; exact h.out_eq_zero hw hu hu' (hx.mono (by omega))
      refine ⟨c'.cut K u, fun t x y => (Chain₂.bdy_cut hc1 hc2 t x y).trans (h1 t x y),
        fun p hp => ?_, fun S hS => ?_⟩
      · obtain ⟨h4, h5⟩ := Chain₂.on_cut hp
        refine ⟨(h2 p h4).1, fun v hv => ?_⟩
        rcases mem_insert.1 hv with rfl | hv
        · exact h5
        · exact (h2 p h4).2 v hv
      · have h6 := (Chain₂.trivial_box hc1 hc2 (by omega) (S := S)
          (by have := hS u hu; omega)).add (h3 S hS)
        convert h6 using 3
        · unfold Chain₂.cut
          rw [total₁_add]
          change _ = total₁ S _ _ _ + _
          ring
        · unfold Chain₂.cut
          rw [total₂_add]
          change _ = total₂ S _ _ _ + _
          ring
  obtain ⟨c', h1, h2, h3⟩ := key (E \ E') fun u hu => mem_sdiff.1 hu
  refine ⟨c', h1, fun p hp => ?_, fun S hS => ?_⟩
  · obtain ⟨h4, h5⟩ := h2 p hp
    have hnear : ∃ v ∈ E, Nr₂ (25 * D + 24 * r + 29) v p := by
      rcases Chain₂.on_add h4 with h6 | h6
      · obtain ⟨v, hv, h7⟩ := h.near p h6
        exact ⟨v, hv, h7.mono (by omega)⟩
      · obtain ⟨q, hq, h7⟩ := A.near I p h6
        obtain ⟨v, hv, h8⟩ := h.near_insertion hq
        exact ⟨v, hv, (h8.trans h7).mono (by omega)⟩
    obtain ⟨v, hv, h6⟩ := hnear
    refine ⟨v, ?_, h6⟩
    by_contra hv'
    exact h5 v (mem_sdiff.2 ⟨hv, hv'⟩) (h6.mono (by omega))
  · have h4 := h3 S hS
    simp only [hc₀, total₁_add, total₂_add] at h4
    exact h4

/-! ### All levels -/

/-- The width of the level `k`. -/
def width₂ (k : ℕ) : ℕ := 2 * (80 * 128 ^ k + 1)

theorem one_le_width₂ (k : ℕ) : 1 ≤ width₂ k := by unfold width₂; omega

/-- The input of the level `k`. -/
def input₂ (N : ℕ) (I : Fn L) : ℕ → Fn L
  | 0 => I
  | k + 1 => (planeLevel (width₂ k) N (one_le_width₂ k)).out (input₂ N I k)

/-- The world lines of the level `k`. -/
def lines₂ (N : ℕ) (I : Fn L) (k : ℕ) : Chain₂ L :=
  (planeLevel (width₂ k) N (one_le_width₂ k)).lines (input₂ N I k)

/-- **A hierarchy of isolated points**: every point of `E k` outside `E (k + 1)` has the points of
`E k` within distance `4032 · 128^k` already within distance `64 · 128^k`. -/
structure Hierarchy₂ (E : ℕ → Finset (Pt₂ L)) (m : ℕ) : Prop where
  isolated : ∀ k ≤ m, ∀ u ∈ E k, u ∉ E (k + 1) → ∀ v ∈ E k,
    Nr₂ (4032 * 128 ^ k) u v → Nr₂ (64 * 128 ^ k) u v
  sub : ∀ k ≤ m, E (k + 1) ⊆ E k
  final : E (m + 1) = ∅

/-- **All levels together.** -/
theorem levels_step₂ [NeZero L] {m N : ℕ} (hL : 5000 * 128 ^ m ≤ L) (hN : width₂ m < N)
    {E : ℕ → Finset (Pt₂ L)} (hE : Hierarchy₂ E m) {c : Chain₂ L} {I : Fn L}
    (hbd : ∀ t x y, c.bdy t x y = I t x y) (hnear : ∀ p, c.On p → p ∈ E 0) {S : ℕ}
    (hS : ∀ v ∈ E 0, v.1 + (2000 * 128 ^ m + 31) ≤ S) {k : ℕ} (hk : k ≤ m + 1) :
    E k ⊆ E 0 ∧ ∃ c' : Chain₂ L,
      (∀ t x y, c'.bdy t x y = input₂ N I k t x y) ∧
      (∀ p, c'.On p → ∃ v ∈ E k, Nr₂ (16 * 128 ^ k) v p) ∧
      Trivial₂ (fun x y => total₁ S c' x y + (total₁ S c x y +
          ∑ j ∈ range k, total₁ S (lines₂ N I j) x y))
        fun x y => total₂ S c' x y + (total₂ S c x y +
          ∑ j ∈ range k, total₂ S (lines₂ N I j) x y) := by
  induction k with
  | zero =>
    refine ⟨subset_rfl, c, hbd, fun p hp => ⟨p, hnear p hp, nr₂_refl _ _⟩, ?_⟩
    simp only [range_zero, sum_empty, add_zero, F2.add_self]
    exact trivial₂_zero
  | succ k ih =>
    obtain ⟨hsub, c', h1, h2, h3⟩ := ih (by omega)
    have hkm : k ≤ m := by omega
    have hpow := Nat.pow_le_pow_right (show 0 < 128 by norm_num) hkm
    have hpos : 1 ≤ 128 ^ k := Nat.one_le_pow _ _ (by norm_num)
    have hdata : StepData₂ (80 * 128 ^ k + 1) (16 * 128 ^ k) (64 * 128 ^ k) (4032 * 128 ^ k) N
        (E k) (E (k + 1)) c' (input₂ N I k) :=
      { hρ := by omega
        hM := by omega
        hL := by omega
        hN := by unfold width₂ at hN; omega
        isolated := hE.isolated k hkm
        boundary := h1
        near := h2 }
    obtain ⟨c₁, h4, h5, h6⟩ := level_step₂ hdata (one_le_width₂ k)
    refine ⟨(hE.sub k hkm).trans hsub, c₁, h4, fun p hp => ?_, ?_⟩
    · obtain ⟨v, hv, h7⟩ := h5 p hp
      exact ⟨v, hv, h7.mono (by rw [pow_succ]; omega)⟩
    · have h7 := (h6 S fun v hv => by have := hS v (hsub hv); omega).add h3
      have e1 : (fun x y => total₁ S c₁ x y + (total₁ S c x y +
          ∑ j ∈ range (k + 1), total₁ S (lines₂ N I j) x y)) =
          fun x y => total₁ S c₁ x y + (total₁ S c' x y + total₁ S (lines₂ N I k) x y) +
            (total₁ S c' x y + (total₁ S c x y +
              ∑ j ∈ range k, total₁ S (lines₂ N I j) x y)) := by
        funext x y
        rw [sum_range_succ]
        have := F2.add_self (total₁ S c' x y)
        linear_combination -this
      have e2 : (fun x y => total₂ S c₁ x y + (total₂ S c x y +
          ∑ j ∈ range (k + 1), total₂ S (lines₂ N I j) x y)) =
          fun x y => total₂ S c₁ x y + (total₂ S c' x y + total₂ S (lines₂ N I k) x y) +
            (total₂ S c' x y + (total₂ S c x y +
              ∑ j ∈ range k, total₂ S (lines₂ N I j) x y)) := by
        funext x y
        rw [sum_range_succ]
        have := F2.add_self (total₂ S c' x y)
        linear_combination -this
      rw [e1, e2]
      exact h7

end LocalDecoder.Sweep
