/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.Async.Step

/-!
# Going back in time in the asynchronous dynamics

A block of rounds from `a` to `b` without errors near. A marked vertex at the end is followed back
to the start of the block in two ways.

* `exists_stay`: **no coordinate gets worse, for any choice of the active faces.** For every
  direction `k` there is a marked vertex at the start with the same coordinate `k`, at a distance
  of less than `R`, or the event `Fast` occurs.
* `exists_descend`: there is a marked vertex at some time with a sum of the coordinates that is
  smaller by at least `g`, or the event `Slow` occurs.

The events `Fast` and `Slow` depend only on the active faces near the vertex, and not on the marks.
`Slow` is defined with the *last* round in which a face is alone. So it is a composition of
independent waiting times, and no union over times is needed.
-/

open Finset

namespace SweepRule.Dim

variable {d L : ℕ}

section Events

variable (A : ℕ → Vertex d L → Finset (Fin d) → Prop) (a : ℕ)

/-- `R` active faces, one after the other at different times between `a` and `b`, along a path of
`R` steps back from `y`. -/
def Fast : ℕ → (Fin d → ℤ) → ℕ → Prop
  | 0, _, _ => True
  | R + 1, y, b => ∃ r, a ≤ r ∧ r < b ∧ ∃ i j, i ≠ j ∧ A r (proj L (y - shiftZ {i, j})) {i, j} ∧
      Fast R (y - shiftZ {i}) r

/-- Between `a` and `b` the face `S` at `x` is never alone. -/
def Idle (x : Fin d → ℤ) (S : Finset (Fin d)) (b : ℕ) : Prop :=
  ∀ r, a ≤ r → r < b → ¬ Alone (A r) (proj L x) S

/-- A path of less than `g` steps back from `x`, with a waiting time for a face that is alone at
every vertex, reaches the time `a`. -/
def Slow : ℕ → (Fin d → ℤ) → ℕ → Prop
  | 0, _, _ => False
  | g + 1, x, b => ∃ S : Finset (Fin d), #S = 2 ∧ (Idle A a x S b ∨
      ∃ r, a ≤ r ∧ r < b ∧ Alone (A r) (proj L x) S ∧ Idle A (r + 1) x S b ∧
        ∃ I : Finset (Fin d), #I ≤ 2 ∧ I ≠ ∅ ∧ Slow g (x - shiftZ I) r)

variable {A a}

theorem Fast.mono {R : ℕ} {y : Fin d → ℤ} {b b' : ℕ} (h : Fast A a R y b) (hb : b ≤ b') :
    Fast A a R y b' := by
  cases R with
  | zero => trivial
  | succ R =>
    obtain ⟨r, h1, h2, h3⟩ := h
    exact ⟨r, h1, h2.trans_le hb, h3⟩

/-- The last round before `b` in which a face is alone. -/
theorem idle_or_exists_last (x : Fin d → ℤ) (S : Finset (Fin d)) (b : ℕ) :
    Idle A a x S b ∨ ∃ r, a ≤ r ∧ r < b ∧ Alone (A r) (proj L x) S ∧ Idle A (r + 1) x S b := by
  induction b with
  | zero => exact .inl fun r _ h => absurd h (Nat.not_lt_zero r)
  | succ b ih =>
    by_cases hab : a ≤ b
    · by_cases h : Alone (A b) (proj L x) S
      · exact .inr ⟨b, hab, b.lt_succ_self, h, fun r h1 h2 => by omega⟩
      · have key : ∀ {a'}, Idle A a' x S b → Idle A a' x S (b + 1) := fun hi r h1 h2 => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h3 | rfl
          exacts [hi r h1 h3, h]
        rcases ih with ih | ⟨r, h1, h2, h3, h4⟩
        exacts [.inl (key ih), .inr ⟨r, h1, h2.trans b.lt_succ_self, h3, key h4⟩]
    · exact .inl fun r h1 h2 => by omega

/-- An earlier start is easier. -/
theorem Slow.anti {g : ℕ} : ∀ {x : Fin d → ℤ} {b b' : ℕ}, Slow A a g x b → b' ≤ b →
    Slow A a g x b' := by
  induction g with
  | zero => exact fun h _ => h
  | succ g ih =>
    rintro x b b' ⟨S, hS, h⟩ hb
    refine ⟨S, hS, ?_⟩
    rcases idle_or_exists_last (A := A) (a := a) x S b' with h' | ⟨r', h1', h2', h3', h4'⟩
    · exact .inl h'
    · rcases h with h | ⟨r, h1, h2, h3, h4, I, hI, hne, h5⟩
      · exact absurd h3' (h r' h1' (h2'.trans_le hb))
      · refine .inr ⟨r', h1', h2', h3', h4', I, hI, hne, ih h5 ?_⟩
        by_contra! h6
        exact h4 r' h6 (h2'.trans_le hb) h3'

end Events

variable (A : ℕ → Vertex d L → Finset (Fin d) → Prop) [∀ t v S, Decidable (A t v S)]
  (N : ℕ → Cell d L → F2)

/-- The errors with the active faces `A t` in the round `t`, and exact measurements. -/
def asyncErrors : ℕ → Cell d L → F2 := errors (fun t => asyncRule (A t)) N 0

/-- The vertex `x` of the infinite lattice is marked at the time `t`. -/
def MarkedAt (t : ℕ) (x : Fin d → ℤ) : Prop := Marked (boundary (asyncErrors A N t)) (proj L x)

/-- No errors near `x` between `a` and `b`. -/
def Quiet (a b : ℕ) (x : Fin d → ℤ) (ρ : ℕ) : Prop :=
  ∀ t, a ≤ t → t < b → ∀ y : Fin d → ℤ, (∀ i, y i ≤ x i ∧ x i ≤ y i + ρ) →
    ¬ noisy (N t) 0 (proj L y)

variable {A N} {a b : ℕ}

theorem shiftZ_bounds (I : Finset (Fin d)) (i : Fin d) : 0 ≤ shiftZ I i ∧ shiftZ I i ≤ 1 := by
  unfold shiftZ
  split_ifs <;> simp

omit [∀ t v S, Decidable (A t v S)] in
theorem Quiet.step {x : Fin d → ℤ} {ρ b' : ℕ} (h : Quiet (L := L) N a b x (ρ + 1)) (hb : b' ≤ b)
    (I : Finset (Fin d)) : Quiet (L := L) N a b' (x - shiftZ I) ρ := fun t h1 h2 y hy =>
  h t h1 (h2.trans_le hb) y fun i => by
    have h3 := hy i
    have h4 := shiftZ_bounds I i
    rw [Pi.sub_apply] at h3
    push_cast
    constructor <;> linarith

theorem Quiet.self {x : Fin d → ℤ} {ρ t : ℕ} (h : Quiet (L := L) N a b x ρ) (h1 : a ≤ t)
    (h2 : t < b) : ¬ noisy (N t) 0 (proj L x) :=
  h t h1 h2 x fun i => ⟨le_rfl, by linarith [Int.natCast_nonneg ρ]⟩

theorem markedAt_step {t : ℕ} {x : Fin d → ℤ} (hF : ¬ noisy (N t) 0 (proj L x))
    (hx : MarkedAt A N (t + 1) x) : MarkedAt A N t x ∨ ∃ i j, i ≠ j ∧
      A t (proj L (x - shiftZ {i, j})) {i, j} ∧ MarkedAt A N t (x - shiftZ {i}) ∧
        MarkedAt A N t (x - shiftZ {j}) := by
  rcases marked_step (act := A t) (E := asyncErrors A N t) hF hx with h | ⟨i, j, h1, h2, h3, h4⟩
  · exact .inl h
  · refine .inr ⟨i, j, h1, ?_, ?_, ?_⟩
    · rwa [proj_sub_shiftZ, shift_pair h1, ← sub_sub]
    · unfold MarkedAt
      rwa [proj_sub_shiftZ, shift_singleton]
    · unfold MarkedAt
      rwa [proj_sub_shiftZ, shift_singleton]

/-- **No coordinate gets worse.** This holds for every choice of the active faces. -/
theorem exists_stay (hab : a ≤ b) (k : Fin d) : ∀ {R : ℕ} {y : Fin d → ℤ},
    Quiet (L := L) N a b y R → MarkedAt A N b y → Fast A a R y b ∨
      ∃ y', MarkedAt A N a y' ∧ y' k = y k ∧ ∀ i, y' i ≤ y i ∧ y i ≤ y' i + R := by
  induction b, hab using Nat.le_induction with
  | base =>
    exact fun _ h => .inr ⟨_, h, rfl, fun i => ⟨le_rfl, by linarith [Int.natCast_nonneg ‹ℕ›]⟩⟩
  | succ b hab ih =>
    intro R y hq hy
    cases R with
    | zero => exact .inl trivial
    | succ R =>
      rcases markedAt_step (hq.self hab b.lt_succ_self) hy with h | ⟨i, j, hij, hA, hi, hj⟩
      · have hq' : Quiet (L := L) N a b y (R + 1) := fun t h1 h2 =>
          hq t h1 (h2.trans b.lt_succ_self)
        exact (ih hq' h).imp_left fun h => h.mono b.le_succ
      · have key : ∀ i j, i ≠ j → k ≠ i → A b (proj L (y - shiftZ {i, j})) {i, j} →
            MarkedAt A N b (y - shiftZ {i}) → Fast A a (R + 1) y (b + 1) ∨ ∃ y',
              MarkedAt A N a y' ∧ y' k = y k ∧ ∀ i, y' i ≤ y i ∧ y i ≤ y' i + (R + 1 : ℕ) := by
          intro i j hij hki hA hi
          rcases ih (hq.step b.le_succ {i}) hi with h | ⟨y', h1, h2, h3⟩
          · exact .inl ⟨b, hab, b.lt_succ_self, i, j, hij, hA, h⟩
          · refine .inr ⟨y', h1, ?_, fun l => ?_⟩
            · rw [h2, Pi.sub_apply]
              simp [shiftZ, hki]
            · have h4 := h3 l
              have h5 := shiftZ_bounds {i} l
              rw [Pi.sub_apply] at h4
              push_cast
              constructor <;> linarith
        by_cases hki : k = i
        · exact key j i hij.symm (hki ▸ hij) (by rwa [pair_comm]) hj
        · exact key i j hij hki hA hi

/-- An even set of marked forward edges that is not empty has two edges. -/
theorem exists_two {s : Cell d L → F2} {v : Vertex d L} (hp : parity s v = 0)
    (hb : ∀ i, s (v - e i, {i}) = 0) (hm : Marked s v) :
    ∃ i j, i ≠ j ∧ s (v, {i}) ≠ 0 ∧ s (v, {j}) ≠ 0 := by
  obtain ⟨i, hi⟩ := hm
  have hi := hi.resolve_right fun h => h (hb i)
  by_contra! hc
  have h1 : ∑ j, s (v, {j}) = 0 := by simpa [parity, hb] using hp
  rw [sum_eq_single i (fun j _ hj => hc i j hj.symm hi) (by simp)] at h1
  exact hi h1

/-- **One stretch.** Going back from a marked vertex, there is a face at this vertex that is not
alone until a vertex strictly behind it is marked. -/
theorem exists_stretch (hd : 2 ≤ d) (hab : a ≤ b) {x : Fin d → ℤ}
    (hq : ∀ t, a ≤ t → t < b → ¬ noisy (N t) 0 (proj L x)) (hx : MarkedAt A N b x) :
    ∃ S : Finset (Fin d), #S = 2 ∧ (Idle A a x S b ∨ ∃ s, a ≤ s ∧ s < b ∧ Idle A (s + 1) x S b ∧
      ∃ I : Finset (Fin d), #I ≤ 2 ∧ I ≠ ∅ ∧ MarkedAt A N s (x - shiftZ I)) := by
  classical
  -- the last time with a marked vertex behind
  let P : ℕ → Prop := fun s => ∃ I : Finset (Fin d), #I ≤ 2 ∧ I ≠ ∅ ∧
    MarkedAt A N s (x - shiftZ I)
  -- from a time without such vertices up to `b`
  have key : ∀ c, a ≤ c → c ≤ b → (∀ s, c ≤ s → s < b → ¬ P s) →
      ∃ S : Finset (Fin d), #S = 2 ∧ Idle A c x S b := by
    intro c hac hcb hP
    rcases hcb.eq_or_lt with rfl | hcb
    · obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin d))) (n := 2)
        (by simpa using hd)
      exact ⟨S, hS, fun r h1 h2 => by omega⟩
    have hstep : ∀ s, c ≤ s → s < b → _ := fun s h1 h2 =>
      (marked_descend (act := A s) (E := asyncErrors A N s) (hq s (hac.trans h1) h2)).resolve_left
        fun ⟨I, hI, hne, hm⟩ => hP s h1 h2 ⟨I, hI, hne, by
          unfold MarkedAt; rwa [proj_sub_shiftZ]⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    obtain ⟨i, j, hij, hi, hj⟩ := exists_two (parity_boundary _ _)
      (hstep b' (by omega) (by omega)).1 hx
    have hall : ∀ n, ∀ s, s + n = b' + 1 → c ≤ s →
        boundary (asyncErrors A N s) (proj L x, {i}) ≠ 0 ∧
          boundary (asyncErrors A N s) (proj L x, {j}) ≠ 0 := by
      intro n
      induction n with
      | zero =>
        rintro s hs -
        obtain rfl : s = b' + 1 := hs
        exact ⟨hi, hj⟩
      | succ n ih =>
        intro s hs hcs
        obtain ⟨h1, h2⟩ := ih (s + 1) (by omega) (by omega)
        have h3 := (hstep s hcs (by omega)).2.1
        exact ⟨h3 i h1, h3 j h2⟩
    refine ⟨{i, j}, card_pair hij, fun r h1 h2 hal => ?_⟩
    obtain ⟨h3, h4⟩ := hall (b' + 1 - r) r (by omega) h1
    exact (hall (b' - r) (r + 1) (by omega) (by omega)).1
      ((hstep r h1 h2).2.2 i j hij hal h3 h4)
  by_cases hex : ∃ s, a ≤ s ∧ s < b ∧ P s
  · let s := Nat.findGreatest (fun s => a ≤ s ∧ s < b ∧ P s) b
    obtain ⟨s₀, hs₀⟩ := hex
    have hs : a ≤ s ∧ s < b ∧ P s :=
      Nat.findGreatest_spec (P := fun s => a ≤ s ∧ s < b ∧ P s) hs₀.2.1.le hs₀
    obtain ⟨S, hS, hI⟩ := key (s + 1) (by omega) hs.2.1 fun s' h1 h2 h3 =>
      absurd (Nat.le_findGreatest (P := fun s => a ≤ s ∧ s < b ∧ P s) h2.le ⟨by omega, h2, h3⟩)
        (by omega)
    exact ⟨S, hS, .inr ⟨s, hs.1, hs.2.1, hI, hs.2.2⟩⟩
  · push Not at hex
    obtain ⟨S, hS, hI⟩ := key a le_rfl hab hex
    exact ⟨S, hS, .inl hI⟩

/-- **The gain in height.** -/
theorem exists_descend (hd : 2 ≤ d) {g : ℕ} : ∀ {b : ℕ} {x : Fin d → ℤ}, a ≤ b →
    Quiet (L := L) N a b x g → MarkedAt A N b x → Slow A a g x b ∨ ∃ s y, a ≤ s ∧ s ≤ b ∧
      MarkedAt A N s y ∧ (∀ i, y i ≤ x i ∧ x i ≤ y i + g) ∧ (g : ℤ) ≤ ∑ i, (x i - y i) := by
  induction g with
  | zero =>
    exact fun hab _ hx => .inr ⟨_, _, hab, le_rfl, hx, fun i => by simp, by simp⟩
  | succ g ih =>
    intro b x hab hq hx
    obtain ⟨S, hS, h | ⟨s, h1, h2, h3, I, hI, hne, h4⟩⟩ :=
      exists_stretch hd hab (fun t ht1 ht2 => hq.self ht1 ht2) hx
    · exact .inl ⟨S, hS, .inl h⟩
    rcases ih h1 (hq.step h2.le I) h4 with h | ⟨s', y, h5, h6, h7, h8, h9⟩
    · refine .inl ⟨S, hS, ?_⟩
      rcases idle_or_exists_last (A := A) (a := a) x S b with h' | ⟨r, e1, e2, e3, e4⟩
      · exact .inl h'
      · refine .inr ⟨r, e1, e2, e3, e4, I, hI, hne, h.anti ?_⟩
        by_contra! h6
        exact h3 r h6 e2 e3
    · refine .inr ⟨s', y, h5, h6.trans h2.le, h7, fun i => ?_, ?_⟩
      · have e1 := h8 i
        have e2 := shiftZ_bounds I i
        rw [Pi.sub_apply] at e1
        push_cast
        constructor <;> linarith
      · have e1 : ∑ i, (x i - y i) = ∑ i, ((x - shiftZ I) i - y i) + #I := by
          rw [← sub_eq_iff_eq_add', ← sum_sub_distrib]
          simp [shiftZ]
        have e2 : (1 : ℤ) ≤ #I := by exact_mod_cast card_pos.2 (ne_empty_iff_nonempty.1 hne)
        rw [e1]
        push_cast
        linarith

end SweepRule.Dim
