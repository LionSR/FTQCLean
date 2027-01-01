/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.Model
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Excuses for the sweep rule

The syndrome after a round is explained by the syndrome before it, away from faults.

* `sum_syndrome_eq_zero`: the true syndrome has an even number of edges at every vertex.
* `exists_excuses`: **if a vertex `w` has a syndrome after a round and no fault is near, there are
  vertices `w - shift ω I` with a syndrome before the round**, for a set `I` of directions that does
  not contain a given direction, and for a set `I` that is not empty.

This is the only property of the rule that the proof of the threshold needs. Vertices with an odd
record are near measurement errors, so they do not occur here.
-/

open Finset

namespace SweepRule

variable {L : ℕ}

/-- One step in the direction `i` along the sweep direction. -/
def st (ω : Fin 3 → Bool) (i : Fin 3) : Vertex L := if ω i then e i else -e i

/-- The face `k` that belongs to the vertex `u`. -/
def faceAt (ω : Fin 3 → Bool) (u : Vertex L) (k : Fin 3) : Cell L :=
  (u - (if ω (k + 1) then 0 else e (k + 1)) - (if ω (k + 2) then 0 else e (k + 2)), k)

/-- The vertex is an end of an edge of `s`. -/
def Marked (s : Cell L → F2) (v : Vertex L) : Prop := ∃ i, s (v, i) ≠ 0 ∨ s (v - e i, i) ≠ 0

theorem owner_faceAt (ω : Fin 3 → Bool) (u : Vertex L) (k : Fin 3) :
    owner ω (faceAt ω u k) = u := by
  have key : ∀ a b : Vertex L, u - a - b + a + b = u := fun a b => by abel
  exact key _ _

theorem add_one_two (i : Fin 3) : i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧
    i + 2 + 2 = i + 1 := by revert i; decide

theorem bwd_eq (ω : Fin 3 → Bool) (v : Vertex L) (i : Fin 3) :
    bwd ω v i = fwd ω (v - st ω i) i := by
  unfold bwd fwd st
  split_ifs <;> simp

/-- The syndrome at a forward edge, by the owners of the faces. -/
theorem syndrome_fwd (ω : Fin 3 → Bool) (E : Cell L → F2) (v : Vertex L) (i : Fin 3) :
    syndrome E (fwd ω v i) = E (faceAt ω v (i + 1)) + E (faceAt ω (v - st ω (i + 2)) (i + 1)) +
      (E (faceAt ω v (i + 2)) + E (faceAt ω (v - st ω (i + 1)) (i + 2))) := by
  obtain ⟨h1, h2, h3, h4⟩ := add_one_two i
  simp only [syndrome, fwd, faceAt, st, h1, h2, h3, h4]
  cases ω i <;> cases ω (i + 1) <;> cases ω (i + 2) <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, sub_zero, sub_neg_eq_add] <;> abel_nf

theorem marked_iff (ω : Fin 3 → Bool) (s : Cell L → F2) (v : Vertex L) :
    Marked s v ↔ ∃ i, s (fwd ω v i) ≠ 0 ∨ s (bwd ω v i) ≠ 0 := by
  refine exists_congr fun i => ?_
  unfold fwd bwd
  cases ω i <;> simp [or_comm]

theorem marked_of_fwd {ω : Fin 3 → Bool} {s : Cell L → F2} {v : Vertex L} {i : Fin 3}
    (h : s (fwd ω v i) ≠ 0) : Marked s v ∧ Marked s (v + st ω i) :=
  ⟨(marked_iff ω s v).2 ⟨i, .inl h⟩, (marked_iff ω s _).2 ⟨i, .inr (by
    rwa [bwd_eq, add_sub_cancel_right])⟩⟩

theorem syndrome_add (E E' : Cell L → F2) : syndrome (E + E') = syndrome E + syndrome E' := by
  funext c
  simp only [syndrome, Pi.add_apply]
  abel

/-- The true syndrome is closed. -/
theorem sum_syndrome_eq_zero (ω : Fin 3 → Bool) (E : Cell L → F2) (v : Vertex L) :
    ∑ i, (syndrome E (fwd ω v i) + syndrome E (bwd ω v i)) = 0 := by
  have h2 : ∀ x : F2, x + x = 0 := by decide
  have key : ∀ a b c d f g h k l m n p : F2, (a + b + (c + d) + (f + g + (h + k))) +
      (l + m + (a + f) + (n + p + (b + g))) + (c + h + (l + n) + (d + k + (m + p))) = 0 := by
    intro a b c d f g h k l m n p
    calc _ = (a + a) + (b + b) + (c + c) + (d + d) + (f + f) + (g + g) + (h + h) + (k + k) +
          (l + l) + (m + m) + (n + n) + (p + p) := by abel
      _ = 0 := by simp only [h2]
  simp only [bwd_eq, syndrome_fwd]
  rw [Fin.sum_univ_three]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  rw [sub_right_comm v (st ω 1) (st ω 0), sub_right_comm v (st ω 2) (st ω 0),
    sub_right_comm v (st ω 2) (st ω 1)]
  exact Eq.trans (by abel) (key (E (faceAt ω v 1)) (E (faceAt ω (v - st ω 2) 1))
    (E (faceAt ω v 2)) (E (faceAt ω (v - st ω 1) 2)) (E (faceAt ω (v - st ω 0) 1))
    (E (faceAt ω (v - st ω 0 - st ω 2) 1)) (E (faceAt ω (v - st ω 0) 2))
    (E (faceAt ω (v - st ω 0 - st ω 1) 2)) (E (faceAt ω v 0)) (E (faceAt ω (v - st ω 2) 0))
    (E (faceAt ω (v - st ω 1) 0)) (E (faceAt ω (v - st ω 1 - st ω 2) 0)))

/-! ### Faults near a vertex -/

/-- A new error on a face at `u`, or a measurement error on an edge at `u`. -/
def Touched (ω : Fin 3 → Bool) (N M : Cell L → F2) (u : Vertex L) : Prop :=
  Marked M u ∨ ∃ (I : Finset (Fin 3)) (k : Fin 3), k ∉ I ∧
    N (faceAt ω (u - ∑ i ∈ I, st ω i) k) ≠ 0

/-- The displacement for a set of directions. -/
def shift (ω : Fin 3 → Bool) (I : Finset (Fin 3)) : Vertex L := ∑ i ∈ I, st ω i

/-- The vertices near a fault, where the round is not controlled. -/
def noisy (ω : Fin 3 → Bool) (N M : Cell L → F2) (w : Vertex L) : Prop :=
  ∃ I : Finset (Fin 3), #I ≤ 2 ∧ Touched ω N M (w - shift ω I)

/-- Away from faults the record is the true syndrome. -/
theorem record_eq {ω : Fin 3 → Bool} {E N M : Cell L → F2} {u : Vertex L}
    (h : ¬ Touched ω N M u) (i : Fin 3) :
    (syndrome (E + N) + M) (fwd ω u i) = syndrome E (fwd ω u i) ∧
      (syndrome (E + N) + M) (bwd ω u i) = syndrome E (bwd ω u i) := by
  unfold Touched at h
  push Not at h
  obtain ⟨hM, hN⟩ := h
  have hM' : ∀ i, M (fwd ω u i) = 0 ∧ M (bwd ω u i) = 0 := fun i => by
    by_contra hc
    rw [not_and_or] at hc
    exact hM ((marked_iff ω M u).2 ⟨i, hc⟩)
  obtain ⟨h1, h2, h3, h4⟩ := add_one_two i
  have n1 : i + 1 ≠ i + 2 ∧ i ≠ i + 1 ∧ i ≠ i + 2 := by revert i; decide
  have hN0 : ∀ k, N (faceAt ω u k) = 0 := fun k => by simpa using hN ∅ k (by simp)
  have hN1 : ∀ j k, k ≠ j → N (faceAt ω (u - st ω j) k) = 0 := fun j k hjk => by
    simpa using hN {j} k (by simpa using hjk)
  have hN2 : ∀ i j k, i ≠ j → k ≠ i → k ≠ j → N (faceAt ω (u - st ω i - st ω j) k) = 0 :=
    fun i j k hij hi hj => by
      have := hN {i, j} k (by simp [hi, hj])
      rwa [sum_pair hij, ← sub_sub] at this
  simp only [syndrome_add, Pi.add_apply, (hM' i).1, (hM' i).2, add_zero]
  constructor
  · rw [syndrome_fwd ω N, hN0, hN0, hN1 _ _ n1.1, hN1 _ _ n1.1.symm]
    simp
  · rw [bwd_eq, syndrome_fwd ω N, hN1 _ _ n1.2.1.symm, hN1 _ _ n1.2.2.symm,
      hN2 _ _ _ n1.2.2 n1.2.1.symm n1.1, hN2 _ _ _ n1.2.1 n1.2.2.symm n1.1.symm]
    simp

/-! ### The excuses -/

/-- What the rule does at a vertex with an even record. -/
theorem flip_eq_one {ω : Fin 3 → Bool} {φ : (Cell L → F2) → Vertex L → Fin 3 → F2}
    (hφ : IsSweep ω φ) {E N M : Cell L → F2} {u : Vertex L} (h : ¬ Touched ω N M u) (k : Fin 3) :
    φ (syndrome (E + N) + M) u k = if (∀ i, syndrome E (bwd ω u i) = 0) ∧
      syndrome E (fwd ω u k) = 0 ∧ syndrome E (fwd ω u (k + 1)) = 1 ∧
        syndrome E (fwd ω u (k + 2)) = 1 then 1 else 0 := by
  have h1 := hφ (syndrome (E + N) + M) u (by
    simp only [(record_eq h _).1, (record_eq h _).2]
    exact sum_syndrome_eq_zero ω E u) k
  simpa only [(record_eq h _).1, (record_eq h _).2] using h1

/-- The errors after one round. -/
def next (ω : Fin 3 → Bool) (φ : (Cell L → F2) → Vertex L → Fin 3 → F2) (E N M : Cell L → F2) :
    Cell L → F2 :=
  fun c => E c + N c + φ (syndrome (E + N) + M) (owner ω c) c.2

/-- The syndrome after a round at a forward edge, away from faults. -/
theorem syndrome_next {ω : Fin 3 → Bool} {φ : (Cell L → F2) → Vertex L → Fin 3 → F2}
    {E N M : Cell L → F2} {w : Vertex L} (h : ¬ Touched ω N M w) (i : Fin 3) :
    let g := φ (syndrome (E + N) + M)
    syndrome (next ω φ E N M) (fwd ω w i) = syndrome E (fwd ω w i) + (g w (i + 1) +
        g (w - st ω (i + 2)) (i + 1) + (g w (i + 2) + g (w - st ω (i + 1)) (i + 2))) ∧
      syndrome (next ω φ E N M) (bwd ω w i) = syndrome E (bwd ω w i) + (g (w - st ω i) (i + 1) +
        g (w - st ω i - st ω (i + 2)) (i + 1) + (g (w - st ω i) (i + 2) +
          g (w - st ω i - st ω (i + 1)) (i + 2))) := by
  intro g
  have hn : next ω φ E N M = (E + N) + fun c => g (owner ω c) c.2 := rfl
  have h1 := record_eq (E := E) h i
  unfold Touched at h
  push Not at h
  have hM : M (fwd ω w i) = 0 ∧ M (bwd ω w i) = 0 := by
    by_contra hc
    rw [not_and_or] at hc
    exact h.1 ((marked_iff ω M w).2 ⟨i, hc⟩)
  simp only [Pi.add_apply, hM.1, hM.2, add_zero] at h1
  rw [hn, syndrome_add, Pi.add_apply, Pi.add_apply, h1.1, h1.2]
  constructor
  · rw [syndrome_fwd ω fun c => g (owner ω c) c.2]
    simp only [owner_faceAt]
    rfl
  · rw [bwd_eq, syndrome_fwd ω fun c => g (owner ω c) c.2]
    simp only [owner_faceAt]
    rfl

/-- **Excuses.** Let `w` have a syndrome after a round, and no fault near. For every direction `i`
there is a vertex `w - shift ω I`, `i ∉ I`, with a syndrome before the round, and there is one with
`I ≠ ∅`. -/
theorem exists_excuses {ω : Fin 3 → Bool} {φ : (Cell L → F2) → Vertex L → Fin 3 → F2}
    (hφ : IsSweep ω φ) {E N M : Cell L → F2} {w : Vertex L}
    (hw : Marked (syndrome (next ω φ E N M)) w) (hF : ¬ noisy ω N M w) :
    (∀ i, ∃ I : Finset (Fin 3), #I ≤ 2 ∧ i ∉ I ∧ Marked (syndrome E) (w - shift ω I)) ∧
      ∃ I : Finset (Fin 3), #I ≤ 2 ∧ I ≠ ∅ ∧ Marked (syndrome E) (w - shift ω I) := by
  have h01 : ∀ x : F2, x ≠ 0 ↔ x = 1 := by decide
  have hT : ∀ I : Finset (Fin 3), #I ≤ 2 → ¬ Touched ω N M (w - shift ω I) := fun I h1 h2 =>
    hF ⟨I, h1, h2⟩
  have hT0 : ¬ Touched ω N M w := by simpa [shift] using hT ∅ (by simp)
  have hT1 : ∀ j, ¬ Touched ω N M (w - st ω j) := fun j => by
    simpa [shift] using hT {j} (by simp)
  have hT2 : ∀ i j, i ≠ j → ¬ Touched ω N M (w - st ω i - st ω j) := fun i j hij => by
    simpa [shift, sum_pair hij, sub_sub] using hT {i, j} (card_le_two)
  have hsh1 : ∀ j, w - shift ω {j} = w - st ω j := fun j => by simp [shift]
  have hsh0 : w - shift ω ∅ = w := by simp [shift]
  set g := φ (syndrome (E + N) + M) with hg
  have hgu : ∀ {u : Vertex L}, ¬ Touched ω N M u → ∀ k, g u k ≠ 0 →
      syndrome E (fwd ω u (k + 1)) ≠ 0 ∧ syndrome E (fwd ω u (k + 2)) ≠ 0 := fun hu k hk => by
    rw [hg, flip_eq_one hφ hu] at hk
    split_ifs at hk with hc
    · rw [hc.2.2.1, hc.2.2.2]
      exact ⟨one_ne_zero, one_ne_zero⟩
    · exact absurd rfl hk
  -- the last corner of a flipped face
  by_cases c1 : ∃ k, g (w - st ω (k + 1) - st ω (k + 2)) k ≠ 0
  · obtain ⟨k, hk⟩ := c1
    have hk3 : k + 1 ≠ k + 2 := by clear hk; revert k; decide
    obtain ⟨m1, m2⟩ := hgu (hT2 _ _ hk3) k hk
    have e1 := (marked_of_fwd m1).2
    have e2 := (marked_of_fwd m2).2
    rw [sub_right_comm, sub_add_cancel, ← hsh1] at e1
    rw [sub_add_cancel, ← hsh1] at e2
    refine ⟨fun i => ?_, {k + 1}, by simp, by simp, e2⟩
    by_cases hi : i = k + 1
    · exact ⟨{k + 2}, by simp, by simp [hi], e1⟩
    · exact ⟨{k + 1}, by simp, by simp [hi], e2⟩
  -- another corner
  by_cases c2 : ∃ k, g (w - st ω (k + 1)) k ≠ 0 ∨ g (w - st ω (k + 2)) k ≠ 0
  · have : ∃ j, Marked (syndrome E) (w - st ω j) ∧ Marked (syndrome E) w := by
      obtain ⟨k, hk | hk⟩ := c2
      · have := marked_of_fwd (hgu (hT1 _) k hk).1
        rw [sub_add_cancel] at this
        exact ⟨_, this⟩
      · have := marked_of_fwd (hgu (hT1 _) k hk).2
        rw [sub_add_cancel] at this
        exact ⟨_, this⟩
    obtain ⟨j, m1, m2⟩ := this
    exact ⟨fun i => ⟨∅, by simp, by simp, by rwa [hsh0]⟩, {j}, by simp, by simp, hsh1 j ▸ m1⟩
  -- only the own face can be flipped
  push Not at c1 c2
  by_cases c3 : ∃ i, syndrome E (bwd ω w i) ≠ 0
  · obtain ⟨i, hi⟩ := c3
    have m2 : Marked (syndrome E) w := (marked_iff ω _ w).2 ⟨i, .inr hi⟩
    rw [bwd_eq] at hi
    exact ⟨fun i => ⟨∅, by simp, by simp, by rwa [hsh0]⟩, {i}, by simp, by simp,
      hsh1 i ▸ (marked_of_fwd hi).1⟩
  · push Not at c3
    exfalso
    have hown : ∀ k, g w k = if (∀ i, syndrome E (bwd ω w i) = 0) ∧ syndrome E (fwd ω w k) = 0 ∧
        syndrome E (fwd ω w (k + 1)) = 1 ∧ syndrome E (fwd ω w (k + 2)) = 1 then 1 else 0 :=
      flip_eq_one hφ hT0
    have hclosed := sum_syndrome_eq_zero ω E w
    simp only [c3, add_zero, implies_true, true_and] at hclosed hown
    rw [Fin.sum_univ_three] at hclosed
    obtain ⟨i, hi⟩ := (marked_iff ω _ w).1 hw
    have hs := syndrome_next (φ := φ) (E := E) hT0 i
    obtain ⟨h1, h2, h3, h4⟩ := add_one_two i
    have a1 := (c2 (i + 1)).1
    have a2 := (c2 (i + 2)).2
    have a3 := (c2 (i + 1)).2
    have a4 := (c2 (i + 2)).1
    have a5 := c1 (i + 1)
    have a6 := c1 (i + 2)
    simp only [h1, h2, h3, h4] at a1 a2 a3 a4 a5 a6
    simp only [← hg] at hs
    rw [a1, a2, a3, a4, sub_right_comm, a5, a6, c3 i] at hs
    rw [hs.1, hs.2, hown, hown] at hi
    simp only [h1, h2, h3, h4, add_zero, ne_eq, not_true_eq_false, or_false] at hi
    have key : ∀ f : Fin 3 → F2, f 0 + f 1 + f 2 = 0 → ∀ i, f i + ((if f (i + 1) = 0 ∧
        f (i + 2) = 1 ∧ f i = 1 then 1 else 0) + if f (i + 2) = 0 ∧ f i = 1 ∧ f (i + 1) = 1
          then 1 else 0) = 0 := by decide
    exact hi (key (fun i => syndrome E (fwd ω w i)) hclosed i)

end SweepRule
