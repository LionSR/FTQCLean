/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SweepRule.Excuses
import Mathlib.Tactic.Ring

/-!
# Chains in a box of the torus

A closed set of edges in a box is the syndrome of a set of faces in the box, and a set of faces in a
box without a syndrome is the boundary of a set of cubes. The box is given by its lower corner `m`
and its side `b`: the coordinates `ρ` relative to `m` are between `1` and `b`.

* `exists_filling`, `exists_cubes`.
-/

open Finset

namespace SweepRule

variable {L : ℕ}

theorem F2.add_self (x : F2) : x + x = 0 := by revert x; decide

theorem F2.eq_of_add (x y : F2) (h : x + y = 0) : x = y := by revert x y; decide

/-! ### Sums along a line -/

/-- The sum of the values above `a`, on a cyclic line that is cut at `m`. -/
def above [NeZero L] (m : ZMod L) (f : ZMod L → F2) (a : ZMod L) : F2 :=
  if a = m then 0 else ∑ u with (a - m).val < (u - m).val, f u

variable [NeZero L]

theorem val_sub_one' {a m : ZMod L} (h : a ≠ m) : (a - 1 - m).val + 1 = (a - m).val := by
  have h0 : a - m ≠ 0 := sub_ne_zero.2 h
  have hL : 1 < L := by
    have h1 := ZMod.val_lt (a - m)
    have h2 := ZMod.val_ne_zero (a - m) |>.2 h0
    omega
  have : Fact (1 < L) := ⟨hL⟩
  have h2 : (a - m).val ≠ 0 := (ZMod.val_ne_zero _).2 h0
  have h1 : (1 : ZMod L).val ≤ (a - m).val := by rw [ZMod.val_one]; omega
  rw [show a - 1 - m = a - m - 1 by ring, ZMod.val_sub h1, ZMod.val_one]
  omega

/-- **The sums above a point move a chain to the point `m + 1`.** -/
theorem above_spec (hL : 2 ≤ L) {m : ZMod L} {f : ZMod L → F2} (hf : f m = 0) (a : ZMod L) :
    f a + above m f a + above m f (a - 1) = if a = m + 1 then ∑ u, f u else 0 := by
  have : Fact (1 < L) := ⟨hL⟩
  by_cases ha : a = m
  · have h1 : ¬ a = m + 1 := by rw [ha]; simp
    have h2 : above m f (a - 1) = 0 := by
      have h3 : a - 1 ≠ m := by rw [ha]; simp
      rw [above, ite_eq_right h3]
      refine sum_eq_zero fun u hu => absurd (mem_filter.1 hu).2 (not_lt.2 ?_)
      have h4 : (a - 1 - m).val = L - 1 := by
        rw [ha, show m - 1 - m = -(1 : ZMod L) by ring, ZMod.neg_val, ite_eq_right one_ne_zero,
          ZMod.val_one]
      have := ZMod.val_lt (u - m)
      omega
    rw [ite_eq_right h1, h2, ha, hf, above, ite_eq_left rfl]
    rfl
  · have h1 := val_sub_one' ha
    by_cases hb : a = m + 1
    · have h2 : above m f (a - 1) = 0 := by rw [above, ite_eq_left (by rw [hb]; ring)]
      rw [ite_eq_left hb, h2, add_zero, above, ite_eq_right ha]
      have h3 : (a - m).val = 1 := by rw [hb, add_sub_cancel_left, ZMod.val_one]
      have h4 : (univ : Finset (ZMod L)) =
          insert m (insert a (univ.filter fun u => (a - m).val < (u - m).val)) := by
        ext u
        simp only [mem_univ, mem_insert, mem_filter, true_and, true_iff]
        by_contra! h
        have h5 : (u - m).val ≠ 0 := (ZMod.val_ne_zero _).2 (sub_ne_zero.2 h.1)
        have h6 : (u - m).val = (a - m).val := by omega
        exact h.2.1 (sub_left_injective (ZMod.val_injective L h6))
      refine Eq.symm ((congrArg (fun A => ∑ u ∈ A, f u) h4).trans ?_)
      rw [sum_insert (by simp [Ne.symm ha]), sum_insert (by simp), hf, zero_add]
    · have h3 : a - 1 ≠ m := fun h => hb (by rw [← h]; ring)
      rw [ite_eq_right hb, above, above, ite_eq_right ha, ite_eq_right h3]
      have h4 : (univ.filter fun u => (a - 1 - m).val < (u - m).val) =
          insert a (univ.filter fun u => (a - m).val < (u - m).val) := by
        ext u
        simp only [mem_insert, mem_filter, mem_univ, true_and]
        constructor
        · intro h
          by_cases h5 : (u - m).val = (a - m).val
          · exact .inl (sub_left_injective (ZMod.val_injective L h5))
          · exact .inr (by omega)
        · rintro (rfl | h) <;> omega
      rw [h4, sum_insert (by simp)]
      exact F2.add_self _

/-! ### Chains in a box -/

/-- The cell lies in the box with the lower corner `m` and the side `b`. -/
def InBox (m : Vertex L) (b : ℕ) (c : Cell L) : Prop :=
  ∀ i, 1 ≤ (c.1 i - m i).val ∧ (c.1 i - m i).val ≤ b

/-- The chain lies in the box. -/
def Within (m : Vertex L) (b : ℕ) (E : Cell L → F2) : Prop := ∀ c, E c ≠ 0 → InBox m b c

/-- No end points. -/
def Closed (s : Cell L → F2) : Prop := ∀ v, ∑ i, (s (v, i) + s (v - e i, i)) = 0

/-- The sum above a vertex in the direction `a`, of the cells with the direction `j`. -/
def raise (m : Vertex L) (s : Cell L → F2) (a j : Fin 3) (v : Vertex L) : F2 :=
  above (m a) (fun u => s (Function.update v a u, j)) (v a)

omit [NeZero L] in
theorem Within.eq_zero {m : Vertex L} {b : ℕ} {E : Cell L → F2} (h : Within m b E) {c : Cell L}
    {i : Fin 3} (hc : c.1 i = m i) : E c = 0 := by
  by_contra h0
  have := (h c h0 i).1
  rw [hc, sub_self, ZMod.val_zero] at this
  omega

theorem raise_spec (hL : 2 ≤ L) {m : Vertex L} {b : ℕ} {s : Cell L → F2} (hs : Within m b s)
    (a j : Fin 3) (v : Vertex L) : s (v, j) + raise m s a j v + raise m s a j (v - e a) =
      if v a = m a + 1 then ∑ u, s (Function.update v a u, j) else 0 := by
  have h := above_spec hL (m := m a) (f := fun u => s (Function.update v a u, j))
    (hs.eq_zero (i := a) (by simp)) (v a)
  simp only [Function.update_eq_self] at h
  have h1 : ∀ u, Function.update (v - e a) a u = Function.update v a u := fun u => by
    funext i
    by_cases hi : i = a
    · rw [hi]; simp
    · simp [hi, e]
  have h2 : (v - e a : Vertex L) a = v a - 1 := by simp [e]
  rw [← h, raise, raise, h2]
  simp only [h1]

theorem raise_within {m : Vertex L} {b : ℕ} {s : Cell L → F2} (hs : Within m b s) {a j k : Fin 3}
    {v : Vertex L} (h : raise m s a j v ≠ 0) : InBox m b (v, k) := by
  unfold raise above at h
  split_ifs at h with hv
  · exact absurd rfl h
  obtain ⟨u, hu, hu'⟩ := exists_ne_zero_of_sum_ne_zero h
  have h1 := hs _ hu'
  intro i
  by_cases hi : i = a
  · subst hi
    have h2 := (h1 i).2
    simp only [Function.update_self] at h2
    have h3 := (mem_filter.1 hu).2
    exact ⟨Nat.one_le_iff_ne_zero.2 ((ZMod.val_ne_zero _).2 (sub_ne_zero.2 hv)), by
      change (v i - m i).val ≤ b; omega⟩
  · simpa [hi] using h1 i

/-- A function on a line that is constant except at `m + 1` and vanishes at `m` is `0`. -/
theorem line_zero {m : ZMod L} {g : ZMod L → F2} (h0 : g m = 0)
    (h : ∀ x, x ≠ m + 1 → g x = g (x - 1)) (x : ZMod L) : g x = 0 := by
  have key : ∀ n : ℕ, g (m - n) = 0 := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have h1 : m - ((n + 1 : ℕ) : ZMod L) = m - n - 1 := by push_cast; ring
      rw [h1]
      by_cases h2 : m - (n : ZMod L) = m + 1
      · rw [h2, add_sub_cancel_right, h0]
      · rw [← h _ h2, ih]
  have h1 := key (m - x).val
  rwa [ZMod.natCast_zmod_val, sub_sub_cancel] at h1

omit [NeZero L] in
theorem closed_syndrome (D : Cell L → F2) : Closed (syndrome D) := fun v => by
  have := sum_syndrome_eq_zero (fun _ => true) D v
  simpa [fwd, bwd] using this

omit [NeZero L] in
theorem Closed.add {s s' : Cell L → F2} (h : Closed s) (h' : Closed s') : Closed (s + s') :=
  fun v => by
    have := congrArg₂ (· + ·) (h v) (h' v)
    simp only [← sum_add_distrib, add_zero] at this
    rw [← this]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    ring

omit [NeZero L] in
theorem sub_e_apply (v : Vertex L) (i j : Fin 3) :
    (v - e i : Vertex L) j = if j = i then v j - 1 else v j := by
  by_cases h : j = i
  · subst h; simp [e]
  · simp [e, h]

/-- **The chain can be moved into a plane.** After adding the syndrome of faces in the box there is
no edge in the direction `a`. Directions without edges stay without edges. -/
theorem exists_push (hL : 2 ≤ L) {m : Vertex L} {b : ℕ} {s : Cell L → F2} (hs : Within m b s)
    (hc : Closed s) (a : Fin 3) : ∃ D : Cell L → F2, Within m b D ∧
      Within m b (s + syndrome D) ∧ (∀ v, (s + syndrome D) (v, a) = 0) ∧
        ∀ j, (∀ v, s (v, j) = 0) → ∀ v, (s + syndrome D) (v, j) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := add_one_two a
  have n1 : a + 1 ≠ a ∧ a + 2 ≠ a ∧ a + 2 ≠ a + 1 := by revert a; decide
  let D : Cell L → F2 := fun c => if c.2 = a + 1 then raise m s a (a + 2) c.1 else
    if c.2 = a + 2 then raise m s a (a + 1) c.1 else 0
  have d0 : ∀ v, D (v, a) = 0 := fun v => by simp [D, n1.1.symm, n1.2.1.symm]
  have d1 : ∀ v, D (v, a + 1) = raise m s a (a + 2) v := fun v => by simp [D]
  have d2 : ∀ v, D (v, a + 2) = raise m s a (a + 1) v := fun v => by simp [D, n1.2.2]
  have hj : ∀ j, j ≠ a → ∀ v, (s + syndrome D) (v, j) =
      if v a = m a + 1 then ∑ u, s (Function.update v a u, j) else 0 := by
    intro j hja v
    rw [← raise_spec hL hs a j v, Pi.add_apply, add_assoc]
    congr 1
    have : j = a + 1 ∨ j = a + 2 := by clear * - hja; revert j a; decide
    rcases this with rfl | rfl <;> simp only [syndrome, h1, h2, h3, h4, d0, d1, d2] <;> ring
  have hsa : ∀ v, (s + syndrome D) (v, a) = 0 := by
    intro v
    let g : ZMod L → F2 := fun x => (s + syndrome D) (Function.update v a x, a)
    have hg : ∀ x, g x = 0 := by
      refine line_zero (m := m a) ?_ fun x hx => ?_
      · have hr : ∀ (j : Fin 3) (w : Vertex L), w a = m a → raise m s a j w = 0 := fun j w hw => by
          rw [raise, above, ite_eq_left hw]
        simp only [g, Pi.add_apply, syndrome, d1, d2]
        rw [hs.eq_zero (i := a) (by simp), hr, hr, hr, hr]
        · rfl
        all_goals simp [e, n1.1.symm, n1.2.1.symm]
      · have h5 := (hc.add (closed_syndrome D)) (Function.update v a x)
        have h6 : ∀ j ≠ a, (s + syndrome D) (Function.update v a x, j) +
            (s + syndrome D) (Function.update v a x - e j, j) = 0 := fun j hja => by
          rw [hj j hja, hj j hja, ite_eq_right (by simpa using hx),
            ite_eq_right (by simpa [e, hja.symm] using hx)]
          rfl
        rw [sum_eq_single_of_mem a (mem_univ _) fun j _ hja => h6 j hja] at h5
        have h7 : Function.update v a x - e a = Function.update v a (x - 1) := by
          funext i
          rw [sub_e_apply]
          by_cases hi : i = a
          · rw [hi]; simp
          · simp [hi]
        rw [h7] at h5
        exact F2.eq_of_add _ _ h5
    simpa [g] using hg (v a)
  refine ⟨D, fun c hcD => ?_, fun c hcs => ?_, hsa, fun j h0 v => ?_⟩
  · simp only [D] at hcD
    split_ifs at hcD
    exacts [raise_within hs hcD, raise_within hs hcD, absurd rfl hcD]
  · obtain ⟨v, j⟩ := c
    have hja : j ≠ a := fun h => hcs (by rw [h]; exact hsa v)
    rw [hj j hja] at hcs
    split_ifs at hcs with hv
    · obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero hcs
      have h5 := hs _ hu
      intro i
      by_cases hi : i = a
      · subst hi
        have : Fact (1 < L) := ⟨hL⟩
        have h6 : (v i - m i).val = 1 := by rw [hv, add_sub_cancel_left, ZMod.val_one]
        exact ⟨h6.ge, h6.le.trans ((h5 i).1.trans (h5 i).2)⟩
      · simpa [hi] using h5 i
    · exact absurd rfl hcs
  · by_cases hja : j = a
    · rw [hja]; exact hsa v
    · rw [hj j hja]
      simp [h0]

/-- **A closed set of edges in a box is the syndrome of faces in the box.** -/
theorem exists_filling (hL : 2 ≤ L) {m : Vertex L} {b : ℕ} {s : Cell L → F2} (hs : Within m b s)
    (hc : Closed s) : ∃ D : Cell L → F2, Within m b D ∧ syndrome D = s := by
  obtain ⟨D, h1, h2, h3, h4⟩ := exists_push hL hs hc 0
  obtain ⟨D', h1', h2', h3', h4'⟩ := exists_push hL h2 (hc.add (closed_syndrome D)) 1
  have h0 := h4' 0 h3
  have hcl := (hc.add (closed_syndrome D)).add (closed_syndrome D')
  set s' := s + syndrome D + syndrome D' with hs'
  have h5 : ∀ v, s' (v, 2) = 0 := by
    intro v
    have hg : ∀ x, s' (Function.update v 2 x, 2) = 0 := by
      refine line_zero (m := m 2) (h2'.eq_zero (i := 2) (by simp)) fun x _ => ?_
      have h6 := hcl (Function.update v 2 x)
      rw [Fin.sum_univ_three, h0, h0, h3', h3'] at h6
      have h7 : Function.update v 2 x - e 2 = Function.update v 2 (x - 1) := by
        funext i
        rw [sub_e_apply]
        by_cases hi : i = 2
        · rw [hi]; simp
        · simp [hi]
      rw [h7] at h6
      exact F2.eq_of_add _ _ (by simpa using h6)
    simpa using hg (v 2)
  refine ⟨D + D', fun c hcD => ?_, ?_⟩
  · by_cases h : D c = 0
    · exact h1' c fun h' => hcD (by rw [Pi.add_apply, h, h', add_zero])
    · exact h1 c h
  · rw [syndrome_add]
    funext ⟨v, j⟩
    have h6 : s' (v, j) = 0 := by
      fin_cases j
      exacts [h0 v, h3' v, h5 v]
    refine (F2.eq_of_add _ _ ?_).symm
    rw [← h6, hs']
    simp only [Pi.add_apply]
    ring

omit [NeZero L] in
/-- Boundaries of cubes have no syndrome. -/
theorem syndrome_cubeBoundary (C : Vertex L → F2) : syndrome (cubeBoundary C) = 0 := by
  funext ⟨v, i⟩
  simp only [syndrome, cubeBoundary, Pi.zero_apply]
  rw [sub_right_comm v (e (i + 1)) (e (i + 2))]
  generalize C v = x1
  generalize C (v - e (i + 1)) = x2
  generalize C (v - e (i + 2)) = x3
  generalize C (v - e (i + 2) - e (i + 1)) = x4
  revert x1 x2 x3 x4
  decide

/-- **A set of faces in a box without a syndrome is the boundary of cubes.** -/
theorem exists_cubes (hL : 2 ≤ L) {m : Vertex L} {b : ℕ} {E : Cell L → F2} (hE : Within m b E)
    (h0 : syndrome E = 0) : ∃ C : Vertex L → F2, E = cubeBoundary C := by
  have hupd : ∀ (v : Vertex L) (a : Fin 3) (x : ZMod L),
      Function.update v a x - e a = Function.update v a (x - 1) := fun v a x => by
    funext i
    rw [sub_e_apply]
    by_cases hi : i = a
    · rw [hi]; simp
    · simp [hi]
  -- the sums along lines in the direction `0` vanish
  let Λ : Vertex L → F2 := fun v => ∑ u, E (Function.update v 0 u, 0)
  have hΛ : ∀ v, Λ v = 0 := by
    intro v
    have hg : ∀ x, Λ (Function.update v 1 x) = 0 := by
      refine line_zero (m := m 1) ?_ fun x _ => ?_
      · exact sum_eq_zero fun u _ => hE.eq_zero (i := 1) (by simp)
      · have h1 : ∑ u, syndrome E (Function.update (Function.update v 1 x) 0 u, 2) = 0 := by
          rw [h0]; simp
        have h2 : ∀ u, Function.update (Function.update v 1 x) 0 u - e 1 =
            Function.update (Function.update v 1 (x - 1)) 0 u := fun u => by
          rw [Function.update_comm (by decide), hupd, Function.update_comm (by decide)]
        simp only [syndrome, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
          h2, hupd] at h1
        rw [sum_add_distrib, sum_add_distrib, sum_add_distrib] at h1
        have h3 : ∑ u, E (Function.update (Function.update v 1 x) 0 (u - 1), 1) =
            ∑ u, E (Function.update (Function.update v 1 x) 0 u, 1) :=
          Equiv.sum_comp (Equiv.subRight (1 : ZMod L))
            fun u => E (Function.update (Function.update v 1 x) 0 u, 1)
        rw [h3, add_assoc, F2.add_self, add_zero] at h1
        exact F2.eq_of_add _ _ h1
    simpa using hg (v 1)
  let C : Vertex L → F2 := raise m E 0 0
  have hC0 : ∀ v : Vertex L, v 0 = m 0 → C v = 0 := fun v hv => by
    simp only [C, raise, above, hv, ite_true]
  set E' := E + cubeBoundary C with hE'
  have e0 : ∀ v, E' (v, 0) = 0 := fun v => by
    have := raise_spec hL hE 0 0 v
    rw [show (∑ u, E (Function.update v 0 u, 0)) = 0 from hΛ v, ite_self, add_assoc] at this
    exact this
  have hsyn : ∀ c, syndrome E' c = 0 := fun c => by
    rw [hE', syndrome_add, h0, syndrome_cubeBoundary]; rfl
  -- the other two kinds of faces
  have key : ∀ j : Fin 3, j ≠ 0 → (∀ v, E' (v, j) = E' (v - e 0, j)) → ∀ v, E' (v, j) = 0 := by
    intro j hj h v
    have hg : ∀ x, E' (Function.update v 0 x, j) = 0 := by
      refine line_zero (m := m 0) ?_ fun x _ => ?_
      · rw [hE', Pi.add_apply, hE.eq_zero (i := 0) (by simp), cubeBoundary, hC0 _ (by simp),
          hC0 _ (by simp [e, hj.symm])]
        rfl
      · rw [h, hupd]
    simpa using hg (v 0)
  have e1 := key 1 (by decide) fun v => by
    have := hsyn (v, 2)
    simp only [syndrome, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
      e0, zero_add] at this
    exact F2.eq_of_add _ _ this
  have e2 := key 2 (by decide) fun v => by
    have := hsyn (v, 1)
    simp only [syndrome, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      e0, add_zero] at this
    exact F2.eq_of_add _ _ this
  refine ⟨C, funext fun ⟨v, j⟩ => F2.eq_of_add _ _ ?_⟩
  change E' (v, j) = 0
  fin_cases j
  exacts [e0 v, e1 v, e2 v]

end SweepRule
