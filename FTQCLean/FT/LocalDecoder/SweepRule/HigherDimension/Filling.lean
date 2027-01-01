/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.HigherDimension.Model
import FTQCLean.FT.LocalDecoder.SweepRule.Filling

/-!
# Chains in a box of the torus, in dimension `d`

`exists_filling`: a chain of cells of any dimension `k ≥ 1` without boundary that lies in a box is
the boundary of a chain of dimension `k + 1` in the same box.

*Proof.* The sums along a direction `a` move the chain into a plane that is perpendicular to `a`
(`exists_push`). Then no cell has the direction `a`. This is done for all directions.
-/

open Finset

namespace SweepRule.Dim

variable {d L : ℕ}

/-- The corner of the cell lies in the box with the lower corner `m` and the side `b`: the
coordinates relative to `m` are between `1` and `b`. -/
def InBox (m : Vertex d L) (b : ℕ) (v : Vertex d L) : Prop :=
  ∀ i, 1 ≤ (v i - m i).val ∧ (v i - m i).val ≤ b

/-- The chain lies in the box. -/
def Within (m : Vertex d L) (b : ℕ) (E : Cell d L → F2) : Prop := ∀ c, E c ≠ 0 → InBox m b c.1

theorem Within.eq_zero {m : Vertex d L} {b : ℕ} {E : Cell d L → F2} (h : Within m b E)
    {c : Cell d L} {i : Fin d} (hc : c.1 i = m i) : E c = 0 := by
  by_contra h0
  have := (h c h0 i).1
  rw [hc, sub_self, ZMod.val_zero] at this
  omega

theorem sub_e_apply (v : Vertex d L) (i j : Fin d) :
    (v - e i : Vertex d L) j = if j = i then v j - 1 else v j := by
  by_cases h : j = i
  · subst h; simp [e]
  · simp [e, h]

theorem update_sub_e (v : Vertex d L) (a : Fin d) (x : ZMod L) :
    Function.update v a x - e a = Function.update v a (x - 1) := by
  funext i
  rw [sub_e_apply]
  by_cases hi : i = a
  · rw [hi]; simp
  · simp [hi]

variable [NeZero L]

/-- The sums in the direction `a`. A cell of the result has the direction `a`. -/
def raise (m : Vertex d L) (E : Cell d L → F2) (a : Fin d) (c : Cell d L) : F2 :=
  if a ∈ c.2 then
    above (m a) (fun u => E (Function.update c.1 a u, c.2.erase a)) (c.1 a) else 0

theorem raise_spec (hL : 2 ≤ L) {m : Vertex d L} {b : ℕ} {E : Cell d L → F2} (hE : Within m b E)
    {a : Fin d} (v : Vertex d L) {S : Finset (Fin d)} (ha : a ∉ S) :
    E (v, S) + boundary (raise m E a) (v, S) =
      if v a = m a + 1 then ∑ u, E (Function.update v a u, S) else 0 := by
  have h := above_spec hL (m := m a) (f := fun u => E (Function.update v a u, S))
    (hE.eq_zero (i := a) (by simp)) (v a)
  simp only [Function.update_eq_self] at h
  have h1 : ∀ u, Function.update (v - e a) a u = Function.update v a u := fun u => by
    funext i
    by_cases hi : i = a
    · rw [hi]; simp
    · simp [hi, e]
  have h2 : (v - e a : Vertex d L) a = v a - 1 := by simp [e]
  have h3 : boundary (raise m E a) (v, S) =
      raise m E a (v, insert a S) + raise m E a (v - e a, insert a S) := by
    refine sum_eq_single_of_mem a (mem_compl.2 ha) fun i _ hia => ?_
    have h4 : a ∉ insert i S := by simp [ha, Ne.symm hia]
    simp only [raise, ite_eq_right h4, add_zero]
  rw [← h, h3, raise, raise, ite_eq_left (mem_insert_self a S), ite_eq_left (mem_insert_self a S)]
  simp only [erase_insert ha, h1, h2]
  ring

theorem raise_within {m : Vertex d L} {b : ℕ} {E : Cell d L → F2} (hE : Within m b E)
    (a : Fin d) : Within m b (raise m E a) := by
  rintro ⟨v, S⟩ h
  unfold raise above at h
  split_ifs at h with hS hv
  · exact absurd rfl h
  · obtain ⟨u, hu, hu'⟩ := exists_ne_zero_of_sum_ne_zero h
    have h1 := hE _ hu'
    intro i
    by_cases hi : i = a
    · subst hi
      have h2 := (h1 i).2
      simp only [Function.update_self] at h2
      have h3 := (mem_filter.1 hu).2
      exact ⟨Nat.one_le_iff_ne_zero.2 ((ZMod.val_ne_zero _).2 (sub_ne_zero.2 hv)), by
        change (v i - m i).val ≤ b; exact h3.le.trans h2⟩
    · simpa [hi] using h1 i
  · exact absurd rfl h

/-- **The chain can be moved into a plane.** After adding the boundary of a chain in the box no
cell has the direction `a`. Directions that no cell has are not created. -/
theorem exists_push (hL : 2 ≤ L) {m : Vertex d L} {b : ℕ} {E : Cell d L → F2} (hE : Within m b E)
    (hc : boundary E = 0) (a : Fin d) : ∃ D : Cell d L → F2, Within m b D ∧
      Within m b (E + boundary D) ∧ (∀ v S, a ∈ S → (E + boundary D) (v, S) = 0) ∧
        (∀ j, (∀ v S, j ∈ S → E (v, S) = 0) → ∀ v S, j ∈ S → (E + boundary D) (v, S) = 0) ∧
          ∀ k, IsChain k E → IsChain (k + 1) D := by
  set D := raise m E a with hD
  have hj : ∀ v S, a ∉ S → (E + boundary D) (v, S) =
      if v a = m a + 1 then ∑ u, E (Function.update v a u, S) else 0 := fun v S hS =>
    raise_spec hL hE v hS
  have hcl : boundary (E + boundary D) = 0 := by
    rw [boundary_add, hc, boundary_boundary, add_zero]
  have hsa : ∀ v S, a ∈ S → (E + boundary D) (v, S) = 0 := by
    intro v S hS
    let g : ZMod L → F2 := fun x => (E + boundary D) (Function.update v a x, S)
    have hg : ∀ x, g x = 0 := by
      refine line_zero (m := m a) ?_ fun x hx => ?_
      · have hr : ∀ (w : Vertex d L) (S' : Finset (Fin d)), w a = m a → D (w, S') = 0 :=
          fun w S' hw => by
            rw [hD, raise]
            split_ifs
            · rw [above, ite_eq_left hw]
            · rfl
        have h1 : boundary D (Function.update v a (m a), S) = 0 := by
          refine sum_eq_zero fun i hi => ?_
          have hia : a ≠ i := fun h => (mem_compl.1 hi) (h ▸ hS)
          rw [hr _ _ (by simp), hr _ _ (by simp [e, hia]), add_zero]
        change E _ + boundary D _ = 0
        rw [h1, hE.eq_zero (i := a) (by simp), add_zero]
      · have h5 := congrFun hcl (Function.update v a x, S.erase a)
        have h6 : boundary (E + boundary D) (Function.update v a x, S.erase a) =
            (E + boundary D) (Function.update v a x, S) +
              (E + boundary D) (Function.update v a x - e a, S) := by
          refine (sum_eq_single_of_mem a (by simp) fun i hi hia => ?_).trans ?_
          · have h7 : a ∉ insert i (S.erase a) := by simp [Ne.symm hia]
            rw [hj _ _ h7, hj _ _ h7, ite_eq_right (by simpa using hx),
              ite_eq_right (by simpa [e, Ne.symm hia] using hx), add_zero]
          · simp only [insert_erase hS]
        rw [h6, update_sub_e] at h5
        exact CharTwo.add_eq_zero.1 h5
    simpa [g] using hg (v a)
  refine ⟨D, raise_within hE a, fun c hcs => ?_, hsa, fun j h0 v S hS => ?_, fun k hk c hcD => ?_⟩
  · obtain ⟨v, S⟩ := c
    have haS : a ∉ S := fun h => hcs (hsa v S h)
    rw [hj v S haS] at hcs
    split_ifs at hcs with hv
    · obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero hcs
      have h5 := hE _ hu
      intro i
      by_cases hi : i = a
      · subst hi
        have : Fact (1 < L) := ⟨hL⟩
        have h6 : (v i - m i).val = 1 := by rw [hv, add_sub_cancel_left, ZMod.val_one]
        exact ⟨h6.ge, h6.le.trans ((h5 i).1.trans (h5 i).2)⟩
      · simpa [hi] using h5 i
    · exact absurd rfl hcs
  · by_cases haS : a ∈ S
    · exact hsa v S haS
    · rw [hj v S haS]
      simp [h0 _ S hS]
  · simp only [hD, raise, above] at hcD
    split_ifs at hcD with h1 h2
    · exact absurd rfl hcD
    · obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero hcD
      have := hk _ hu
      rw [← card_erase_add_one h1, this]
    · exact absurd rfl hcD

/-- **A chain without boundary in a box is the boundary of a chain in the box.** -/
theorem exists_filling (hL : 2 ≤ L) {m : Vertex d L} {b k : ℕ} {E : Cell d L → F2}
    (hE : Within m b E) (hk : IsChain (k + 1) E) (hc : boundary E = 0) :
    ∃ D : Cell d L → F2, Within m b D ∧ IsChain (k + 2) D ∧ boundary D = E := by
  -- remove the directions one after the other
  have key : ∀ I : Finset (Fin d), ∃ D : Cell d L → F2, Within m b D ∧ IsChain (k + 2) D ∧
      Within m b (E + boundary D) ∧ ∀ i ∈ I, ∀ v S, i ∈ S → (E + boundary D) (v, S) = 0 := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      refine ⟨0, fun _ h => absurd rfl h, fun _ h => absurd rfl h, ?_, by simp⟩
      rwa [boundary_zero, add_zero]
    | insert a I ha ih =>
      obtain ⟨D, h1, h2, h3, h4⟩ := ih
      have hcl : boundary (E + boundary D) = 0 := by
        rw [boundary_add, hc, boundary_boundary, add_zero]
      obtain ⟨D', e1, e2, e3, e4, e5⟩ := exists_push hL h3 hcl a
      have hsum : E + boundary (D + D') = E + boundary D + boundary D' := by
        rw [boundary_add, add_assoc]
      refine ⟨D + D', fun c hcD => ?_, h2.add (e5 (k + 1) (hk.add h2.boundary)), hsum ▸ e2,
        fun i hi v S hS => ?_⟩
      · by_cases h : D c = 0
        · exact e1 c fun h' => hcD (by rw [Pi.add_apply, h, h', add_zero])
        · exact h1 c h
      · rw [hsum]
        rcases mem_insert.1 hi with rfl | hi
        exacts [e3 v S hS, e4 i (h4 i hi) v S hS]
  obtain ⟨D, h1, h2, -, h4⟩ := key univ
  refine ⟨D, h1, h2, ?_⟩
  funext ⟨v, S⟩
  refine (CharTwo.add_eq_zero.1 ?_).symm
  by_contra hne
  have h5 : #S = k + 1 := (hk.add h2.boundary) (v, S) hne
  obtain ⟨i, hi⟩ := card_pos.1 (show 0 < #S by omega)
  exact hne (h4 i (mem_univ i) v S hi)

end SweepRule.Dim
