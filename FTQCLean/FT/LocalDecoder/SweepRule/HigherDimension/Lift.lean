/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.HigherDimension.Excuses
import FTQCLean.FT.LocalDecoder.SweepRule.Paths
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Option

/-!
# A large connected syndrome has many noise points, in dimension `d`

The syndrome is lifted periodically to `ℤ^d`. The `d + 1` functions `x i` and `-∑ x i` have the sum
`0`, and with the excuses of `exists_excuses` the process satisfies the conditions of
`System.reg_cluster`.

* `exists_walk_of_path`: if two vertices are connected by a path of vertices with a syndrome before
  or after the round `t`, and their coordinates `i` differ by `D`, there is a closed walk in
  space-time that visits `n ≥ 1` different noise points, with
  `length + 2 (d + 1) D ≤ (2 + 4 d (d + 1)) (n - 1)`.
-/

open Finset

namespace SweepRule.Dim

variable {d L : ℕ}

/-- The projection of the infinite lattice to the torus. -/
def proj (L : ℕ) (x : Fin d → ℤ) : Vertex d L := fun i => (x i : ZMod L)

/-- The displacement for a set of directions, on the infinite lattice. -/
def shiftZ (I : Finset (Fin d)) : Fin d → ℤ := fun i => if i ∈ I then 1 else 0

theorem proj_sub_shiftZ (I : Finset (Fin d)) (x : Fin d → ℤ) :
    proj L (x - shiftZ I) = proj L x - shift I := by
  funext i
  have hs : (shift I : Vertex d L) i = ∑ j ∈ I, (e j : Vertex d L) i :=
    map_sum (Pi.evalAddMonoidHom _ i) _ _
  have h : ∀ j, (e j : Vertex d L) i = if j = i then 1 else 0 := fun j => by
    by_cases hj : j = i
    · subst hj; simp [e]
    · simp [e, hj, Ne.symm hj]
  simp only [proj, Pi.sub_apply, hs, h, shiftZ, sum_ite_eq']
  split_ifs <;> simp

/-- The functions: `none` is the direction in which the walls move. -/
def height : Option (Fin d) → (Fin d → ℤ) → ℤ
  | none, x => -∑ i, x i
  | some i, x => x i

theorem sum_height (x : Fin d → ℤ) : ∑ k, height k x = 0 := by
  rw [Fintype.sum_option]
  simp [height]

theorem height_sub (I : Finset (Fin d)) (x : Fin d → ℤ) :
    height none (x - shiftZ I) = height none x + #I ∧
      ∀ i, height (some i) (x - shiftZ I) = height (some i) x - if i ∈ I then 1 else 0 := by
  refine ⟨?_, fun i => rfl⟩
  simp only [height, Pi.sub_apply, shiftZ, sum_sub_distrib, sum_ite_mem, univ_inter, sum_const]
  simp
  ring

/-- Points of space-time with a distance of at most `2` in every coordinate and `1` in time. -/
def nearGraph (d : ℕ) : SimpleGraph (ℕ × (Fin d → ℤ)) where
  Adj p q := p ≠ q ∧ (p.1 ≤ q.1 + 1 ∧ q.1 ≤ p.1 + 1) ∧ ∀ i, |p.2 i - q.2 i| ≤ 2
  symm := ⟨fun p q h => ⟨h.1.symm, h.2.1.symm, fun i => by rw [abs_sub_comm]; exact h.2.2 i⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The cost of a link with coordinates of at most `2`. -/
theorem linkCost_height (a b : ℕ × (Fin d → ℤ)) (h : ∀ i, |a.2 i - b.2 i| ≤ 2) :
    LinkCost (fun k z => height k z.2) (2 * d) a b := by
  intro P _
  rw [Fintype.sum_option]
  simp only [height]
  have hc : ∑ _i : Fin d, (-2 : ℤ) = -(2 * d) := by simp; ring
  rw [← hc]
  split_ifs with hP
  · rw [← sum_neg_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := abs_le.1 (h i)
    split_ifs <;> linarith
  · rw [← sum_neg_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := abs_le.1 (h i)
    split_ifs <;> linarith

/-! ### The system -/

/-- **Sets of vertices with excuses.** `Z t` are the noise points at the time `t`, and `O t` all
points. A point that is not a noise point has excuses at the time before. This is all that the
argument on the infinite lattice uses. -/
structure Excused (O Z : ℕ → Set (Vertex d L)) : Prop where
  zero : O 0 ⊆ Z 0
  excuse : ∀ t, ∀ w ∈ O (t + 1), w ∉ Z (t + 1) →
    (∀ i, ∃ I : Finset (Fin d), i ∉ I ∧ w - shift I ∈ O t) ∧
      ∃ I : Finset (Fin d), I ≠ ∅ ∧ w - shift I ∈ O t

/-- The vertices of the infinite lattice over a point at the time `t` or `t + 1`. -/
def activeOf (O : ℕ → Set (Vertex d L)) (t : ℕ) : Set (Fin d → ℤ) :=
  {x | proj L x ∈ O t ∪ O (t + 1)}

theorem abs_shiftZ_sub_le (I J : Finset (Fin d)) (i : Fin d) :
    |shiftZ I i - shiftZ J i| ≤ 1 := by
  unfold shiftZ
  split_ifs <;> simp

/-- Two active vertices that are neighbours, also across a diagonal, or equal. -/
def Next (S : Set (Fin d → ℤ)) (x y : Fin d → ℤ) : Prop :=
  x ∈ S ∧ y ∈ S ∧ ∀ i, |x i - y i| ≤ 1

/-- The factor in the count of noise points. -/
def rate (d : ℕ) : ℕ := 2 + 4 * d * (d + 1)

namespace Excused

variable {O Z : ℕ → Set (Vertex d L)} (hE : Excused O Z)

include hE in
theorem exists_set (t : ℕ) (x : Fin d → ℤ) (k : Option (Fin d)) : ∃ I : Finset (Fin d),
    (proj L x ∈ O (t + 1) → proj L x ∉ Z (t + 1) →
      proj L (x - shiftZ I) ∈ O t ∧ (k.elim (I ≠ ∅) fun i => i ∉ I)) := by
  by_cases h : proj L x ∈ O (t + 1) ∧ proj L x ∉ Z (t + 1)
  · obtain ⟨h1, h2⟩ := hE.excuse t _ h.1 h.2
    cases k with
    | none =>
      obtain ⟨I, hne, hI⟩ := h2
      exact ⟨I, fun _ _ => ⟨by rwa [proj_sub_shiftZ], hne⟩⟩
    | some i =>
      obtain ⟨I, hne, hI⟩ := h1 i
      exact ⟨I, fun _ _ => ⟨by rwa [proj_sub_shiftZ], hne⟩⟩
  · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩

/-- The directions of a chosen excuse. -/
noncomputable def excuseSet (t : ℕ) (x : Fin d → ℤ) (k : Option (Fin d)) : Finset (Fin d) :=
  (hE.exists_set t x k).choose

/-- The system on the infinite lattice. -/
noncomputable def system : System (Fin d → ℤ) (Option (Fin d)) where
  occ t := {x | proj L x ∈ O t}
  noise t := {x | proj L x ∈ Z t}
  exc t x k := x - shiftZ (hE.excuseSet t x k)
  occ_zero _ hx := hE.zero hx
  exc_mem t x k h h' := ((hE.exists_set t x k).choose_spec h h').1

/-- The conditions for explanations. -/
theorem explains (t : ℕ) :
    hE.system.Explains (nearGraph d) height (2 * d) t where
  sum_nonpos x := (sum_height x).le
  arrow x k _ := by
    refine ⟨fun h => by simpa using congrArg Prod.fst h, ⟨by simp only; omega, le_rfl⟩,
      fun i => ?_⟩
    change |(x - shiftZ _ : Fin d → ℤ) i - x i| ≤ 2
    have := abs_shiftZ_sub_le (hE.excuseSet t x k) ∅ i
    rw [show shiftZ (∅ : Finset (Fin d)) i = 0 by simp [shiftZ], sub_zero] at this
    rw [Pi.sub_apply, sub_sub_cancel_left, abs_neg]
    linarith
  fork x k k' _ h := by
    refine ⟨fun h' => h (congrArg Prod.snd h'), ⟨by simp, by simp⟩, fun i => ?_⟩
    change |(x - shiftZ _ : Fin d → ℤ) i - (x - shiftZ _ : Fin d → ℤ) i| ≤ 2
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_left]
    exact (abs_shiftZ_sub_le _ _ _).trans (by norm_num)
  cost x k k' _ := linkCost_height _ _ fun i => by
    change |(x - shiftZ _ : Fin d → ℤ) i - (x - shiftZ _ : Fin d → ℤ) i| ≤ 2
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_left]
    exact (abs_shiftZ_sub_le _ _ _).trans (by norm_num)
  progress u hu := by
    have hs := fun k => ((hE.exists_set t (u k) k).choose_spec
      (hu k).1 (hu k).2).2
    rw [Fintype.sum_option, Fintype.sum_option]
    have h1 : height none (u none) + 1 ≤ height none
        (hE.system.exc t (u none) none) := by
      change _ ≤ height none (u none - shiftZ _)
      rw [(height_sub _ _).1]
      have := card_pos.2 (ne_empty_iff_nonempty.1 (hs none))
      have : (1 : ℤ) ≤ #(hE.excuseSet t (u none) none) := by exact_mod_cast this
      linarith
    have h2 : ∀ i, height (some i) (u (some i)) = height (some i)
        (hE.system.exc t (u (some i)) (some i)) := fun i => by
      change _ = height (some i) (u (some i) - shiftZ _)
      rw [(height_sub _ _).2]
      have : i ∉ hE.excuseSet t (u (some i)) (some i) := hs (some i)
      simp [this]
    rw [sum_congr rfl fun i _ => h2 i]
    linarith

/-- The representatives of an active vertex. -/
theorem rep_sub (t : ℕ) (x : Fin d → ℤ) (k : Option (Fin d)) :
    ∃ I : Finset (Fin d), (hE.system.rep t x k).2 = x - shiftZ I ∧
      ((hE.system.rep t x k).1 = t ∨ (hE.system.rep t x k).1 = t + 1) := by
  unfold System.rep
  split_ifs
  · exact ⟨∅, by funext i; simp [shiftZ], .inl rfl⟩
  · exact ⟨∅, by funext i; simp [shiftZ], .inr rfl⟩
  · exact ⟨_, rfl, .inl rfl⟩

/-- A representative is at least as high as the vertex, for its function. -/
theorem height_le_rep {t : ℕ} {x : Fin d → ℤ}
    (hx : x ∈ activeOf O t) (k : Option (Fin d)) :
    height k x ≤ height k (hE.system.rep t x k).2 := by
  rcases (System.rep_cases hE.system t x k hx).2 with h | h | ⟨ha, h⟩ <;> rw [h]
  have hI := ((hE.exists_set t x k).choose_spec ha.1 ha.2).2
  change _ ≤ height k (x - shiftZ (hE.excuseSet t x k))
  cases k with
  | none =>
    rw [(height_sub _ _).1]
    simp
  | some i =>
    rw [(height_sub _ _).2]
    have : i ∉ hE.excuseSet t x (some i) := hI
    simp [this]

include hE in
/-- **A large connected set has many noise points**, for sets with excuses. -/
theorem exists_walk_of_path {t : ℕ} {x y : Fin d → ℤ}
    (hx : x ∈ activeOf O t) (h : Relation.ReflTransGen (Next (activeOf O t)) x y)
    (i : Fin d) :
    ∃ (a : ℕ × (Fin d → ℤ)) (w : (nearGraph d).Walk a a) (F : Finset (ℕ × (Fin d → ℤ))),
      (∃ p ∈ w.support, t ≤ p.1) ∧
      (∀ p ∈ F, p ∈ w.support ∧ proj L p.2 ∈ Z p.1) ∧ F.Nonempty ∧
        (w.length : ℤ) + 2 * (d + 1) * |x i - y i| ≤ rate d * (#F - 1) := by
  classical
  set Y := hE.system
  have hβ : (0 : ℤ) ≤ 2 * (d + 1) := by positivity
  have hα : (2 : ℤ) * 1 + 2 * (d + 1) * (2 * d) ≤ rate d := le_of_eq (by
    simp only [rate]; push_cast; ring)
  have hreg := System.reg_cluster (Y := Y) (G := nearGraph d) (ℓ := height) (φ := 2 * d)
    (lam := 1) (α := rate d) (β := 2 * (d + 1)) (fun s => hE.explains s) (by simp) (by simp) hα t
  have hy : y ∈ activeOf O t := by
    rcases Relation.ReflTransGen.cases_tail h with h' | ⟨c, -, hc⟩
    exacts [h' ▸ hx, hc.2.1]
  obtain ⟨X, h1, h2, -⟩ := System.exists_cover_path (Y := Y) (G := nearGraph d) (ℓ := height)
    (φ := 2 * d) (lam := 1) (α := rate d) (β := 2 * (d + 1)) (s := t) hβ hα
    (fun x => (sum_height x).le) hreg (r := Next (activeOf O t))
    (fun x hx => ⟨hx, hx, fun i => by simp⟩) (fun a b hab => ⟨hab.1, hab.2.1, fun k k' => by
      obtain ⟨I, hI, hI'⟩ := hE.rep_sub t a k
      obtain ⟨J, hJ, hJ'⟩ := hE.rep_sub t b k'
      have hd : ∀ i, |(Y.rep t a k).2 i - (Y.rep t b k').2 i| ≤ 2 := fun i => by
        rw [hI, hJ, Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm]
        exact (abs_sub _ _).trans (by
          have := add_le_add (hab.2.2 i) (abs_shiftZ_sub_le I J i)
          linarith)
      by_cases he : Y.rep t a k = Y.rep t b k'
      · exact .inl he
      · refine .inr ⟨⟨he, ?_, hd⟩, linkCost_height _ _ hd⟩
        rcases hI' with h | h <;> rcases hJ' with h' | h' <;> rw [h, h'] <;> omega⟩) hx h
  have key : ∀ a b : Fin d → ℤ, a ∈ activeOf O t → b ∈ activeOf O t →
      (∀ k, Y.rep t a k ∈ X ∧ Y.rep t b k ∈ X) →
      ∃ (c : ℕ × (Fin d → ℤ)) (w : (nearGraph d).Walk c c) (F : Finset (ℕ × (Fin d → ℤ))),
        (∃ p ∈ w.support, t ≤ p.1) ∧
        (∀ p ∈ F, p ∈ w.support ∧ proj L p.2 ∈ Z p.1) ∧ F.Nonempty ∧
          (w.length : ℤ) + 2 * (d + 1) * (a i - b i) ≤ rate d * (#F - 1) := by
    intro a b ha hb hab
    obtain ⟨c, w, F, e1, e2, e3, e4⟩ := h1
      (fun k => if k = some i then Y.rep t a k else Y.rep t b k) fun k => by
        split_ifs
        exacts [Set.mem_biUnion (hab k).1 (System.mem_cluster_self _ _),
          Set.mem_biUnion (hab k).2 (System.mem_cluster_self _ _)]
    refine ⟨c, w, F, ⟨_, e1 none, ?_⟩, fun p hp => ⟨(e2 p hp).1, ?_⟩, e3, ?_⟩
    · obtain ⟨-, -, h | h⟩ := hE.rep_sub t b none <;> simp [Y, h]
    · obtain ⟨j, -, hj⟩ := Set.mem_iUnion₂.1 (e2 p hp).2
      exact hj.2
    · have h3 : a i - b i ≤
          ∑ k, height k (if k = some i then Y.rep t a k else Y.rep t b k).2 := by
        calc _ = ∑ k, height k (if k = some i then a else b) := by
              have hb0 := sum_height b
              have h4 : ∀ k, height k (if k = some i then a else b) = height k b +
                  if k = some i then height (some i) a - height (some i) b else 0 := by
                intro k
                split_ifs with hk
                · rw [hk]; ring
                · ring
              rw [sum_congr rfl fun k _ => h4 k, sum_add_distrib, hb0, sum_ite_eq' univ]
              simp [height]
          _ ≤ _ := sum_le_sum fun k _ => by
              split_ifs
              exacts [hE.height_le_rep ha k, hE.height_le_rep hb k]
      have := mul_le_mul_of_nonneg_left h3 hβ
      rw [one_mul] at e4
      linarith
  rcases le_total (y i) (x i) with h0 | h0
  · have := key x y hx hy h2
    rwa [← abs_of_nonneg (sub_nonneg.2 h0)] at this
  · have := key y x hy hx fun k => (h2 k).symm
    rwa [← abs_of_nonneg (sub_nonneg.2 h0), abs_sub_comm] at this

end Excused

/-! ### One process -/

variable (φ : ℕ → (Cell d L → F2) → Vertex d L → Finset (Fin d) → F2) (N M : ℕ → Cell d L → F2)

/-- The vertices near a fault of the round before. -/
def noiseSet : ℕ → Set (Vertex d L)
  | 0 => ∅
  | t + 1 => {w | noisy (N t) (M t) w}

/-- The vertices with a syndrome or near a fault. -/
def occSet (t : ℕ) : Set (Vertex d L) :=
  {w | Marked (boundary (errors φ N M t)) w} ∪ noiseSet N M t

variable {φ N M}

/-- The excuses for the whole process. -/
theorem excused (hφ : ∀ t, IsEroding (φ t)) : Excused (occSet φ N M) (noiseSet N M) where
  zero := by
    refine Set.union_subset ?_ subset_rfl
    rintro _ ⟨i, hi⟩
    rw [show errors φ N M 0 = 0 from rfl, boundary_zero] at hi
    simp at hi
  excuse t w hw hz := by
    obtain ⟨h1, I, -, h2, h3⟩ := exists_excuses (hφ t) (E := errors φ N M t) (N := N t) (M := M t)
      (hw.resolve_right hz) hz
    exact ⟨fun i => (h1 i).imp fun _ h => ⟨h.2.1, .inl h.2.2⟩, I, h2, .inl h3⟩

/-- The excuses for the whole process, on the infinite lattice. -/
theorem exists_excuse_set (hφ : ∀ t, IsEroding (φ t)) (t : ℕ) (x : Fin d → ℤ)
    (k : Option (Fin d)) : ∃ I : Finset (Fin d),
      (proj L x ∈ occSet φ N M (t + 1) → proj L x ∉ noiseSet N M (t + 1) →
        proj L (x - shiftZ I) ∈ occSet φ N M t ∧ (k.elim (I ≠ ∅) fun i => i ∉ I)) :=
  (excused hφ).exists_set t x k

/-- The directions of a chosen excuse. -/
noncomputable def excuseSet (hφ : ∀ t, IsEroding (φ t)) (t : ℕ) (x : Fin d → ℤ)
    (k : Option (Fin d)) : Finset (Fin d) :=
  (exists_excuse_set (N := N) (M := M) hφ t x k).choose

variable (N M) in
/-- **The system of syndromes and faults on the infinite lattice.** -/
noncomputable def sweepSystem (hφ : ∀ t, IsEroding (φ t)) :
    System (Fin d → ℤ) (Option (Fin d)) :=
  (excused (N := N) (M := M) hφ).system

/-- **The conditions for explanations.** -/
theorem explains (hφ : ∀ t, IsEroding (φ t)) (t : ℕ) :
    (sweepSystem N M hφ).Explains (nearGraph d) height (2 * d) t :=
  (excused hφ).explains t

/-! ### Paths -/

/-- The vertices of the infinite lattice with a syndrome, or near a fault, before or after the round
`t`. -/
def active (φ : ℕ → (Cell d L → F2) → Vertex d L → Finset (Fin d) → F2) (N M : ℕ → Cell d L → F2)
    (t : ℕ) : Set (Fin d → ℤ) := {x | proj L x ∈ occSet φ N M t ∪ occSet φ N M (t + 1)}

/-- The representatives of an active vertex. -/
theorem rep_sub (hφ : ∀ t, IsEroding (φ t)) (t : ℕ) (x : Fin d → ℤ) (k : Option (Fin d)) :
    ∃ I : Finset (Fin d), ((sweepSystem N M hφ).rep t x k).2 = x - shiftZ I ∧
      (((sweepSystem N M hφ).rep t x k).1 = t ∨ ((sweepSystem N M hφ).rep t x k).1 = t + 1) :=
  (excused hφ).rep_sub t x k

/-- A representative is at least as high as the vertex, for its function. -/
theorem height_le_rep (hφ : ∀ t, IsEroding (φ t)) {t : ℕ} {x : Fin d → ℤ}
    (hx : x ∈ active φ N M t) (k : Option (Fin d)) :
    height k x ≤ height k ((sweepSystem N M hφ).rep t x k).2 :=
  (excused hφ).height_le_rep hx k

/-- **A large connected set has many noise points.** -/
theorem exists_walk_of_path (hφ : ∀ t, IsEroding (φ t)) {t : ℕ} {x y : Fin d → ℤ}
    (hx : x ∈ active φ N M t) (h : Relation.ReflTransGen (Next (active φ N M t)) x y)
    (i : Fin d) :
    ∃ (a : ℕ × (Fin d → ℤ)) (w : (nearGraph d).Walk a a) (F : Finset (ℕ × (Fin d → ℤ))),
      (∃ p ∈ w.support, t ≤ p.1) ∧
      (∀ p ∈ F, p ∈ w.support ∧ proj L p.2 ∈ noiseSet N M p.1) ∧ F.Nonempty ∧
        (w.length : ℤ) + 2 * (d + 1) * |x i - y i| ≤ rate d * (#F - 1) :=
  (excused hφ).exists_walk_of_path hx h i

end SweepRule.Dim
