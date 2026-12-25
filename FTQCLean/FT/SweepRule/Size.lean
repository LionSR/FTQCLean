/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SweepRule.Lift
import FTQCLean.FT.SweepRule.Paths

/-!
# A large connected syndrome has many noise points

`exists_walk_of_path`: if two vertices are connected by a path of vertices with a syndrome before or
after the round `t`, and their coordinates `i` differ by `d`, there is a closed walk in space-time
that visits `n ≥ 1` different noise points, with `length + 8 d ≤ 50 (n - 1)`. The sweep direction is
the same in all rounds.
-/

open Finset

namespace SweepRule

variable {L : ℕ} {ω : Fin 3 → Bool} {φ : ℕ → (Cell L → F2) → Vertex L → Fin 3 → F2}
  {N M : ℕ → Cell L → F2}

/-- The vertices of the infinite lattice with a syndrome, or near a fault, before or after the round
`t`. -/
def active (ω : ℕ → Fin 3 → Bool) (φ : ℕ → (Cell L → F2) → Vertex L → Fin 3 → F2)
    (N M : ℕ → Cell L → F2) (t : ℕ) : Set (Fin 3 → ℤ) :=
  {x | proj L x ∈ occSet ω φ N M t ∪ occSet ω φ N M (t + 1)}

/-- Two active vertices that are neighbours, also across a diagonal, or equal. -/
def Next (S : Set (Fin 3 → ℤ)) (x y : Fin 3 → ℤ) : Prop :=
  x ∈ S ∧ y ∈ S ∧ ∀ i, |x i - y i| ≤ 1

theorem sg_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> rfl

theorem abs_sg_mul (b : Bool) (x : ℤ) : |sg b * x| = |x| := by
  cases b <;> simp [sg]

/-- The cost of a link with coordinates of at most `2`. -/
theorem linkCost_height (o : Fin 3 → Bool) (a b : ℕ × (Fin 3 → ℤ))
    (h : ∀ i, |a.2 i - b.2 i| ≤ 2) : LinkCost (fun k z => height o k z.2) 6 a b := by
  intro P _
  have h1 : ∀ i, |height o (some i) a.2 - height o (some i) b.2| ≤ 2 := fun i => by
    simp only [height, ← mul_sub, abs_sg_mul]
    exact h i
  have ha := sum_height o a.2
  have hb := sum_height o b.2
  rw [Fintype.sum_option] at ha hb ⊢
  rw [Fin.sum_univ_three] at ha hb ⊢
  have e0 := abs_le.1 (h1 0)
  have e1 := abs_le.1 (h1 1)
  have e2 := abs_le.1 (h1 2)
  split_ifs <;> linarith

/-- The representatives of an active vertex. -/
theorem rep_sub (hφ : ∀ t, IsSweep ω (φ t)) (t : ℕ) (x : Fin 3 → ℤ) (k : Option (Fin 3)) :
    ∃ I : Finset (Fin 3), ((sweepSystem N M hφ).rep t x k).2 = x - shiftZ ω I ∧
      (((sweepSystem N M hφ).rep t x k).1 = t ∨ ((sweepSystem N M hφ).rep t x k).1 = t + 1) := by
  unfold System.rep
  split_ifs
  · exact ⟨∅, by funext i; simp [shiftZ], .inl rfl⟩
  · exact ⟨∅, by funext i; simp [shiftZ], .inr rfl⟩
  · exact ⟨_, rfl, .inl rfl⟩

/-- A representative is at least as high as the vertex, for its function. -/
theorem height_le_rep (hφ : ∀ t, IsSweep ω (φ t)) {t : ℕ} {x : Fin 3 → ℤ}
    (hx : x ∈ active (fun _ => ω) φ N M t) (k : Option (Fin 3)) :
    height ω k x ≤ height ω k ((sweepSystem N M hφ).rep t x k).2 := by
  rcases (System.rep_cases (sweepSystem N M hφ) t x k hx).2 with h | h | ⟨ha, h⟩ <;> rw [h]
  have hE := explains (N := N) (M := M) hφ t
  have hI := ((exists_excuse_set (N := N) (M := M) hφ t x k).choose_spec.2 ha.1 ha.2).2
  change _ ≤ height ω k (x - shiftZ ω (excuseSet (N := N) (M := M) hφ t x k))
  cases k with
  | none =>
    rw [(height_sub _ _ _).1]
    simp
  | some i =>
    rw [(height_sub _ _ _).2]
    have : i ∉ excuseSet (N := N) (M := M) hφ t x (some i) := hI
    simp [this]

theorem abs_shiftZ_sub_le (o : Fin 3 → Bool) (I J : Finset (Fin 3)) (i : Fin 3) :
    |shiftZ o I i - shiftZ o J i| ≤ 1 := by
  unfold shiftZ sg
  split_ifs <;> simp

/-- **A large connected set has many noise points.** -/
theorem exists_walk_of_path (hφ : ∀ t, IsSweep ω (φ t)) {t : ℕ} {x y : Fin 3 → ℤ}
    (hx : x ∈ active (fun _ => ω) φ N M t)
    (h : Relation.ReflTransGen (Next (active (fun _ => ω) φ N M t)) x y) (i : Fin 3) :
    ∃ (a : ℕ × (Fin 3 → ℤ)) (w : nearGraph.Walk a a) (F : Finset (ℕ × (Fin 3 → ℤ))),
      (∃ p ∈ w.support, t ≤ p.1) ∧
      (∀ p ∈ F, p ∈ w.support ∧ proj L p.2 ∈ noiseSet (fun _ => ω) N M p.1) ∧ F.Nonempty ∧
        (w.length : ℤ) + 8 * |x i - y i| ≤ 50 * (#F - 1) := by
  classical
  set Y := sweepSystem N M hφ
  have hreg := System.reg_cluster (Y := Y) (G := nearGraph) (ℓ := height ω) (φ := 2) (α := 50)
    (β := 8) (fun s => explains hφ s) (by simp) (by norm_num) t
  have hy : y ∈ active (fun _ => ω) φ N M t := by
    rcases Relation.ReflTransGen.cases_tail h with h' | ⟨c, -, hc⟩
    exacts [h' ▸ hx, hc.2.1]
  obtain ⟨X, h1, h2⟩ := System.exists_cover_path (Y := Y) (G := nearGraph) (ℓ := height ω)
    (φ := 6) (α := 50) (β := 8) (s := t) (by norm_num) (by norm_num)
    (fun x => (sum_height _ x).le) hreg (r := Next (active (fun _ => ω) φ N M t))
    (fun x hx => ⟨hx, hx, fun i => by simp⟩) (fun a b hab => ⟨hab.1, hab.2.1, fun k k' => by
      obtain ⟨I, hI, hI'⟩ := rep_sub (N := N) (M := M) hφ t a k
      obtain ⟨J, hJ, hJ'⟩ := rep_sub (N := N) (M := M) hφ t b k'
      have hd : ∀ i, |(Y.rep t a k).2 i - (Y.rep t b k').2 i| ≤ 2 := fun i => by
        rw [hI, hJ, Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm]
        exact (abs_sub _ _).trans (by
          have := add_le_add (hab.2.2 i) (abs_shiftZ_sub_le ω I J i)
          linarith)
      by_cases he : Y.rep t a k = Y.rep t b k'
      · exact .inl he
      · refine .inr ⟨⟨he, ?_, hd⟩, linkCost_height _ _ _ hd⟩
        rcases hI' with h | h <;> rcases hJ' with h' | h' <;> rw [h, h'] <;> omega⟩) hx h
  -- the walk for a sign
  have key : ∀ a b : Fin 3 → ℤ, a ∈ active (fun _ => ω) φ N M t →
      b ∈ active (fun _ => ω) φ N M t → (∀ k, Y.rep t a k ∈ X ∧ Y.rep t b k ∈ X) →
      ∃ (c : ℕ × (Fin 3 → ℤ)) (w : nearGraph.Walk c c) (F : Finset (ℕ × (Fin 3 → ℤ))),
        (∃ p ∈ w.support, t ≤ p.1) ∧
        (∀ p ∈ F, p ∈ w.support ∧ proj L p.2 ∈ noiseSet (fun _ => ω) N M p.1) ∧ F.Nonempty ∧
          (w.length : ℤ) + 8 * (sg (ω i) * (a i - b i)) ≤ 50 * (#F - 1) := by
    intro a b ha hb hab
    obtain ⟨c, w, F, e1, e2, e3, e4⟩ := h1
      (fun k => if k = some i then Y.rep t a k else Y.rep t b k) fun k => by
        split_ifs
        exacts [Set.mem_biUnion (hab k).1 (System.mem_cluster_self _ _),
          Set.mem_biUnion (hab k).2 (System.mem_cluster_self _ _)]
    refine ⟨c, w, F, ⟨_, e1 none, ?_⟩, fun p hp => ⟨(e2 p hp).1, ?_⟩, e3, ?_⟩
    · obtain ⟨-, -, h | h⟩ := rep_sub (N := N) (M := M) hφ t b none <;> simp [Y, h]
    · obtain ⟨j, -, hj⟩ := Set.mem_iUnion₂.1 (e2 p hp).2
      exact hj.2
    · have h3 : sg (ω i) * (a i - b i) ≤
          ∑ k, height ω k (if k = some i then Y.rep t a k else Y.rep t b k).2 := by
        calc _ = ∑ k, height ω k (if k = some i then a else b) := by
              have hb0 := sum_height ω b
              have h4 : ∀ k, height ω k (if k = some i then a else b) = height ω k b +
                  if k = some i then height ω (some i) a - height ω (some i) b else 0 := by
                intro k
                split_ifs with hk
                · rw [hk]; ring
                · ring
              rw [sum_congr rfl fun k _ => h4 k, sum_add_distrib, hb0, sum_ite_eq' univ]
              simp [height, mul_sub]
          _ ≤ _ := sum_le_sum fun k _ => by
              split_ifs
              exacts [height_le_rep hφ ha k, height_le_rep hφ hb k]
      linarith
  rcases le_total 0 (sg (ω i) * (x i - y i)) with h0 | h0
  · have := key x y hx hy h2
    rwa [← abs_of_nonneg h0, abs_sg_mul] at this
  · have := key y x hy hx fun k => (h2 k).symm
    have e : sg (ω i) * (y i - x i) = |x i - y i| := by
      rw [← abs_sg_mul (ω i), abs_of_nonpos h0]; ring
    rwa [e] at this

end SweepRule
