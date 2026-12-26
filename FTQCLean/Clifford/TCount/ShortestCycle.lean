/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Shortest cycles

A shortest cycle of a simple graph, as a periodic sequence `c : ℕ → V` of period `g` (the
girth), and the two facts used about it: a path between two of its vertices that is not an arc
of the cycle is long (`TCount.SCycle.two_paths`), and every walk between two vertices of the
cycle is at least as long as the shorter arc (`TCount.SCycle.walk_ge`).
-/

namespace TCount

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A cycle of `G` of length `g` that is as short as any cycle of `G`, as a periodic sequence. -/
structure SCycle (G : SimpleGraph V) where
  /-- The length. -/
  g : ℕ
  /-- The vertices. -/
  c : ℕ → V
  per : ∀ n, c (n + g) = c n
  adj : ∀ n, G.Adj (c n) (c (n + 1))
  inj : ∀ a b, c a = c b → a % g = b % g
  girth : ∀ v (w : G.Walk v v), w.IsCycle → g ≤ w.length
  three : 3 ≤ g

namespace SCycle

variable (S : SCycle G)

/-- The arc of `m` steps from position `a`. -/
def arc (S : SCycle G) (a : ℕ) : (m : ℕ) → G.Walk (S.c a) (S.c (a + m))
  | 0 => Walk.nil
  | m + 1 => (arc S a m).concat (S.adj (a + m))

lemma arc_length (a m : ℕ) : (S.arc a m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [arc, ih]

lemma arc_support (a m : ℕ) :
    (S.arc a m).support = (List.range (m + 1)).map fun j => S.c (a + j) := by
  induction m with
  | zero => simp [arc]
  | succ m ih =>
    rw [arc, Walk.support_concat, ih, List.range_succ (n := m + 1),
      List.map_append]
    rfl

lemma mod_inj {a i j : ℕ} (hi : i < S.g) (hj : j < S.g) (h : S.c (a + i) = S.c (a + j)) :
    i = j := by
  have := S.inj _ _ h
  have h2 : i % S.g = j % S.g := Nat.ModEq.add_left_cancel' a this
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2

lemma arc_isPath (a m : ℕ) (hm : m < S.g) : (S.arc a m).IsPath := by
  rw [Walk.isPath_def, arc_support]
  refine List.Nodup.map_on (fun i hi j hj h => S.mod_inj ?_ ?_ h) List.nodup_range
  · have := List.mem_range.mp hi; omega
  · have := List.mem_range.mp hj; omega

lemma arc_getVert_one (a m : ℕ) (hm : 1 ≤ m) : (S.arc a m).getVert 1 = S.c (a + 1) := by
  rw [Walk.getVert_eq_support_getElem _ (by rw [arc_length]; exact hm)]
  simp [arc_support]

/-- Two different paths between the same vertices are together at least as long as `g`. -/
lemma two_paths {x y : V} {p q : G.Walk x y} (hp : p.IsPath) (hq : q.IsPath) (h : p ≠ q) :
    S.g ≤ p.length + q.length := by
  obtain ⟨_, _, _, c, hc, hlen⟩ := hp.exists_isCycle_length_le_add_of_ne hq h
  exact (S.girth _ c hc).trans hlen

/-- A path from `c a` to `c (a + m)` leaving `c a` other than along the arc is long. -/
lemma path_ge {a m : ℕ} (hm1 : 1 ≤ m) (hm : m < S.g) (q : G.Walk (S.c a) (S.c (a + m)))
    (hq : q.IsPath) (hne : q.getVert 1 ≠ S.c (a + 1)) : S.g ≤ q.length + m := by
  have := S.two_paths hq (S.arc_isPath a m hm) (fun h => hne (h ▸ S.arc_getVert_one a m hm1))
  rwa [arc_length] at this

/-- Every walk from `c a` to `c (a + m)` is as long as one of the two arcs. -/
lemma walk_ge {a m : ℕ} (hm : m < S.g) (q : G.Walk (S.c a) (S.c (a + m))) :
    m ≤ q.length ∨ S.g ≤ q.length + m := by
  classical
  have hb := q.length_bypass_le_length
  by_cases h : q.bypass = S.arc a m
  · left; rw [h, arc_length] at hb; exact hb
  · right
    have := S.two_paths q.bypass_isPath (S.arc_isPath a m hm) h
    rw [arc_length] at this; omega

lemma ne_of_lt {a m : ℕ} (h0 : 0 < m) (hm : m < S.g) : S.c a ≠ S.c (a + m) := by
  intro h
  have := S.mod_inj (a := a) (i := 0) (j := m) (by omega) hm (by simpa using h)
  omega

/-- A chord of a shortest cycle joins neighbours. -/
lemma chord {a m : ℕ} (h : G.Adj (S.c a) (S.c (a + m))) (h1 : 1 ≤ m) (hm : m + 1 < S.g) :
    m = 1 := by
  rcases S.walk_ge (a := a) (by omega) (Walk.cons h Walk.nil) with h' | h' <;>
    simp only [Walk.length_cons, Walk.length_nil] at h' <;> omega

/-- A common neighbour of two vertices of a shortest cycle at distance at least two is the
vertex between them. -/
lemma twostep {a m : ℕ} {y : V} (h1 : G.Adj (S.c a) y) (h2 : G.Adj y (S.c (a + m)))
    (hm2 : 2 ≤ m) (hm : m + 2 < S.g) : m = 2 ∧ y = S.c (a + 1) := by
  have hy : y = S.c (a + 1) := by
    by_contra hy
    have hp : (Walk.cons h1 (Walk.cons h2 Walk.nil)).IsPath := by
      rw [Walk.isPath_def]
      simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
      exact ⟨⟨G.ne_of_adj h1, S.ne_of_lt (by omega) (by omega)⟩, G.ne_of_adj h2⟩
    have := S.path_ge (by omega) (by omega) _ hp (by simpa using hy)
    simp only [Walk.length_cons, Walk.length_nil] at this
    omega
  subst hy
  refine ⟨?_, rfl⟩
  have := S.chord (a := a + 1) (m := m - 1) (by rwa [show a + 1 + (m - 1) = a + m by omega])
    (by omega) (by omega)
  omega

/-- A path of three steps between vertices of a shortest cycle leaving along a non-cycle edge
cannot join vertices at distance at least two when `m + 3 < g`. -/
lemma threestep {a m : ℕ} {y z : V} (h1 : G.Adj (S.c a) y) (h2 : G.Adj y z)
    (h3 : G.Adj z (S.c (a + m))) (hy : y ≠ S.c (a + 1)) (hm2 : 2 ≤ m) (hm : m + 3 < S.g) :
    False := by
  have hcz : S.c a ≠ z := by
    rintro rfl; have := S.chord h3 (by omega) (by omega); omega
  have hym : y ≠ S.c (a + m) := by
    rintro rfl; have := S.chord h1 (by omega) (by omega); omega
  have hp : (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))).IsPath := by
    rw [Walk.isPath_def]
    simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨G.ne_of_adj h1, hcz, S.ne_of_lt (by omega) (by omega)⟩, ⟨G.ne_of_adj h2, hym⟩,
      G.ne_of_adj h3⟩
  have := S.path_ge (by omega) (by omega) _ hp (by simpa using hy)
  simp only [Walk.length_cons, Walk.length_nil] at this
  omega

/-- The same for paths of four steps, when `m + 4 < g`. -/
lemma fourstep {a m : ℕ} {y₁ y₂ y₃ : V} (h1 : G.Adj (S.c a) y₁) (h2 : G.Adj y₁ y₂)
    (h3 : G.Adj y₂ y₃) (h4 : G.Adj y₃ (S.c (a + m))) (hy₁ : y₁ ≠ S.c (a + 1))
    (hy₃ : m = 2 → y₃ ≠ S.c (a + 1)) (hm2 : 2 ≤ m) (hm : m + 4 < S.g) : False := by
  have hc3 : S.c a ≠ y₃ := by
    rintro rfl; have := S.chord h4 (by omega) (by omega); omega
  have h1m : y₁ ≠ S.c (a + m) := by
    rintro rfl; have := S.chord h1 (by omega) (by omega); omega
  have h13 : y₁ ≠ y₃ := by
    rintro rfl; exact hy₁ (S.twostep h1 h4 hm2 (by omega)).2
  have h2m : y₂ ≠ S.c (a + m) := by
    rintro rfl; exact hy₁ (S.twostep h1 h2 hm2 (by omega)).2
  have hc2 : S.c a ≠ y₂ := by
    rintro rfl
    obtain ⟨hm', hy⟩ := S.twostep h3 h4 hm2 (by omega)
    exact hy₃ hm' hy
  have hp : (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil)))).IsPath := by
    rw [Walk.isPath_def]
    simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨G.ne_of_adj h1, hc2, hc3, S.ne_of_lt (by omega) (by omega)⟩,
      ⟨G.ne_of_adj h2, h13, h1m⟩, ⟨G.ne_of_adj h3, h2m⟩, G.ne_of_adj h4⟩
  have := S.path_ge (by omega) (by omega) _ hp (by simpa using hy₁)
  simp only [Walk.length_cons, Walk.length_nil] at this
  omega

/-- The same cycle started `s` steps later. -/
def shift (s : ℕ) : SCycle G where
  g := S.g
  c n := S.c (n + s)
  per n := by rw [show n + S.g + s = n + s + S.g by omega, S.per]
  adj n := by rw [show n + 1 + s = n + s + 1 by omega]; exact S.adj _
  inj a b h := Nat.ModEq.add_right_cancel' s (S.inj _ _ h)
  girth := S.girth
  three := S.three

/-- A graph with a cycle has a shortest cycle. -/
lemma nonempty_of_not_isAcyclic (h : ¬ G.IsAcyclic) : Nonempty (SCycle G) := by
  obtain ⟨u, w, hw, hlen⟩ := exists_egirth_eq_length.mpr h
  have h3 := hw.three_le_length
  have hpos : 0 < w.length := by omega
  refine ⟨⟨w.length, fun j => w.getVert (j % w.length), ?_, ?_, ?_, ?_, h3⟩⟩
  · intro n; simp
  · intro n
    have hlt := Nat.mod_lt n hpos
    have key : w.getVert ((n + 1) % w.length) = w.getVert (n % w.length + 1) := by
      rcases Nat.lt_or_ge (n % w.length + 1) w.length with h1 | h1
      · rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 1) (by omega), Nat.mod_eq_of_lt h1]
      · have he : n % w.length + 1 = w.length := by omega
        rw [he, Walk.getVert_length, Nat.add_mod, Nat.mod_eq_of_lt (a := 1) (by omega), he,
          Nat.mod_self, Walk.getVert_zero]
    rw [key]
    exact w.adj_getVert_succ hlt
  · intro a b hab
    exact hw.getVert_injOn' (Set.mem_Iio.mpr (Nat.mod_lt a hpos))
      (Set.mem_Iio.mpr (Nat.mod_lt b hpos)) hab
  · intro v c hc
    have := hc.egirth_le_length
    rw [hlen] at this
    exact_mod_cast this

end SCycle

end TCount
