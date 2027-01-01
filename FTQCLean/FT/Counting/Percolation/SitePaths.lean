/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Walks.ConnectedSetCount
import FTQCLean.FT.Noise.Models.LocalStochastic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Local stochastic bounds for short paths within marked sites

In a shortest path inside the marked set, the next site cannot be
a neighbour of the previous site. On graphs with many triangles this
can reduce the continuation count well below the maximum degree.
-/

open Finset

/-- Connectivity survives identification of vertices. Adjacent vertices
may have identical images, which a graph homomorphism would forbid. -/
theorem SimpleGraph.IsConnectedFinset.image_of_adj_or_eq {X Y : Type*} [DecidableEq Y]
    {G : SimpleGraph X} {H : SimpleGraph Y} {K : Finset X} (conn : G.IsConnectedFinset K)
    (f : X → Y) (adj : ∀ x y, G.Adj x y → H.Adj (f x) (f y) ∨ f x = f y) :
    H.IsConnectedFinset (K.image f) := by
  let g : ↥(K : Set X) → ↥(↑(K.image f) : Set Y) :=
    fun x => ⟨f x.val, mem_image_of_mem f x.property⟩
  have onto : Function.Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have : Nonempty ↥(↑(K.image f) : Set Y) := conn.nonempty.to_subtype.map g
  refine SimpleGraph.Connected.mk ?_
  intro a b
  obtain ⟨x, rfl⟩ := onto a
  obtain ⟨y, rfl⟩ := onto b
  obtain ⟨path⟩ := conn.preconnected x y
  induction path with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy _ ih =>
    rcases adj _ _ hxy with h | h
    · have edge : (H.induce (K.image f : Set Y)).Adj (g x) (g y) := h
      exact edge.reachable.trans ih
    · have he : g x = g y := Subtype.ext h
      rwa [he]

namespace SimpleGraph.SitePaths

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} (N : V → Finset V)
  {C : Finset V} {D K n : ℕ}

/-- Candidate vertex sets for `n` steps from `x`. The first step must
avoid `F`, and subsequent steps must avoid the previous closed neighbourhood. -/
private def paths (x : V) (F : Finset V) : ℕ → Finset (Finset V)
  | 0 => {{x}}
  | n + 1 => (N x \ F).biUnion fun y => (paths y (N x) n).image (insert x)

private theorem card_paths (step : ∀ x, ∀ y ∈ N x, (N y \ N x).card ≤ K)
    (n : ℕ) (x : V) (F : Finset V) :
    (paths N x F (n + 1)).card ≤ (N x \ F).card * K ^ n := by
  induction n generalizing x F with
  | zero =>
    rw [paths, pow_zero]
    apply card_biUnion_le_card_mul
    intro y _
    simp [paths]
  | succ n ih =>
    rw [paths]
    apply card_biUnion_le_card_mul
    intro y hy
    refine card_image_le.trans ((ih y (N x)).trans ?_)
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (step x y (mem_sdiff.mp hy).1)

private theorem dist_step {W : Type*} {H : SimpleGraph W} (conn : H.Connected)
    (x z : W) (hn : 0 < H.dist x z) : ∃ y, H.Adj x y ∧ H.dist x z = H.dist y z + 1 := by
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist x z
  cases p with
  | nil => simp at hn
  | @cons x y z h p =>
    have h1 := conn.dist_triangle (u := x) (v := y) (w := z)
    rw [dist_eq_one_iff_adj.mpr h] at h1
    rw [Walk.length_cons] at hp
    exact ⟨y,h,by have := dist_le p; omega⟩

private theorem extract (nb : ∀ x y, y ∈ N x ↔ G.Adj x y ∨ y = x)
    (conn : G.IsConnectedFinset C) (z : ↥(C : Set V)) (n : ℕ)
    (x : ↥(C : Set V)) (F : Finset V)
    (hn : n ≤ (G.induce (C : Set V)).dist x z)
    (avoid : ∀ y : ↥(C : Set V), y.val ∈ F →
      (G.induce (C : Set V)).dist x z ≤ (G.induce (C : Set V)).dist y z) :
    ∃ S ∈ paths N x.val F n, S ⊆ C ∧ S.card = n + 1 ∧
      ∀ y : ↥(C : Set V), y.val ∈ S →
        (G.induce (C : Set V)).dist y z ≤ (G.induce (C : Set V)).dist x z := by
  induction n generalizing x F with
  | zero =>
    refine ⟨{x.val},by simp [paths],singleton_subset_iff.mpr x.property,by simp,?_⟩
    intro y hy
    rw [show y = x from Subtype.ext (mem_singleton.mp hy)]
  | succ n ih =>
    obtain ⟨y,h,he⟩ := dist_step conn x z (by omega)
    have hy : y.val ∈ N x.val \ F :=
      mem_sdiff.mpr ⟨(nb _ _).mpr (.inl h),fun h' => by have := avoid y h'; omega⟩
    have havo (a : ↥(C : Set V)) (ha : a.val ∈ N x.val) :
        (G.induce (C : Set V)).dist y z ≤ (G.induce (C : Set V)).dist a z := by
      rcases (nb _ _).mp ha with adj | eq
      · have ha' : (G.induce (C : Set V)).Adj x a := adj
        have ht := (show (G.induce (C : Set V)).Connected from conn).dist_triangle
          (u := x) (v := a) (w := z)
        rw [dist_eq_one_iff_adj.mpr ha'] at ht
        omega
      · rw [show a = x from Subtype.ext eq]
        omega
    obtain ⟨S,hs,sub,size,dist⟩ := ih y (N x.val) (by omega) havo
    have hnmem : x.val ∉ S := fun h' => by have := dist x h'; omega
    rw [paths]
    refine ⟨insert x.val S,mem_biUnion.mpr ⟨y.val,hy,mem_image_of_mem _ hs⟩,
      insert_subset x.property sub,by rw [card_insert_of_notMem hnmem,size],?_⟩
    intro a ha
    rcases mem_insert.mp ha with eq | hm
    · rw [show a = x from Subtype.ext eq]
    · exact (dist a hm).trans (by omega)

omit [DecidableEq V] in
/-- Any connected subset joining two levels of a 1-Lipschitz integer function
has a shortest path with at least the difference of the levels in steps. -/
private theorem dist_bound (conn : G.IsConnectedFinset C) (f : V → ℕ)
    (lip : ∀ x y, G.Adj x y → f y ≤ f x + 1) (x z : ↥(C : Set V)) :
    f z.val ≤ f x.val + (G.induce (C : Set V)).dist x z := by
  obtain ⟨p,hp⟩ := (show (G.induce (C : Set V)).Connected from conn).exists_walk_length_eq_dist x z
  rw [← hp]
  clear hp
  induction p with
  | nil => simp
  | @cons x y z h p ih =>
    rw [Walk.length_cons]
    have := lip x.val y.val h
    omega

variable [Fintype V]

/-- **Two-step counting for a marked path.** The root lies on `R`. After
at most `D` first moves there are at most `K` options at each step. A path
of `n+1` steps needs `n+2` distinct marked vertices. -/
theorem prob_path_le (nb : ∀ x y, y ∈ N x ↔ G.Adj x y ∨ y = x)
    (first : ∀ x, (N x \ {x}).card ≤ D) (step : ∀ x, ∀ y ∈ N x, (N y \ N x).card ≤ K)
    (R : Finset V) (f : V → ℕ) (lip : ∀ x y, G.Adj x y → f y ≤ f x + 1)
    {w : Finset V → ℝ} {p : ℝ} (hp : 0 ≤ p) (noise : IsLocalStochastic w (fun _ => p))
    (bad : Finset V → Prop) [DecidablePred bad]
    (witness : ∀ F, bad F → ∃ C ⊆ F, G.IsConnectedFinset C ∧
      ∃ x ∈ C, x ∈ R ∧ ∃ z ∈ C, f x + (n + 1) ≤ f z) :
    ∑ F with bad F, w F ≤ R.card * (D : ℝ) * p ^ 2 * (K * p) ^ n := by
  classical
  let A := (R.biUnion fun x => paths N x {x} (n + 1)).filter fun S => S.card = n + 2
  have hc : A.card ≤ R.card * (D * K ^ n) := by
    refine (card_filter_le _ _).trans ?_
    apply card_biUnion_le_card_mul
    intro x _
    exact (card_paths N step n x {x}).trans (Nat.mul_le_mul_right _ (first x))
  have sub : univ.filter bad ⊆ A.biUnion (fun S => univ.filter fun F => S ⊆ F) := by
    intro F hF
    obtain ⟨C,hC,conn,x,hx,hr,z,hz,hf⟩ := witness F (mem_filter.mp hF).2
    have hd := dist_bound conn f lip ⟨x,hx⟩ ⟨z,hz⟩
    obtain ⟨S,hs,sub,size,-⟩ := extract N nb conn ⟨z,hz⟩ (n + 1) ⟨x,hx⟩ {x}
      (by dsimp at hd ⊢; omega) (fun y hy => by
        rw [show y = ⟨x,hx⟩ from Subtype.ext (mem_singleton.mp hy)])
    exact mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,hr,hs⟩,size⟩,
      mem_filter.mpr ⟨mem_univ _,sub.trans hC⟩⟩
  refine (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => noise.nonneg _).trans
    ((sum_biUnion_le_sum_of_nonneg _ _ _ noise.nonneg).trans ?_)
  calc
    _ ≤ ∑ _S ∈ A, p ^ (n + 2) := by
      refine sum_le_sum fun S hS => (noise.sum_superset_le S).trans_eq ?_
      rw [prod_const, (mem_filter.mp hS).2]
    _ ≤ ↑(R.card * (D * K ^ n)) * p ^ (n + 2) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
    _ = _ := by push_cast; rw [mul_pow, pow_add]; ring

end SimpleGraph.SitePaths
