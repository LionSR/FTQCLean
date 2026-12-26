/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explanations of errors in an eroding dynamics

A combinatorial form of the proof of Toom's theorem by P. Berman, J. Simon and P. Gács (P. Gács,
arXiv:2105.05968, Sections 2 and 3). A set of points of space changes in time. Every point at the
time `s + 1` that is not a noise point has *excuses* at the time `s`, one for each of finitely many
functions `ℓ i`, and the sum of the values of the functions improves by at least one unit.

* `Reg.glue`: two regions with explanations, no common noise point and a link have an explanation.
* `System.reg_cluster`: **every cluster of points has an explanation**: a closed walk in space-time
  through given points `u i` of the cluster that visits `n` different noise points, such that
  `lam * length + β ∑ ℓ i (u i) ≤ α (n - 1)`.

## Differences to the source

Trees and spanned sets are replaced by closed walks that are glued one after the other, and the
number and the kind of the functions are arbitrary: they need not be linear, and their sum only has
to be at most zero. So the statement can be used for lattices with different types of vertices.
-/

open Finset

namespace SweepRule

variable {P ι : Type} {G : SimpleGraph P}

/-! ### Closed walks -/

/-- A closed walk can be extended by an edge at one of its points. -/
theorem exists_closed_cons {a u v : P} (w : G.Walk a a) (hu : u ∈ w.support) (h : G.Adj u v) :
    ∃ (b : P) (w' : G.Walk b b), w'.length = w.length + 2 ∧ v ∈ w'.support ∧
      ∀ x ∈ w.support, x ∈ w'.support := by
  classical
  refine ⟨a, (w.takeUntil u hu).append
    (.cons h (.cons h.symm (w.dropUntil u hu))), ?_, ?_, fun x hx => ?_⟩
  · have := congrArg SimpleGraph.Walk.length (w.take_spec hu)
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons] at this ⊢
    omega
  · simp [SimpleGraph.Walk.mem_support_append_iff]
  · rw [← w.take_spec hu, SimpleGraph.Walk.mem_support_append_iff] at hx
    simp only [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_cons,
      List.mem_cons]
    tauto

/-- Two closed walks with an edge between them. -/
theorem exists_closed_join {a b u v : P} (w : G.Walk a a) (w' : G.Walk b b) (hu : u ∈ w.support)
    (hv : v ∈ w'.support) (h : G.Adj u v) :
    ∃ (c : P) (q : G.Walk c c), q.length = w.length + w'.length + 2 ∧
      (∀ x ∈ w.support, x ∈ q.support) ∧ ∀ x ∈ w'.support, x ∈ q.support := by
  classical
  refine ⟨a, (w.takeUntil u hu).append (.cons h ((w'.dropUntil v hv).append
    ((w'.takeUntil v hv).append (.cons h.symm (w.dropUntil u hu))))), ?_, fun x hx => ?_,
      fun x hx => ?_⟩
  · have h1 := congrArg SimpleGraph.Walk.length (w.take_spec hu)
    have h2 := congrArg SimpleGraph.Walk.length (w'.take_spec hv)
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons] at h1 h2 ⊢
    omega
  · rw [← w.take_spec hu, SimpleGraph.Walk.mem_support_append_iff] at hx
    simp only [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_cons,
      List.mem_cons]
    tauto
  · rw [← w'.take_spec hv, SimpleGraph.Walk.mem_support_append_iff] at hx
    simp only [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_cons,
      List.mem_cons]
    tauto

/-- A closed walk can be extended by several edges. -/
theorem exists_closed_arrows {u v : ι → P} (h : ∀ i, G.Adj (u i) (v i)) (I : Finset ι) {a : P}
    (w : G.Walk a a) (hu : ∀ i, u i ∈ w.support) :
    ∃ (b : P) (q : G.Walk b b), q.length = w.length + 2 * #I ∧ (∀ i ∈ I, v i ∈ q.support) ∧
      ∀ x ∈ w.support, x ∈ q.support := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨a, w, by simp, by simp, fun _ hx => hx⟩
  | insert i I hi ih =>
    obtain ⟨b, q, h1, h2, h3⟩ := ih
    obtain ⟨c, q', h1', h2', h3'⟩ := exists_closed_cons q (h3 _ (hu i)) (h i)
    refine ⟨c, q', by rw [h1', h1, card_insert_of_notMem hi]; ring, fun j hj => ?_,
      fun x hx => h3' x (h3 x hx)⟩
    rcases mem_insert.1 hj with rfl | hj
    exacts [h2', h3' _ (h2 j hj)]

/-! ### Regions with explanations -/

variable [Fintype ι]

/-- The region `R` has explanations with noise points in `B`: for all points `u i` of `R` there is a
closed walk through them that visits enough different points of `B`. -/
def Reg (G : SimpleGraph P) (ℓ : ι → P → ℤ) (lam α β : ℤ) (R B : Set P) : Prop :=
  ∀ u : ι → P, (∀ i, u i ∈ R) → ∃ (a : P) (w : G.Walk a a) (F : Finset P),
    (∀ i, u i ∈ w.support) ∧ (∀ x ∈ F, x ∈ w.support ∧ x ∈ B) ∧ F.Nonempty ∧
      lam * w.length + β * ∑ i, ℓ i (u i) ≤ α * (#F - 1)

variable {ℓ : ι → P → ℤ} {lam α β φ : ℤ} {R R' B B' : Set P}

theorem Reg.mono (h : Reg G ℓ lam α β R B) (hR : R' ⊆ R) (hB : B ⊆ B') : Reg G ℓ lam α β R' B' :=
  fun u hu => by
    obtain ⟨a, w, F, h1, h2, h3⟩ := h u fun i => hR (hu i)
    exact ⟨a, w, F, h1, fun x hx => ⟨(h2 x hx).1, hB (h2 x hx).2⟩, h3⟩

/-- One noise point explains itself. -/
theorem Reg.single (hβ : 0 ≤ β) {x : P} (hx : ∑ i, ℓ i x ≤ 0) (hB : x ∈ B) :
    Reg G ℓ lam α β {x} B := fun u hu => by
  have hu' : u = fun _ => x := funext hu
  subst hu'
  refine ⟨x, .nil, {x}, by simp, by simpa using hB, singleton_nonempty _, ?_⟩
  simpa using mul_nonpos_of_nonneg_of_nonpos hβ hx

/-- The cost of a link between `a` and `b` is at most `φ`. -/
def LinkCost (ℓ : ι → P → ℤ) (φ : ℤ) (a b : P) : Prop :=
  ∀ I : ι → Prop, [DecidablePred I] → -φ ≤ ∑ i, if I i then ℓ i b else ℓ i a

/-- **Gluing.** Two regions with different noise points and a link between them. -/
theorem Reg.glue (h : Reg G ℓ lam α β R B) (h' : Reg G ℓ lam α β R' B') (hB : Disjoint B B')
    (hβ : 0 ≤ β) (hα : 2 * lam + β * φ ≤ α) {a b : P} (ha : a ∈ R) (hb : b ∈ R') (hab : G.Adj a b)
    (hφ : LinkCost ℓ φ a b) : Reg G ℓ lam α β (R ∪ R') (B ∪ B') := by
  classical
  intro u hu
  by_cases h1 : ∀ i, u i ∈ R
  · exact h.mono subset_rfl Set.subset_union_left u h1
  by_cases h2 : ∀ i, u i ∈ R'
  · exact h'.mono subset_rfl Set.subset_union_right u h2
  push Not at h1 h2
  obtain ⟨i₁, hi₁⟩ := h1
  obtain ⟨i₂, hi₂⟩ := h2
  have hi₂' : u i₂ ∈ R := (hu i₂).resolve_right hi₂
  obtain ⟨c, w, F, e1, e2, e3, e4⟩ := h (fun i => if u i ∈ R then u i else a) fun i => by
    split_ifs with hi
    exacts [hi, ha]
  obtain ⟨c', w', F', e1', e2', e3', e4'⟩ := h' (fun i => if u i ∈ R then b else u i) fun i => by
    split_ifs with hi
    exacts [hb, (hu i).resolve_left hi]
  have hau : a ∈ w.support := by simpa [hi₁] using e1 i₁
  have hbu : b ∈ w'.support := by simpa [hi₂'] using e1' i₂
  obtain ⟨d, q, q1, q2, q3⟩ := exists_closed_join w w' hau hbu hab
  have hdis : Disjoint F F' := Finset.disjoint_left.2 fun x hx hx' =>
    Set.disjoint_left.1 hB (e2 x hx).2 (e2' x hx').2
  refine ⟨d, q, F ∪ F', fun i => ?_, fun x hx => ?_, e3.mono subset_union_left, ?_⟩
  · by_cases hi : u i ∈ R
    · exact q2 _ (by simpa [hi] using e1 i)
    · exact q3 _ (by simpa [hi] using e1' i)
  · rcases mem_union.1 hx with hx | hx
    exacts [⟨q2 _ (e2 x hx).1, .inl (e2 x hx).2⟩, ⟨q3 _ (e2' x hx).1, .inr (e2' x hx).2⟩]
  · have hsum : ∑ i, ℓ i (if u i ∈ R then u i else a) + ∑ i, ℓ i (if u i ∈ R then b else u i) =
        ∑ i, ℓ i (u i) + ∑ i, if u i ∈ R then ℓ i b else ℓ i a := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    have hc := mul_le_mul_of_nonneg_left (hφ fun i => u i ∈ R) hβ
    have hs := congrArg (β * ·) hsum
    simp only [mul_add] at hs
    rw [card_union_of_disjoint hdis, q1]
    push_cast
    linarith

/-! ### Systems with excuses -/

/-- A set of points that changes in time, with excuses. -/
structure System (V ι : Type) [Fintype ι] where
  /-- The points at every time. -/
  occ : ℕ → Set V
  /-- The noise points at every time. -/
  noise : ℕ → Set V
  /-- The excuses at the time `s` of a point at the time `s + 1`. -/
  exc : ℕ → V → ι → V
  occ_zero : occ 0 ⊆ noise 0
  exc_mem : ∀ s x i, x ∈ occ (s + 1) → x ∉ noise (s + 1) → exc s x i ∈ occ s

namespace System

variable {V : Type} (Y : System V ι)

/-- A point that is not a noise point. -/
def Alive (s : ℕ) (x : V) : Prop := x ∈ Y.occ s ∧ x ∉ Y.noise s

/-- Points of the same time are connected if they are linked through common excuses in the past. -/
def Conn : ℕ → V → V → Prop
  | 0 => Eq
  | s + 1 => Relation.ReflTransGen fun x y => Y.Alive (s + 1) x ∧ Y.Alive (s + 1) y ∧
      ∃ i j, Conn s (Y.exc s x i) (Y.exc s y j)

/-- The points of space-time in the past of a point. -/
def past : ℕ → V → Set (ℕ × V)
  | 0, x => {(0, x)}
  | s + 1, x => {z | z = (s + 1, x) ∨ Y.Alive (s + 1) x ∧
      ∃ i e, Y.Conn s (Y.exc s x i) e ∧ z ∈ past s e}

/-- The cluster of a point, as a set in space-time. -/
def cluster (s : ℕ) (x : V) : Set (ℕ × V) := {z | z.1 = s ∧ Y.Conn s x z.2}

/-- The past of a cluster. -/
def below (s : ℕ) (x : V) : Set (ℕ × V) := {z | ∃ y, Y.Conn s x y ∧ z ∈ Y.past s y}

/-- The noise points in the past of a cluster. -/
def noiseBelow (s : ℕ) (x : V) : Set (ℕ × V) := {z ∈ Y.below s x | z.2 ∈ Y.noise z.1}

variable {Y}

theorem conn_refl (s : ℕ) (x : V) : Y.Conn s x x := by
  cases s
  exacts [rfl, .refl]

theorem Conn.symm {s : ℕ} {x y : V} (h : Y.Conn s x y) : Y.Conn s y x := by
  induction s generalizing x y with
  | zero => exact Eq.symm h
  | succ s ih =>
    induction h with
    | refl => exact .refl
    | tail _ hbc ih' =>
      obtain ⟨h1, h2, i, j, h3⟩ := hbc
      exact .head ⟨h2, h1, j, i, ih h3⟩ ih'

theorem Conn.trans {s : ℕ} {x y z : V} (h : Y.Conn s x y) (h' : Y.Conn s y z) :
    Y.Conn s x z := by
  cases s
  exacts [Eq.trans h h', Relation.ReflTransGen.trans h h']

theorem time_le_of_mem_past : ∀ {s : ℕ} {x : V} {z : ℕ × V}, z ∈ Y.past s x → z.1 ≤ s
  | 0, _, _, h => by rw [show _ = _ from h]
  | s + 1, _, _, h => by
      rcases h with rfl | ⟨-, i, e, -, h⟩
      exacts [le_rfl, (time_le_of_mem_past h).trans s.le_succ]

/-- **Points with a common past are connected.** -/
theorem conn_of_mem_past : ∀ {s : ℕ} {x y : V} {z : ℕ × V}, z ∈ Y.past s x → z ∈ Y.past s y →
    Y.Conn s x y
  | 0, _, _, _, h, h' => (Prod.ext_iff.1 ((show _ = _ from h).symm.trans h')).2
  | s + 1, x, y, z, h, h' => by
      rcases h with rfl | ⟨hx, i, e, h1, h2⟩
      · rcases h' with h' | ⟨-, j, e', -, h2'⟩
        · rw [show x = y from (Prod.ext_iff.1 h').2]
          exact conn_refl _ _
        · exact absurd (time_le_of_mem_past h2') (by simp)
      · rcases h' with rfl | ⟨hy, j, e', h1', h2'⟩
        · exact absurd (time_le_of_mem_past h2) (by simp)
        · exact Relation.ReflTransGen.single
            ⟨hx, hy, i, j, h1.trans ((conn_of_mem_past h2 h2').trans h1'.symm)⟩

theorem disjoint_noiseBelow {s : ℕ} {x y : V} (h : ¬ Y.Conn s x y) :
    Disjoint (Y.noiseBelow s x) (Y.noiseBelow s y) := by
  refine Set.disjoint_left.2 ?_
  rintro z ⟨⟨a, ha, ha'⟩, -⟩ ⟨⟨b, hb, hb'⟩, -⟩
  exact h (ha.trans ((conn_of_mem_past ha' hb').trans hb.symm))

theorem eq_of_conn_noise {s : ℕ} {x y : V} (hx : x ∈ Y.noise s) (h : Y.Conn s x y) : y = x := by
  cases s with
  | zero => exact Eq.symm h
  | succ s =>
    rcases Relation.ReflTransGen.cases_head h with h | ⟨c, hc, -⟩
    exacts [h.symm, absurd hx hc.1.2]

theorem occ_of_conn {s : ℕ} {x y : V} (hx : x ∈ Y.occ s) (h : Y.Conn s x y) : y ∈ Y.occ s := by
  cases s with
  | zero => exact (show x = y from h) ▸ hx
  | succ s =>
    rcases Relation.ReflTransGen.cases_tail h with h | ⟨c, -, hc⟩
    exacts [h ▸ hx, hc.2.1.1]

/-! ### Explanations of clusters -/

/-- The conditions on the graph and on the functions `ℓ i` for the step from `s` to `s + 1`. The
functions may be different for different steps. -/
structure Explains (Y : System V ι) (G : SimpleGraph (ℕ × V)) (ℓ : ι → V → ℤ) (φ : ℤ) (s : ℕ) :
    Prop where
  sum_nonpos : ∀ x, ∑ i, ℓ i x ≤ 0
  arrow : ∀ x i, Y.Alive (s + 1) x → G.Adj (s, Y.exc s x i) (s + 1, x)
  fork : ∀ x i j, Y.Alive (s + 1) x → Y.exc s x i ≠ Y.exc s x j →
    G.Adj (s, Y.exc s x i) (s, Y.exc s x j)
  cost : ∀ x i j, Y.Alive (s + 1) x →
    LinkCost (fun k z => ℓ k z.2) φ (s, Y.exc s x i) (s, Y.exc s x j)
  progress : ∀ (u : ι → V), (∀ i, Y.Alive (s + 1) (u i)) →
    ∑ i, ℓ i (u i) + 1 ≤ ∑ i, ℓ i (Y.exc s (u i) i)

/-- A union of clusters with explanations. -/
def Cover (Y : System V ι) (G : SimpleGraph (ℕ × V)) (ℓ : ι → V → ℤ) (lam α β : ℤ) (s : ℕ)
    (X : Set V) : Prop :=
  Reg G (fun k z => ℓ k z.2) lam α β (⋃ e ∈ X, Y.cluster s e) (⋃ e ∈ X, Y.noiseBelow s e)

variable {G : SimpleGraph (ℕ × V)} {ℓ : ι → V → ℤ}

theorem mem_cluster_self (s : ℕ) (x : V) : (s, x) ∈ Y.cluster s x := ⟨rfl, conn_refl s x⟩

theorem cluster_subset {s : ℕ} {x y : V} (h : Y.Conn s x y) : Y.cluster s y ⊆ Y.cluster s x :=
  fun _ hz => ⟨hz.1, h.trans hz.2⟩

/-- One more cluster, with a link to the others. -/
theorem Cover.insert {s : ℕ} {X : Set V} (h : Y.Cover G ℓ lam α β s X) (hβ : 0 ≤ β)
    (hα : 2 * lam + β * φ ≤ α) {x e : V} (hx : (s, x) ∈ ⋃ e ∈ X, Y.cluster s e)
    (he : Reg G (fun k z => ℓ k z.2) lam α β (Y.cluster s e) (Y.noiseBelow s e))
    (hxe : x = e ∨ G.Adj (s, x) (s, e) ∧ LinkCost (fun k z => ℓ k z.2) φ (s, x) (s, e)) :
    Y.Cover G ℓ lam α β s (Insert.insert e X) := by
  by_cases hc : ∃ f ∈ X, Y.Conn s f e
  · obtain ⟨f, hf, hfe⟩ := hc
    refine Reg.mono h ?_ (Set.biUnion_mono (Set.subset_insert _ _) fun _ _ => subset_rfl)
    rw [Set.biUnion_insert]
    exact Set.union_subset ((cluster_subset hfe).trans (Set.subset_biUnion_of_mem hf)) subset_rfl
  · push Not at hc
    rcases hxe with rfl | ⟨hadj, hcost⟩
    · obtain ⟨f, hf, hfx⟩ := Set.mem_iUnion₂.1 hx
      exact absurd hfx.2 (hc f hf)
    · unfold Cover
      rw [Set.biUnion_insert, Set.biUnion_insert, Set.union_comm, Set.union_comm (Y.noiseBelow s e)]
      refine Reg.glue h he ?_ hβ hα hx (mem_cluster_self s e) hadj hcost
      exact Set.disjoint_iUnion₂_left.2 fun f hf => disjoint_noiseBelow (hc f hf)

/-- A union of clusters of excuses of points in the cluster of `x`. -/
structure Good (Y : System V ι) (G : SimpleGraph (ℕ × V)) (ℓ : ι → V → ℤ) (lam α β : ℤ) (s : ℕ)
    (x : V) (X : Set V) : Prop where
  cover : Y.Cover G ℓ lam α β s X
  mem : ∀ e ∈ X, ∃ y i, Y.Conn (s + 1) x y ∧ Y.Alive (s + 1) y ∧ e = Y.exc s y i

/-- All excuses of a point can be added if one of them is there. -/
theorem Good.add {s : ℕ} (hE : Y.Explains G ℓ φ s) (hβ : 0 ≤ β) (hα : 2 * lam + β * φ ≤ α) {x y : V}
    (ih : ∀ e ∈ Y.occ s, Reg G (fun k z => ℓ k z.2) lam α β (Y.cluster s e) (Y.noiseBelow s e))
    {X : Set V} (hX : Y.Good G ℓ lam α β s x X) (hy : Y.Alive (s + 1) y) (hxy : Y.Conn (s + 1) x y)
    {j : ι} (hj : (s, Y.exc s y j) ∈ ⋃ e ∈ X, Y.cluster s e) :
    ∃ X', X ⊆ X' ∧ Y.Good G ℓ lam α β s x X' ∧ ∀ i, Y.exc s y i ∈ X' := by
  classical
  have key : ∀ I : Finset ι, ∃ X', X ⊆ X' ∧ Y.Good G ℓ lam α β s x X' ∧
      ∀ i ∈ I, Y.exc s y i ∈ X' := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact ⟨X, subset_rfl, hX, by simp⟩
    | insert i I hi ih' =>
      obtain ⟨X', h1, h2, h3⟩ := ih'
      refine ⟨Insert.insert (Y.exc s y i) X', h1.trans (Set.subset_insert _ _),
        ⟨h2.cover.insert hβ hα (Set.biUnion_mono h1 (fun _ _ => subset_rfl) hj)
          (ih _ (Y.exc_mem s y i hy.1 hy.2)) ?_, ?_⟩, ?_⟩
      · by_cases h : Y.exc s y j = Y.exc s y i
        · exact .inl h
        · exact .inr ⟨hE.fork y j i hy h, hE.cost y j i hy⟩
      · rintro e (rfl | he)
        exacts [⟨y, i, hxy, hy, rfl⟩, h2.mem e he]
      · intro k hk
        rcases mem_insert.1 hk with rfl | hk
        exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ (h3 k hk)]
  obtain ⟨X', h1, h2, h3⟩ := key univ
  exact ⟨X', h1, h2, fun i => h3 i (mem_univ i)⟩

/-- A noise point is its own explanation. -/
theorem reg_noise (hβ : 0 ≤ β) (hℓ : ∀ x, ∑ i, ℓ i x ≤ 0) {s : ℕ} {x : V} (hx : x ∈ Y.noise s) :
    Reg G (fun k z => ℓ k z.2) lam α β (Y.cluster s x) (Y.noiseBelow s x) := by
  refine Reg.mono (Reg.single hβ (x := (s, x)) (hℓ x) rfl) ?_
    (Set.singleton_subset_iff.2 ⟨⟨x, conn_refl s x, ?_⟩, hx⟩)
  · rintro ⟨t, y⟩ ⟨rfl, h⟩
    exact Prod.ext rfl (eq_of_conn_noise hx h)
  · cases s
    exacts [rfl, .inl rfl]

/-- There is a closed walk with enough noise points for the values of the functions at `v`. -/
def Short (Y : System V ι) (G : SimpleGraph (ℕ × V)) (ℓ : ι → V → ℤ) (lam α β : ℤ) (v : ι → V) :
    Prop :=
  ∃ (a : ℕ × V) (w : G.Walk a a) (F : Finset (ℕ × V)),
    (∀ x ∈ F, x ∈ w.support ∧ x.2 ∈ Y.noise x.1) ∧ F.Nonempty ∧
      lam * w.length + β * ∑ i, ℓ i (v i) ≤ α * (#F - 1)

/-- **One step.** If the clusters at the time `s` have explanations, so have those at the time
`s + 1`. The constant `α` may become smaller, `α'`, if the sets of noise points are not too
large. -/
theorem reg_succ_drop [Nonempty ι] {s : ℕ} {α' : ℤ} (hE : Y.Explains G ℓ φ s) (hβ0 : 0 ≤ β)
    (hα : 2 * lam + β * φ ≤ α)
    (ih : ∀ x ∈ Y.occ s, Reg G (fun k z => ℓ k z.2) lam α β (Y.cluster s x) (Y.noiseBelow s x))
    (hdrop : ∀ v : ι → V, (∀ σ : ι → ι, Y.Short G ℓ lam α β fun i => v (σ i)) →
      ∀ (a : ℕ × V) (w : G.Walk a a) (F : Finset (ℕ × V)),
        (∀ x ∈ F, x ∈ w.support ∧ x.2 ∈ Y.noise x.1) → F.Nonempty →
          lam * w.length + β * ∑ i, ℓ i (v i) ≤ α * (#F - 1) →
            2 * lam * Fintype.card ι + (α - α') * (#F - 1) ≤ β) {x : V}
    (hx : x ∈ Y.occ (s + 1)) :
    Reg G (fun k z => ℓ k z.2) lam α' β (Y.cluster (s + 1) x) (Y.noiseBelow (s + 1) x) := by
  classical
  by_cases hn : x ∈ Y.noise (s + 1)
  · exact reg_noise hβ0 hE.sum_nonpos hn
  have hxa : Y.Alive (s + 1) x := ⟨hx, hn⟩
  -- the excuses of `x`
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h0 : Y.Good G ℓ lam α β s x {Y.exc s x i₀} := by
    refine ⟨?_, fun e he => ⟨x, i₀, conn_refl _ _, hxa, he⟩⟩
    unfold Cover
    rw [Set.biUnion_singleton, Set.biUnion_singleton]
    exact ih _ (Y.exc_mem s x i₀ hx hn)
  obtain ⟨X₀, -, h1, h2⟩ := h0.add hE hβ0 hα ih hxa (conn_refl _ _) (j := i₀)
    (Set.mem_biUnion rfl (mem_cluster_self _ _))
  -- the excuses of a point of the cluster
  have hpath : ∀ y, Y.Conn (s + 1) x y → ∀ X, X₀ ⊆ X → Y.Good G ℓ lam α β s x X →
      Y.Alive (s + 1) y ∧ ∃ X', X ⊆ X' ∧ Y.Good G ℓ lam α β s x X' ∧ ∀ i, Y.exc s y i ∈ X' := by
    intro y hy
    induction hy with
    | refl => exact fun X hX h => ⟨hxa, X, subset_rfl, h, fun i => hX (h2 i)⟩
    | tail hab hbc ih' =>
      intro X hX h
      obtain ⟨-, X', h3, h4, h5⟩ := ih' X hX h
      obtain ⟨hb, hc, i, j, hij⟩ := hbc
      obtain ⟨X'', h6, h7, h8⟩ := h4.add hE hβ0 hα ih hc
        (Relation.ReflTransGen.tail hab ⟨hb, hc, i, j, hij⟩) (j := j)
        (Set.mem_biUnion (h5 i) ⟨rfl, hij⟩)
      exact ⟨hc, X'', h3.trans h6, h7, h8⟩
  intro u hu
  have hu1 : ∀ i, (u i).1 = s + 1 := fun i => (hu i).1
  have hall : ∀ I : Finset ι, ∃ X, X₀ ⊆ X ∧ Y.Good G ℓ lam α β s x X ∧
      ∀ i ∈ I, ∀ j, Y.exc s (u i).2 j ∈ X := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact ⟨X₀, subset_rfl, h1, by simp⟩
    | insert i I hi ih' =>
      obtain ⟨X, h3, h4, h5⟩ := ih'
      obtain ⟨-, X', h6, h7, h8⟩ := hpath _ (hu i).2 X h3 h4
      refine ⟨X', h3.trans h6, h7, fun k hk => ?_⟩
      rcases mem_insert.1 hk with rfl | hk
      exacts [h8, fun j => h6 (h5 k hk j)]
  obtain ⟨X, -, h4, h5⟩ := hall univ
  have halive : ∀ i, Y.Alive (s + 1) (u i).2 := fun i => (hpath _ (hu i).2 X₀ subset_rfl h1).1
  have hcov : ∀ {z}, (z ∈ ⋃ e ∈ X, Y.noiseBelow s e) → z.2 ∈ Y.noise z.1 := fun hz => by
    obtain ⟨e, -, hz⟩ := Set.mem_iUnion₂.1 hz
    exact hz.2
  obtain ⟨a, w, F, e1, e2, e3, e4⟩ := h4.cover (fun i => (s, Y.exc s (u i).2 i)) fun i =>
    Set.mem_biUnion (h5 i (mem_univ i) i) (mem_cluster_self _ _)
  have hd := hdrop (fun i => Y.exc s (u i).2 i) (fun σ => by
    obtain ⟨a, w, F, -, e2, e3, e4⟩ := h4.cover (fun i => (s, Y.exc s (u (σ i)).2 (σ i))) fun i =>
      Set.mem_biUnion (h5 (σ i) (mem_univ _) (σ i)) (mem_cluster_self _ _)
    exact ⟨a, w, F, fun x hx => ⟨(e2 x hx).1, hcov (e2 x hx).2⟩, e3, e4⟩) a w F
    (fun x hx => ⟨(e2 x hx).1, hcov (e2 x hx).2⟩) e3 e4
  obtain ⟨b, q, q1, q2, q3⟩ := exists_closed_arrows
    (fun i => hE.arrow (u i).2 i (halive i)) univ w e1
  refine ⟨b, q, F, fun i => ?_, fun z hz => ⟨q3 z (e2 z hz).1, ?_⟩, e3, ?_⟩
  · have : u i = (s + 1, (u i).2) := Prod.ext (hu1 i) rfl
    rw [this]
    exact q2 i (mem_univ i)
  · obtain ⟨e, he, ⟨f, hf, hz1⟩, hz2⟩ := Set.mem_iUnion₂.1 (e2 z hz).2
    obtain ⟨y, i, hy, hya, rfl⟩ := h4.mem e he
    exact ⟨⟨y, hy, .inr ⟨hya, i, f, hf, hz1⟩⟩, hz2⟩
  · have hp := mul_le_mul_of_nonneg_left (hE.progress (fun i => (u i).2) halive) hβ0
    rw [q1, card_univ]
    push_cast
    linarith

/-- One step with the same constant. -/
theorem reg_succ [Nonempty ι] {s : ℕ} (hE : Y.Explains G ℓ φ s) (hlam : 0 ≤ lam)
    (hβ : 2 * lam * (Fintype.card ι : ℤ) ≤ β) (hα : 2 * lam + β * φ ≤ α)
    (ih : ∀ x ∈ Y.occ s, Reg G (fun k z => ℓ k z.2) lam α β (Y.cluster s x) (Y.noiseBelow s x))
    {x : V} (hx : x ∈ Y.occ (s + 1)) :
    Reg G (fun k z => ℓ k z.2) lam α β (Y.cluster (s + 1) x) (Y.noiseBelow (s + 1) x) :=
  reg_succ_drop hE (le_trans (by positivity) hβ) hα ih
    (fun _ _ _ _ _ _ _ _ => by rwa [sub_self, zero_mul, add_zero]) hx

/-- **Explanations.** For points `u i` in the cluster of a point there is a closed walk in
space-time through them that visits `n ≥ 1` different noise points in the past of the cluster, and
`lam * length + β ∑ ℓ i (u i) ≤ α (n - 1)`. -/
theorem reg_cluster [Nonempty ι] (hE : ∀ s, Y.Explains G ℓ φ s)
    (hlam : 0 ≤ lam)
    (hβ : 2 * lam * (Fintype.card ι : ℤ) ≤ β) (hα : 2 * lam + β * φ ≤ α) (s : ℕ) :
    ∀ x ∈ Y.occ s, Reg G (fun k z => ℓ k z.2) lam α β (Y.cluster s x) (Y.noiseBelow s x) := by
  induction s with
  | zero => exact fun x hx =>
      reg_noise (le_trans (by positivity) hβ) (hE 0).sum_nonpos (Y.occ_zero hx)
  | succ s ih => exact fun x hx => reg_succ (hE s) hlam hβ hα ih hx

end System

end SweepRule
