/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.GateCost
import FTQCLean.FT.Decoding.UnionFind.Locality

/-!
# Union-find growth by a small Boolean circuit

A detector graph without open vertices, and syndromes such that all half-edges grown in `n` rounds
lie in a set `W` of vertices. Then the correction of an edge after `n` rounds of union-find growth
(`UnionFind.corrAt`) is computed from the syndrome bits in `W` by a circuit whose size is a
polynomial in the number `N` of vertices of `W`, the number `P` of half-edges inside `W` and `n`, if
the degree is bounded (`cost_corrAt`).

The circuit finds in every round which vertices are joined by at most `k ≤ N` grown edges, and the
parities of the clusters. At the end it finds the root of every cluster, the distances to the root,
the breadth-first forest and the subtree parities.
-/

open Finset Peeling

namespace UnionFind

open ClusterAutomaton Automaton

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O] {num : V → ℕ}

/-- There is a path of at most `k` edges of `X` from `u` to `v`. -/
def JoinedIn (ends : E → V × V) (X : Finset E) (k : ℕ) (u v : V) : Prop :=
  ∃ w : (LabelledCycles.graph ends X).Walk u v, w.length ≤ k

/-- The half-edges between vertices of `W`. -/
def inner (ends : E → V × V) (W : Finset V) : Finset (E × Bool) :=
  univ.filter fun h => endOf ends h ∈ W ∧ endOf ends (mirror h) ∈ W

/-- All edges of `X` have their ends in `W`. -/
def Inside (ends : E → V × V) (W : Finset V) (X : Finset E) : Prop :=
  ∀ h : E × Bool, h.1 ∈ X → endOf ends h ∈ W

section Joined

variable {W : Finset V} {X : Finset E}

omit [Fintype V] [DecidableEq E] in
theorem Inside.mem_inner (hX : Inside ends W X) {h : E × Bool} (hh : h.1 ∈ X) :
    h ∈ inner ends W := mem_filter.2 ⟨mem_univ _, hX h hh, hX (mirror h) hh⟩

omit [Fintype V] [DecidableEq E] in
theorem joinedIn_succ (hX : Inside ends W X) (k : ℕ) (u v : V) : JoinedIn ends X (k + 1) u v ↔
    JoinedIn ends X k u v ∨ ∃ h ∈ (inner ends W).filter (fun h => endOf ends h = v),
      h.1 ∈ X ∧ JoinedIn ends X k u (endOf ends (mirror h)) := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨p, hp⟩ : ∃ p : (LabelledCycles.graph ends X).Walk v u, p.length ≤ k + 1 :=
      ⟨w.reverse, by rwa [SimpleGraph.Walk.length_reverse]⟩
    cases p with
    | nil => exact Or.inl ⟨.nil, Nat.zero_le _⟩
    | cons hadj p =>
      obtain ⟨h, hh, h1, h2⟩ := exists_half_of_adj hadj.symm
      refine Or.inr ⟨h, mem_filter.2 ⟨hX.mem_inner hh, h1⟩, hh, ?_⟩
      rw [h2]
      rw [SimpleGraph.Walk.length_cons] at hp
      exact ⟨p.reverse, by rw [SimpleGraph.Walk.length_reverse]; omega⟩
  · rintro (⟨w, hw⟩ | ⟨h, hh, hhX, w, hw⟩)
    · exact ⟨w, by omega⟩
    · obtain rfl := (mem_filter.1 hh).2
      by_cases heq : endOf ends (mirror h) = endOf ends h
      · rw [← heq]; exact ⟨w, by omega⟩
      · have hadj : (LabelledCycles.graph ends X).Adj (endOf ends (mirror h)) (endOf ends h) := by
          refine ⟨heq, h.1, hhX, ?_⟩
          obtain ⟨e, b⟩ := h
          cases b
          · exact Sym2.eq_swap
          · rfl
        exact ⟨w.concat hadj, by rw [SimpleGraph.Walk.length_concat]; omega⟩

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem mem_of_reachable (hX : Inside ends W X) {u v : V} (hu : u ∈ W)
    (h : (LabelledCycles.graph ends X).Reachable u v) : v ∈ W := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact hu
  | cons hadj _ ih =>
    obtain ⟨g, hg, h1, -⟩ := exists_half_of_adj hadj
    exact ih (h1 ▸ hX g hg)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem reachable_iff_joinedIn (hX : Inside ends W X) {u v : V} (hu : u ∈ W) :
    (LabelledCycles.graph ends X).Reachable u v ↔ JoinedIn ends X #W u v := by
  classical
  refine ⟨fun h => ?_, fun ⟨w, _⟩ => ⟨w⟩⟩
  obtain ⟨w⟩ := h
  have hp := w.toPath.property
  have hsub : w.toPath.val.support.toFinset ⊆ W := fun x hx => by
    rw [List.mem_toFinset] at hx
    exact mem_of_reachable hX hu ⟨w.toPath.val.takeUntil x hx⟩
  have h1 := card_le_card hsub
  rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support] at h1
  exact ⟨w.toPath.val, by omega⟩

end Joined

/-! ### The forest in terms of paths -/

section Forest

variable {W : Finset V} {X : Finset E}

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- A root is a vertex with the least number in its cluster. -/
theorem pot_eq_base_iff (hO : ∀ v, ¬ O v) (v : V) : pot ends O num X v = base O num v ↔
    ∀ u, (LabelledCycles.graph ends X).Reachable v u → num v ≤ num u := by
  have hbase : ∀ u, base O num u = (num u + 1) * (Fintype.card V + 1) := fun u =>
    ite_eq_right (hO u)
  constructor
  · intro h u hu
    have h1 := pot_le (O := O) (num := num) hu.symm
    have h2 := dist_lt_card hu.symm
    rw [h, hbase, hbase] at h1
    by_contra hlt
    have h3 : (num u + 1 + 1) * (Fintype.card V + 1) ≤ (num v + 1) * (Fintype.card V + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [add_mul, one_mul] at h3
    omega
  · intro h
    refine le_antisymm (pot_le_base v) ?_
    obtain ⟨u, hu, hpot⟩ := exists_pot_eq (ends := ends) (O := O) (num := num) (X := X) v
    rw [hpot, hbase, hbase]
    exact (Nat.mul_le_mul_right _ (Nat.succ_le_succ (h u hu.symm))).trans (Nat.le_add_right _ _)

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- Every vertex has a root in its cluster, which determines its label. -/
theorem exists_cycleRoot (v : V) : ∃ r, (LabelledCycles.graph ends X).Reachable r v ∧
    pot ends O num X r = base O num r ∧
      dep ends O num X v = (LabelledCycles.graph ends X).dist r v ∧
        pot ends O num X v = base O num r + (LabelledCycles.graph ends X).dist r v := by
  obtain ⟨r, hr, h1, h2⟩ := exists_dep_eq (ends := ends) (O := O) (num := num) (X := X) v
  refine ⟨r, hr, le_antisymm (pot_le_base r) ?_, h1, h2⟩
  obtain ⟨u, hu, h3⟩ := exists_pot_eq (ends := ends) (O := O) (num := num) (X := X) r
  have h4 := pot_le (O := O) (num := num) (hu.trans hr)
  have h5 : (LabelledCycles.graph ends X).dist u v ≤ (LabelledCycles.graph ends X).dist u r +
      (LabelledCycles.graph ends X).dist r v := by
    obtain ⟨p, hp⟩ := hu.exists_walk_length_eq_dist
    obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
    rw [← hp, ← hq, ← SimpleGraph.Walk.length_append]
    exact SimpleGraph.dist_le _
  omega

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem dep_le_iff (hO : ∀ v, ¬ O v) (hnum : Function.Injective num) (hX : Inside ends W X)
    {v : V} (hv : v ∈ W) (k : ℕ) : dep ends O num X v ≤ k ↔
      ∃ r ∈ W, pot ends O num X r = base O num r ∧ JoinedIn ends X k r v := by
  classical
  obtain ⟨r, hr, h1, h2, -⟩ := exists_cycleRoot (ends := ends) (O := O) (num := num) (X := X) v
  constructor
  · intro h
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    exact ⟨r, mem_of_reachable hX hv hr.symm, h1, p, by omega⟩
  · rintro ⟨r', -, h3, p, hp⟩
    have h4 := (root_unique (ends := ends) (X := X) hnum (hO r) h1
      (mem_cluster.2 (hr.trans p.reachable.symm))).2 h3
    subst h4
    rw [h2]
    exact (SimpleGraph.dist_le p).trans hp

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem pot_succ_iff (hO : ∀ v, ¬ O v) (hnum : Function.Injective num) {h : E × Bool}
    (hh : h.1 ∈ X) :
    pot ends O num X (endOf ends (mirror h)) + 1 = pot ends O num X (endOf ends h) ↔
      dep ends O num X (endOf ends (mirror h)) + 1 = dep ends O num X (endOf ends h) := by
  classical
  refine ⟨dep_of_succ, fun hd => ?_⟩
  obtain ⟨r, hr, h1, h2, h3⟩ := exists_cycleRoot (ends := ends) (O := O) (num := num) (X := X)
    (endOf ends h)
  obtain ⟨r', hr', h1', h2', h3'⟩ := exists_cycleRoot (ends := ends) (O := O) (num := num) (X := X)
    (endOf ends (mirror h))
  have h4 := (root_unique (ends := ends) (X := X) hnum (hO r) h1
    (mem_cluster.2 ((hr.trans (endOf_reachable hh)).trans hr'.symm))).2 h1'
  subst h4
  omega

/-- The subtree parities by iteration. -/
noncomputable def subtree (ends : E → V × V) (O : V → Prop) [DecidablePred O] (num : V → ℕ)
    (W : Finset V) (X : Finset E) (σ : V → F2) : ℕ → V → F2
  | 0, _ => 0
  | k + 1, v => σ v + ∑ h ∈ (inner ends W).filter (fun h => endOf ends h = v),
      bit (tpar ends O num X (endOf ends (mirror h)) = some (mirror h)) *
        subtree ends O num W X σ k (endOf ends (mirror h))

theorem subtree_eq (hO : ∀ v, ¬ O v) (hnum : Function.Injective num) (hX : Inside ends W X)
    (σ : V → F2) (k : ℕ) : ∀ v ∈ W, #W < dep ends O num X v + k →
      subtree ends O num W X σ k v = (fix ends O num X σ).y v := by
  induction k with
  | zero =>
    intro v hv h
    have h1 := (dep_le_iff (num := num) hO hnum hX hv #W).2 (by
      obtain ⟨r, hr, h1, -⟩ := exists_cycleRoot (ends := ends) (O := O) (num := num) (X := X) v
      have hrW := mem_of_reachable hX hv hr.symm
      exact ⟨r, hrW, h1, (reachable_iff_joinedIn hX hrW).1 hr⟩)
    omega
  | succ k ih =>
    intro v hv h
    rw [fix_y (hO v)]
    simp only [subtree]
    congr 1
    have hsub : univ.filter (fun h => endOf ends h = v ∧
        tpar ends O num X (endOf ends (mirror h)) = some (mirror h)) ⊆
          (inner ends W).filter (fun h => endOf ends h = v) := fun g hg => by
      obtain ⟨h1, h2⟩ := (mem_filter.1 hg).2
      exact mem_filter.2 ⟨hX.mem_inner (tpar_some h2).1, h1⟩
    rw [← sum_subset hsub fun g hg hno => ?_]
    · refine sum_congr rfl fun g hg => ?_
      obtain ⟨h1, h2⟩ := (mem_filter.1 hg).2
      rw [bit_true h2, one_mul]
      have h3 := dep_of_succ (tpar_some h2).2.2
      rw [mirror_mirror, h1] at h3
      exact ih _ (mem_filter.1 (mem_filter.1 (hsub hg)).1).2.2 (by omega)
    · rw [bit_false, zero_mul]
      exact fun h2 => hno (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hg).2, h2⟩)

end Forest

/-! ### The circuits -/

section Circuits

variable {α : Type*} {I : Set (BitFn α)} {W : Finset V} {X : α → Finset E} {σ : α → V → F2}

/-- The bits that tell which vertices are joined by at most `k` edges. -/
noncomputable def joinedBits (ends : E → V × V) (W : Finset V) (X : α → Finset E) (k : ℕ) :
    Set (BitFn α) :=
  (fun p : V × V => fun a => bit (JoinedIn ends (X a) k p.1 p.2)) '' ((W ×ˢ W : Finset _) : Set _)

omit [Fintype V] [DecidableEq E] in
theorem cost_joined (hX : ∀ a, Inside ends W (X a))
    (hXI : ∀ h ∈ inner ends W, (fun a => bit (h.1 ∈ X a)) ∈ I) :
    Cost I (⋃ k ≤ #W, joinedBits ends W X k)
      (#W * (#W * #W * (2 * #(inner ends W) + 1))) := by
  have h0 : Cost I (joinedBits ends W X 0) 0 := by
    refine (Cost.family (n := 0) (W ×ˢ W) fun p _ => ?_).mono (by simp) subset_rfl
    have : (fun a => bit (JoinedIn ends (X a) 0 p.1 p.2)) = fun _ => bit (p.1 = p.2) := by
      funext a
      congr 1
      refine propext ⟨fun ⟨w, hw⟩ => w.eq_of_length_eq_zero (Nat.le_zero.1 hw), fun h => ?_⟩
      rw [h]; exact ⟨.nil, le_rfl⟩
    rw [this]
    exact Cost.const _
  refine (Cost.chain h0 #W fun k _ => ?_).mono (by rw [Nat.zero_add]) subset_rfl
  rw [← card_product]
  refine Cost.family (W ×ˢ W) fun p hp => ?_
  obtain ⟨h1, h2⟩ := mem_product.1 hp
  have h3 : Cost (I ∪ joinedBits ends W X k) {fun a => bit (∃ h ∈ (inner ends W).filter
      (fun h => endOf ends h = p.2), h.1 ∈ X a ∧ JoinedIn ends (X a) k p.1
        (endOf ends (mirror h)))} (#((inner ends W).filter fun h => endOf ends h = p.2) * 2) :=
    Cost.exists (n := 1) _ fun h hh => by
      have h4 := (mem_filter.1 hh).1
      exact (Cost.of_mem (n := 0) (Or.inl (hXI h h4))).and (Cost.of_mem (n := 0)
        (Or.inr ⟨(p.1, endOf ends (mirror h)),
          mem_product.2 ⟨h1, (mem_filter.1 h4).2.2⟩, rfl⟩))
  have h5 := (Cost.of_mem (n := 0) (I := I ∪ joinedBits ends W X k)
    (Or.inr ⟨p, hp, rfl⟩)).or h3
  have h6 := card_filter_le (inner ends W) fun h => endOf ends h = p.2
  refine h5.mono (by omega) (subset_of_eq ?_)
  congr 1
  funext a
  rw [joinedIn_succ (hX a)]

omit [DecidableEq V] [Fintype E] [DecidableEq E] [DecidablePred O] in
theorem cost_active (hO : ∀ v, ¬ O v) (hX : ∀ a, Inside ends W (X a))
    (hJ : joinedBits ends W X #W ⊆ I) (hσ : ∀ v ∈ W, (fun a => σ a v) ∈ I) {v : V} (hv : v ∈ W) :
    Cost I {fun a => bit (IsActive O (σ a) (cluster ends (X a) v))} (#W * 2) := by
  classical
  have h1 : Cost I {fun a => ∑ w ∈ W, bit (JoinedIn ends (X a) #W v w) * σ a w} (#W * 2) :=
    Cost.sum (n := 1) W fun w hw => (Cost.of_mem (n := 0)
      (hJ ⟨(v, w), mem_product.2 ⟨hv, hw⟩, rfl⟩)).op₂ (· * ·) (Cost.of_mem (n := 0) (hσ w hw))
  refine h1.mono le_rfl (subset_of_eq ?_)
  congr 1
  funext a
  have h2 : IsActive O (σ a) (cluster ends (X a) v) ↔
      ∑ w ∈ W, bit (JoinedIn ends (X a) #W v w) * σ a w = 1 := by
    unfold IsActive
    rw [and_iff_right fun w _ => hO w]
    have h3 : ∑ w ∈ cluster ends (X a) v, σ a w =
        ∑ w ∈ W, bit (JoinedIn ends (X a) #W v w) * σ a w := by
      have hsub : cluster ends (X a) v ⊆ W := fun w hw =>
        mem_of_reachable (hX a) hv (mem_cluster.1 hw)
      rw [← sum_subset hsub fun w _ hno => ?_]
      · refine sum_congr rfl fun w hw => ?_
        rw [bit_true ((reachable_iff_joinedIn (hX a) hv).1 (mem_cluster.1 hw)), one_mul]
      · rw [bit_false, zero_mul]
        exact fun h => hno (mem_cluster.2 ((reachable_iff_joinedIn (hX a) hv).2 h))
    rw [h3]
  rw [h2, bit_eq]

/-- The number of gates for one round of growth. -/
def growCost (N P : ℕ) : ℕ := P + (N * (N * N * (2 * P + 1)) + (N * (N * 2) + P * 3))

/-- The bits of the half-edges after `t` rounds. -/
noncomputable def halfBits (ends : E → V × V) (O : V → Prop) (W : Finset V) (σ : α → V → F2)
    (t : ℕ) : Set (BitFn α) :=
  (fun h : E × Bool => fun a => bit (h ∈ halves ends O (σ a) ∅ t)) '' (inner ends W : Set _)

omit [DecidablePred O] in
/-- The edges grown after `t` rounds. -/
theorem cost_grown (t : ℕ) (hI : halfBits ends O W σ t ⊆ I) :
    Cost I ((fun h : E × Bool => fun a => bit (h.1 ∈ grownAt ends O (σ a) ∅ t)) ''
      (inner ends W : Set _)) #(inner ends W) := by
  refine (Cost.family (n := 1) (inner ends W) fun h hh => ?_).mono (by rw [mul_one]) subset_rfl
  have h1 : mirror h ∈ inner ends W := by
    obtain ⟨h2, h3⟩ := (mem_filter.1 hh).2
    exact mem_filter.2 ⟨mem_univ _, h3, by rwa [mirror_mirror]⟩
  have h2 := (Cost.of_mem (n := 0) (hI ⟨h, hh, rfl⟩)).and
    (Cost.of_mem (n := 0) (hI ⟨mirror h, h1, rfl⟩))
  refine h2.mono (by omega) (subset_of_eq ?_)
  congr 1
  funext a
  unfold grownAt
  rw [mem_grownEdges_half]

omit [DecidablePred O] in
/-- **One round of growth.** -/
theorem cost_grow (hO : ∀ v, ¬ O v) {t : ℕ}
    (hX : ∀ a, Inside ends W (grownAt ends O (σ a) ∅ t))
    (hσ : ∀ v ∈ W, (fun a => σ a v) ∈ I) :
    Cost (I ∪ halfBits ends O W σ t) (halfBits ends O W σ (t + 1))
      (growCost #W #(inner ends W)) := by
  refine (cost_grown (I := I ∪ halfBits ends O W σ t) t Set.subset_union_right).comp ?_
  refine (cost_joined hX fun h hh => Or.inr ⟨h, hh, rfl⟩).comp ?_
  -- the parities of the clusters
  refine (Cost.family (n := #W * 2) (f := fun v a => bit (IsActive O (σ a)
    (cluster ends (grownAt ends O (σ a) ∅ t) v))) W fun v hv => cost_active hO hX
      (fun f hf => Or.inr ?_) (fun v hv => Or.inl (Or.inl (Or.inl (hσ v hv)))) hv).comp ?_
  · simp only [Set.mem_iUnion, exists_prop]
    exact ⟨#W, le_rfl, hf⟩
  refine Cost.family (n := 3) (inner ends W) fun h hh => ?_
  obtain ⟨h1, h2⟩ := (mem_filter.1 hh).2
  have h3 : mirror h ∈ inner ends W := mem_filter.2 ⟨mem_univ _, h2, by rwa [mirror_mirror]⟩
  have hact : ∀ v ∈ W, (fun a => bit (IsActive O (σ a)
      (cluster ends (grownAt ends O (σ a) ∅ t) v))) ∈ (fun v a => bit (IsActive O (σ a)
        (cluster ends (grownAt ends O (σ a) ∅ t) v))) '' (W : Set V) := fun v hv => ⟨v, hv, rfl⟩
  have hhalf : ∀ g ∈ inner ends W, (fun a => bit (g ∈ halves ends O (σ a) ∅ t)) ∈
      halfBits ends O W σ t := fun g hg => ⟨g, hg, rfl⟩
  have key : ∀ J : Set (BitFn α),
      (∀ g ∈ inner ends W, (fun a => bit (g ∈ halves ends O (σ a) ∅ t)) ∈ J) →
      (∀ v ∈ W, (fun a => bit (IsActive O (σ a)
        (cluster ends (grownAt ends O (σ a) ∅ t) v))) ∈ J) →
      Cost J {fun a => bit (h ∈ halves ends O (σ a) ∅ t ∨
        IsActive O (σ a) (cluster ends (grownAt ends O (σ a) ∅ t) (endOf ends h)) ∨
          (mirror h ∈ halves ends O (σ a) ∅ t ∧ IsActive O (σ a)
            (cluster ends (grownAt ends O (σ a) ∅ t) (endOf ends (mirror h)))))} 3 :=
    fun J h5 h6 => ((Cost.of_mem (n := 0) (h5 h hh)).or ((Cost.of_mem (n := 0) (h6 _ h1)).or
      ((Cost.of_mem (n := 0) (h5 _ h3)).and (Cost.of_mem (n := 0) (h6 _ h2))))).mono
        (by omega) subset_rfl
  refine (key _ (fun g hg => Or.inl (Or.inl (Or.inl (Or.inr (hhalf g hg)))))
    fun v hv => Or.inr (hact v hv)).mono le_rfl (subset_of_eq ?_)
  congr 1
  funext a
  obtain ⟨e, b⟩ := h
  rw [mem_halves_succ]
  rfl

/-- The number of gates for the correction from the grown edges. -/
def readCost (N P δ : ℕ) : ℕ :=
  N * (N * N * (2 * P + 1)) + (N * (N + 1) + ((N + 1) * N * (N * 2) + (P * (N * 6 + 1) +
    (P * (2 ^ δ * (2 * δ + 2) + 1) + ((N + 1) * (N * (P * 2 + 1)) + 4)))))

/-- **The correction from the grown edges.** -/
theorem cost_corr (hO : ∀ v, ¬ O v) (hnum : Function.Injective num) {δ : ℕ}
    (hδ : ∀ v, #((inner ends W).filter fun h => endOf ends h = v) ≤ δ)
    (hX : ∀ a, Inside ends W (X a))
    (hXI : ∀ h ∈ inner ends W, (fun a => bit (h.1 ∈ X a)) ∈ I)
    (hσ : ∀ v ∈ W, (fun a => σ a v) ∈ I) (e : E) :
    Cost I {fun a => corr ends (fix ends O num (X a) (σ a)) e}
      (readCost #W #(inner ends W) δ) := by
  refine (cost_joined hX hXI).comp ?_
  set I₁ := I ∪ ⋃ k ≤ #W, joinedBits ends W X k with hI₁
  have hJ : ∀ k ≤ #W, ∀ u ∈ W, ∀ v ∈ W, (fun a => bit (JoinedIn ends (X a) k u v)) ∈ I₁ :=
    fun k hk u hu v hv => Or.inr (by
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨k, hk, (u, v), mem_product.2 ⟨hu, hv⟩, rfl⟩)
  -- the roots
  refine (Cost.family (n := #W + 1) (f := fun v a =>
    bit (pot ends O num (X a) v = base O num v)) W fun v hv => ?_).comp ?_
  · have h1 : Cost I₁ {fun a => bit (∃ u ∈ W.filter (fun u => num u < num v),
        JoinedIn ends (X a) #W v u)} (#(W.filter fun u => num u < num v) * 1) :=
      Cost.exists (n := 0) _ fun u hu => Cost.of_mem (hJ _ le_rfl v hv u (mem_filter.1 hu).1)
    have h2 := card_filter_le W fun u => num u < num v
    refine h1.not.mono (by omega) (subset_of_eq ?_)
    congr 1
    funext a
    congr 1
    rw [pot_eq_base_iff hO]
    refine propext ⟨fun h => ?_, fun h u hu => ?_⟩
    · rintro ⟨u, hu, h3⟩
      have := h u ((reachable_iff_joinedIn (hX a) hv).2 h3)
      have := (mem_filter.1 hu).2
      omega
    · by_contra hlt
      exact h ⟨u, mem_filter.2 ⟨mem_of_reachable (hX a) hv hu, not_le.1 hlt⟩,
        (reachable_iff_joinedIn (hX a) hv).1 hu⟩
  set I₂ := I₁ ∪ (fun v a => bit (pot ends O num (X a) v = base O num v)) '' (W : Set V) with hI₂
  have hroot : ∀ v ∈ W, (fun a => bit (pot ends O num (X a) v = base O num v)) ∈ I₂ :=
    fun v hv => Or.inr ⟨v, hv, rfl⟩
  -- the depths
  refine (((Cost.family (n := #W * 2) (f := fun p : ℕ × V => fun a =>
    bit (dep ends O num (X a) p.2 ≤ p.1)) (range (#W + 1) ×ˢ W) fun p hp => ?_).mono
      (by rw [card_product, card_range]) subset_rfl : Cost I₂ _ ((#W + 1) * #W * (#W * 2)))).comp ?_
  · obtain ⟨h1, h2⟩ := mem_product.1 hp
    have h3 : Cost I₂ {fun a => bit (∃ r ∈ W, pot ends O num (X a) r = base O num r ∧
        JoinedIn ends (X a) p.1 r p.2)} (#W * (0 + 0 + 1 + 1)) :=
      Cost.exists _ fun r hr => (Cost.of_mem (n := 0) (hroot r hr)).and
        (Cost.of_mem (n := 0) (Or.inl (hJ _ (Nat.lt_succ_iff.1 (mem_range.1 h1)) r hr _ h2)))
    refine h3.mono (by omega) (subset_of_eq ?_)
    congr 1
    funext a
    rw [dep_le_iff hO hnum (hX a) h2]
  set I₃ := I₂ ∪ (fun p : ℕ × V => fun a => bit (dep ends O num (X a) p.2 ≤ p.1)) ''
    ((range (#W + 1) ×ˢ W : Finset _) : Set _) with hI₃
  have hdep : ∀ k ≤ #W, ∀ v ∈ W, (fun a => bit (dep ends O num (X a) v ≤ k)) ∈ I₃ :=
    fun k hk v hv => Or.inr ⟨(k, v), mem_product.2 ⟨mem_range.2 (by omega), hv⟩, rfl⟩
  have hdepW : ∀ a, ∀ v ∈ W, dep ends O num (X a) v ≤ #W := fun a v hv => by
    refine (dep_le_iff hO hnum (hX a) hv #W).2 ?_
    obtain ⟨r, hr, h1, -⟩ := exists_cycleRoot (ends := ends) (O := O) (num := num) (X := X a) v
    have hrW := mem_of_reachable (hX a) hv hr.symm
    exact ⟨r, hrW, h1, (reachable_iff_joinedIn (hX a) hrW).1 hr⟩
  have hXI₃ : ∀ h ∈ inner ends W, (fun a => bit (h.1 ∈ X a)) ∈ I₃ := fun h hh =>
    Or.inl (Or.inl (Or.inl (hXI h hh)))
  -- the half-edges to a vertex nearer to the root
  refine (Cost.family (n := #W * 6 + 1) (f := fun h a => bit (h.1 ∈ X a ∧
    pot ends O num (X a) (endOf ends (mirror h)) + 1 = pot ends O num (X a) (endOf ends h)))
      (inner ends W) fun h hh => ?_).comp ?_
  · obtain ⟨h1, h2⟩ := (mem_filter.1 hh).2
    -- the depth of the other end is `k`, and that of this end is `k + 1`
    have h3 : Cost I₃ {fun a => bit (∃ k ∈ range #W,
        (dep ends O num (X a) (endOf ends (mirror h)) ≤ k ∧
          ¬ dep ends O num (X a) (endOf ends h) ≤ k) ∧
        (dep ends O num (X a) (endOf ends h) ≤ k + 1 ∧
          ¬ (1 ≤ k ∧ dep ends O num (X a) (endOf ends (mirror h)) ≤ k - 1)))}
        (#(range #W) * (5 + 1)) := by
      refine Cost.exists _ fun k hk => ?_
      have hk' := mem_range.1 hk
      have h4 := ((Cost.of_mem (n := 0) (hdep k hk'.le _ h2)).and
        (Cost.of_mem (n := 0) (hdep k hk'.le _ h1)).not)
      have h5 : Cost I₃ {fun a => bit (1 ≤ k ∧
          dep ends O num (X a) (endOf ends (mirror h)) ≤ k - 1)} 0 := by
        by_cases hk1 : 1 ≤ k
        · simp only [hk1, true_and]
          exact Cost.of_mem (hdep (k - 1) (by omega) _ h2)
        · simp only [hk1, false_and]
          exact Cost.const _
      exact (h4.and ((Cost.of_mem (n := 0) (hdep (k + 1) hk' _ h1)).and h5.not)).mono
        (by omega) subset_rfl
    refine ((Cost.of_mem (n := 0) (hXI₃ h hh)).and h3).mono (by rw [card_range]; omega)
      (subset_of_eq ?_)
    congr 1
    funext a
    congr 1
    refine propext (and_congr_right fun hhX => ?_)
    rw [pot_succ_iff hO hnum hhX]
    have h6 := hdepW a _ h1
    constructor
    · intro hd
      exact ⟨dep ends O num (X a) (endOf ends (mirror h)), mem_range.2 (by omega),
        ⟨le_rfl, by omega⟩, by omega, by omega⟩
    · rintro ⟨k, -, ⟨h7, h8⟩, h9, h10⟩
      omega
  set I₄ := I₃ ∪ (fun (h : E × Bool) a => bit (h.1 ∈ X a ∧
    pot ends O num (X a) (endOf ends (mirror h)) + 1 = pot ends O num (X a) (endOf ends h))) ''
      (inner ends W : Set _) with hI₄
  -- the pointers
  refine (Cost.family (n := 2 ^ δ * (2 * δ + 2) + 1) (f := fun h a =>
    bit (tpar ends O num (X a) (endOf ends h) = some h)) (inner ends W) fun h hh => ?_).comp ?_
  · obtain ⟨h1, h2⟩ := (mem_filter.1 hh).2
    set s := (inner ends W).filter fun g => endOf ends g = endOf ends h with hs
    let G : (s → ZMod 2) → ZMod 2 := fun p =>
      bit (pick ((s.attach.filter fun g => p g = 1).map ⟨_, Subtype.val_injective⟩) = some h)
    have h3 := Cost.any (I := I₄) s (fun (g : E × Bool) a => bit (g.1 ∈ X a ∧
      pot ends O num (X a) (endOf ends (mirror g)) + 1 = pot ends O num (X a) (endOf ends g)))
        (fun g hg => Or.inr ⟨g, (mem_filter.1 hg).1, rfl⟩) G
    have h4 := (Cost.of_mem (n := 0) (I := I₄)
      (Or.inl (Or.inl (hroot (endOf ends h) h1)))).op₂ (fun x y => (1 + x) * y) h3
    have h5 : 2 ^ #s * (2 * #s + 2) ≤ 2 ^ δ * (2 * δ + 2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (hδ _))
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hδ _)) 2)
    refine h4.mono (by omega) (subset_of_eq ?_)
    congr 1
    funext a
    unfold tpar newPar
    by_cases hr : pot ends O num (X a) (endOf ends h) = base O num (endOf ends h)
    · rw [ite_eq_left hr, bit_true hr, bit_false (by simp)]
      rw [show (1 + 1 : ZMod 2) = 0 by decide, zero_mul]
    · rw [ite_eq_right hr, bit_false hr, add_zero, one_mul]
      congr 3
      ext g
      constructor
      · intro hg
        obtain ⟨h5, h8⟩ := mem_filter.1 hg
        obtain ⟨h6, h7⟩ := mem_links.1 h5
        refine mem_map.2 ⟨⟨g, mem_filter.2 ⟨(hX a).mem_inner h6, h7⟩⟩,
          mem_filter.2 ⟨mem_attach _ _, ?_⟩, rfl⟩
        exact bit_eq_one.2 ⟨h6, h8.trans (congrArg _ h7.symm)⟩
      · intro hg
        obtain ⟨x, hx, rfl⟩ := mem_map.1 hg
        have h6 := (mem_filter.1 x.property).2
        obtain ⟨h7, h8⟩ := bit_eq_one.1 (mem_filter.1 hx).2
        exact mem_filter.2 ⟨mem_links.2 ⟨h7, h6⟩, by rw [← h6]; exact h8⟩
  set I₅ := I₄ ∪ (fun (h : E × Bool) a => bit (tpar ends O num (X a) (endOf ends h) = some h)) ''
    (inner ends W : Set _) with hI₅
  have hpar : ∀ h ∈ inner ends W,
      (fun a => bit (tpar ends O num (X a) (endOf ends h) = some h)) ∈ I₅ :=
    fun h hh => Or.inr ⟨h, hh, rfl⟩
  have hσ₅ : ∀ v ∈ W, (fun a => σ a v) ∈ I₅ := fun v hv =>
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hσ v hv)))))
  -- the parities of the subtrees
  set Y : ℕ → Set (BitFn α) := fun k =>
    (fun v a => subtree ends O num W (X a) (σ a) k v) '' (W : Set V) with hY
  have hy : Cost I₅ (⋃ k ≤ #W + 1, Y k)
      ((#W + 1) * (#W * (#(inner ends W) * 2 + 1))) := by
    have h0 : Cost I₅ (Y 0) 0 :=
      (Cost.family (n := 0) W fun v _ => Cost.zero).mono (by simp) subset_rfl
    refine (Cost.chain h0 (#W + 1) fun k _ => ?_).mono (by rw [Nat.zero_add]) subset_rfl
    refine Cost.family W fun v hv => ?_
    let part : E × Bool → BitFn α := fun h a =>
      bit (tpar ends O num (X a) (endOf ends (mirror h)) = some (mirror h)) *
        subtree ends O num W (X a) (σ a) k (endOf ends (mirror h))
    have h1 : Cost (I₅ ∪ Y k)
        {fun a => ∑ h ∈ (inner ends W).filter (fun h => endOf ends h = v), part h a}
            (#((inner ends W).filter fun h => endOf ends h = v) * (0 + 0 + 1 + 1)) :=
      Cost.sum _ fun h hh => by
        obtain ⟨h2, h3⟩ := (mem_filter.1 (mem_filter.1 hh).1).2
        have h4 : mirror h ∈ inner ends W := mem_filter.2 ⟨mem_univ _, h3, by
          rwa [mirror_mirror]⟩
        have h5 : (fun a => subtree ends O num W (X a) (σ a) k (endOf ends (mirror h))) ∈ Y k :=
          ⟨_, h3, rfl⟩
        exact (Cost.of_mem (n := 0) (Or.inl (hpar (mirror h) h4))).op₂ (· * ·)
          (Cost.of_mem (n := 0) (Or.inr h5))
    have h2 := card_filter_le (inner ends W) fun h => endOf ends h = v
    exact ((Cost.of_mem (n := 0) (Or.inl (hσ₅ v hv))).op₂ (· + ·) h1).mono (by omega) subset_rfl
  refine hy.comp ?_
  -- the correction
  let summand : Bool → BitFn α := fun b a =>
    if (fix ends O num (X a) (σ a)).par (endOf ends (e, b)) = some (e, b) then
      (fix ends O num (X a) (σ a)).y (endOf ends (e, b)) else 0
  set Y' : Set (BitFn α) := ⋃ k ≤ #W + 1, Y k with hY'
  have hterm : ∀ b : Bool, Cost (I₅ ∪ Y') {summand b} 1 := by
    intro b
    by_cases he : (e, b) ∈ inner ends W
    · have h1 := (mem_filter.1 he).2.1
      have h2 : (fun a => subtree ends O num W (X a) (σ a) (#W + 1) (endOf ends (e, b))) ∈
          Y' := by
        simp only [hY', Set.mem_iUnion, exists_prop]
        exact ⟨#W + 1, le_rfl, _, h1, rfl⟩
      refine ((Cost.of_mem (n := 0) (Or.inl (hpar _ he))).op₂ (· * ·)
        (Cost.of_mem (n := 0) (Or.inr h2))).mono (by omega) (subset_of_eq ?_)
      congr 1
      funext a
      rw [subtree_eq hO hnum (hX a) _ _ _ h1 (by omega)]
      simp only [summand, fix_par]
      split_ifs with h3
      · rw [bit_true h3, one_mul]
      · rw [bit_false h3, zero_mul]
    · refine Cost.zero.mono le_rfl (subset_of_eq ?_)
      congr 1
      funext a
      simp only [summand, fix_par]
      exact ite_eq_right fun h => he ((hX a).mem_inner (tpar_some h).1)
  have h1 := Cost.sum (univ : Finset Bool) fun b _ => hterm b
  exact h1.mono (by simp) subset_rfl

/-- **Union-find growth and correction by a small circuit.** -/
theorem cost_corrAt (hO : ∀ v, ¬ O v) (hnum : Function.Injective num) {δ n : ℕ}
    (hδ : ∀ v, #((inner ends W).filter fun h => endOf ends h = v) ≤ δ)
    (hX : ∀ a, ∀ t ≤ n, Inside ends W (grownAt ends O (σ a) ∅ t))
    (hσ : ∀ v ∈ W, (fun a => σ a v) ∈ I) (e : E) :
    Cost I {fun a => corrAt ends O num (σ a) ∅ n e}
      (n * growCost #W #(inner ends W) + (#(inner ends W) + readCost #W #(inner ends W) δ)) := by
  have h0 : Cost I (halfBits ends O W σ 0) 0 := by
    refine (Cost.family (n := 0) (inner ends W) fun h _ => ?_).mono (by simp) subset_rfl
    have : (fun a => bit (h ∈ halves ends O (σ a) ∅ 0)) = fun _ => 0 := by
      funext a
      exact bit_false (by simp [halves_zero, initHalves])
    rw [this]
    exact Cost.zero
  have h1 := Cost.chain h0 n fun t ht => cost_grow hO (fun a => hX a t ht.le) hσ
  rw [Nat.zero_add] at h1
  refine h1.comp ((cost_grown (O := O) (σ := σ) n fun f hf => Or.inr ?_).comp ?_)
  · simp only [Set.mem_iUnion, exists_prop]
    exact ⟨n, le_rfl, hf⟩
  · exact cost_corr hO hnum hδ (fun a => hX a n le_rfl) (fun h hh => Or.inr ⟨h, hh, rfl⟩)
      (fun v hv => Or.inl (Or.inl (hσ v hv))) e

end Circuits

end UnionFind
