/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.UnionFind.Locality

/-!
# A union-find decoder that commutes with translations

Let `G` be a finite abelian group, and let the edges `(v, j)` join `v` to `v + a j`. The growth of
the union-find decoder commutes with the translations of `G`, but the choice of a correction in a
grown cluster does not: the decoders of `Binary/UnionFind/Automaton.lean` use identity numbers of
the vertices.

Here the correction is chosen once for every orbit of clusters with their syndromes (`canon`). This
choice commutes with translations. It is a valid correction whenever no translation maps the
cluster and its syndrome to itself.

* `eqCorr_shift`: the decoder `eqCorr` commutes with translations.
* `eqCorr_congr`: after `n` rounds of growth, the correction at an edge depends only on the syndrome
  within `n` hops of the edge.
* `relBd_eqCorr`: if the growth has ended and no translation fixes a cluster, `eqCorr` has the
  measured syndrome.
* `eqCorr_ne_zero`: the correction lies in the grown edges.
-/

open Finset Peeling

namespace UnionFind.Cayley

open ClusterAutomaton Automaton

variable {G J : Type*} [AddCommGroup G]

/-- The edge `(v, j)` joins `v` and `v + a j`. -/
def cayEnds (a : J → G) (e : G × J) : G × G := (e.1, e.1 + a e.2)

/-- There are no open vertices. -/
abbrev closed (_ : G) : Prop := False

/-! ### Configurations and the choice of a correction -/

/-- A set of edges and a syndrome. -/
abbrev Config (G J : Type*) : Type _ := (G × J → Prop) × (G → F2)

/-- The translate of a configuration. -/
def Config.shift (g : G) (c : Config G J) : Config G J :=
  (fun e => c.1 (e.1 + g, e.2), fun v => c.2 (v + g))

theorem Config.shift_shift (g h : G) (c : Config G J) :
    (c.shift h).shift g = c.shift (g + h) := by
  unfold Config.shift
  simp only [add_assoc]

theorem Config.shift_zero (c : Config G J) : c.shift 0 = c := by
  unfold Config.shift
  simp only [add_zero]

/-- Configurations up to translations. -/
def orbits (G J : Type*) [AddCommGroup G] : Setoid (Config G J) where
  r c c' := ∃ g, c.shift g = c'
  iseqv :=
    { refl := fun c => ⟨0, c.shift_zero⟩
      symm := by
        rintro c _ ⟨g, rfl⟩
        exact ⟨-g, by rw [Config.shift_shift, neg_add_cancel, Config.shift_zero]⟩
      trans := by
        rintro c _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
        exact ⟨h + g, (Config.shift_shift h g c).symm⟩ }

/-- The representative of the orbit. -/
noncomputable def rep (c : Config G J) : Config G J := (Quotient.mk (orbits G J) c).out

theorem exists_shift_rep (c : Config G J) : ∃ g, (rep c).shift g = c :=
  Quotient.mk_out (s := orbits G J) c

theorem rep_shift (g : G) (c : Config G J) : rep (c.shift g) = rep c :=
  congrArg Quotient.out (Quotient.sound (s := orbits G J) ⟨g, rfl⟩ :
    Quotient.mk (orbits G J) c = Quotient.mk (orbits G J) (c.shift g)).symm

/-- No translation fixes the configuration. -/
def Free (c : Config G J) : Prop := ∀ g, c.shift g = c → g = 0

theorem Free.shift {c : Config G J} (h : Free c) (g : G) : Free (c.shift g) := by
  intro k hk
  refine h k ?_
  have h1 := congrArg (Config.shift (-g)) hk
  rwa [Config.shift_shift, Config.shift_shift, Config.shift_shift, neg_add_cancel,
    Config.shift_zero, show -g + k + g = k by abel] at h1

variable [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] (a : J → G)

/-- A correction of the syndrome inside the set of edges. -/
def IsCorr (c : Config G J) (x : G × J → F2) : Prop :=
  (∀ e, x e ≠ 0 → c.1 e) ∧ relBd (cayEnds a) closed x = c.2

omit [DecidableEq J] in
theorem relBd_cay (x : G × J → F2) (v : G) :
    relBd (cayEnds a) closed x v = ∑ j, (x (v, j) + x (v - a j, j)) := by
  rw [relBd_eq_ite, ite_eq_right not_false, bd_apply, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun j _ => ?_
  simp only [EndpointPairing.mark, cayEnds, Pi.add_apply, mul_add, sum_add_distrib]
  congr 1
  · rw [sum_eq_single_of_mem v (mem_univ _) fun y _ hy => by simp [Ne.symm hy]]
    simp
  · rw [sum_eq_single_of_mem (v - a j) (mem_univ _) fun y _ hy => ?_]
    · simp
    · rw [Pi.single_eq_of_ne, mul_zero]
      rintro rfl
      exact hy (add_sub_cancel_right _ _).symm

variable {a} in
omit [DecidableEq J] in
theorem IsCorr.shift {c : Config G J} {x : G × J → F2} (h : IsCorr a c x) (g : G) :
    IsCorr a (c.shift g) fun e => x (e.1 + g, e.2) := by
  refine ⟨fun e he => h.1 _ he, funext fun v => ?_⟩
  change _ = c.2 (v + g)
  rw [← h.2, relBd_cay, relBd_cay]
  exact sum_congr rfl fun j _ => by rw [sub_add_eq_add_sub]

open Classical in
/-- A correction for the representative. -/
noncomputable def base (c : Config G J) : G × J → F2 :=
  if h : Free c ∧ ∃ x, IsCorr a c x then h.2.choose else 0

/-- **The choice of a correction**: the translate of the correction of the representative. -/
noncomputable def canon (c : Config G J) : G × J → F2 := fun e =>
  base a (rep c) (e.1 + (exists_shift_rep c).choose, e.2)

/-- **The choice commutes with translations.** -/
theorem canon_shift (g : G) (c : Config G J) (e : G × J) :
    canon a (c.shift g) e = canon a c (e.1 + g, e.2) := by
  unfold canon
  have h1 := (exists_shift_rep (c.shift g)).choose_spec
  have h2 := (exists_shift_rep c).choose_spec
  generalize (exists_shift_rep (c.shift g)).choose = k at h1 ⊢
  generalize (exists_shift_rep c).choose = k' at h2 ⊢
  rw [rep_shift] at h1 ⊢
  by_cases hf : Free (rep c)
  · have h3 : k = g + k' := by
      rw [← sub_eq_zero]
      refine hf _ ?_
      have h4 : (rep c).shift k = (rep c).shift (g + k') := by
        rw [h1, ← Config.shift_shift, h2]
      have h5 := congrArg (Config.shift (-(g + k'))) h4
      rwa [Config.shift_shift, Config.shift_shift, neg_add_cancel, Config.shift_zero,
        neg_add_eq_sub] at h5
    rw [h3, add_assoc]
  · unfold base
    rw [dite_eq_right fun h => hf h.1]
    rfl

theorem canon_support {c : Config G J} {e : G × J} (h : canon a c e ≠ 0) : c.1 e := by
  unfold canon at h
  have h2 := (exists_shift_rep c).choose_spec
  generalize (exists_shift_rep c).choose = k at h h2
  unfold base at h
  split_ifs at h with h3
  · have h4 := h3.2.choose_spec.1 _ h
    rw [← h2]
    exact h4
  · exact absurd rfl h

theorem isCorr_canon {c : Config G J} (hf : Free c) (h : ∃ x, IsCorr a c x) :
    IsCorr a c (canon a c) := by
  have h2 := (exists_shift_rep c).choose_spec
  unfold canon
  generalize (exists_shift_rep c).choose = k at h2 ⊢
  have hr : (rep c) = c.shift (-k) := by
    rw [← h2, Config.shift_shift, neg_add_cancel, Config.shift_zero, h2]
  have h3 : Free (rep c) ∧ ∃ x, IsCorr a (rep c) x := by
    obtain ⟨x, hx⟩ := h
    rw [hr]
    exact ⟨hf.shift _, _, hx.shift _⟩
  have h4 : IsCorr a (rep c) (base a (rep c)) := by
    unfold base
    rw [dite_eq_left h3]
    exact h3.2.choose_spec
  have h5 := h4.shift k
  rwa [h2] at h5

/-! ### The growth commutes with translations -/

omit [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] in
theorem graph_shift {X X' : Finset (G × J)} {g : G}
    (h : ∀ v j, (v, j) ∈ X' ↔ (v + g, j) ∈ X) {u v : G}
    (huv : (LabelledCycles.graph (cayEnds a) X').Reachable u v) :
    (LabelledCycles.graph (cayEnds a) X).Reachable (u + g) (v + g) := by
  obtain ⟨w⟩ := huv
  induction w with
  | nil => rfl
  | cons hadj _ ih =>
    refine SimpleGraph.Reachable.trans ?_ ih
    obtain ⟨f, hf, h1, h2⟩ := exists_half_of_adj hadj
    subst h1 h2
    have h3 : ∀ b, endOf (cayEnds a) (f.1, b) + g = endOf (cayEnds a) ((f.1.1 + g, f.1.2), b) := by
      intro b
      cases b <;> simp only [endOf, cayEnds, ite_true, Bool.false_eq_true, ite_false]
      exact add_right_comm _ _ _
    have h4 := endOf_reachable (ends := cayEnds a) (h := ((f.1.1 + g, f.1.2), !f.2))
      ((h f.1.1 f.1.2).1 hf)
    rw [mirror, ← h3, ← h3, Bool.not_not] at h4
    exact h4

omit [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] in
theorem reachable_shift {X X' : Finset (G × J)} {g : G}
    (h : ∀ v j, (v, j) ∈ X' ↔ (v + g, j) ∈ X) {u v : G} :
    (LabelledCycles.graph (cayEnds a) X').Reachable u v ↔
      (LabelledCycles.graph (cayEnds a) X).Reachable (u + g) (v + g) := by
  refine ⟨graph_shift a h, fun h' => ?_⟩
  have h1 := graph_shift a (X := X') (X' := X) (g := -g)
    (fun v j => by rw [h, neg_add_cancel_right]) h'
  rwa [add_neg_cancel_right, add_neg_cancel_right] at h1

omit [DecidableEq G] [Fintype J] [DecidableEq J] in
theorem isActive_shift {X X' : Finset (G × J)} {g : G} (σ : G → F2)
    (h : ∀ v j, (v, j) ∈ X' ↔ (v + g, j) ∈ X) (u : G) :
    IsActive closed (fun v => σ (v + g)) (cluster (cayEnds a) X' u) ↔
      IsActive closed σ (cluster (cayEnds a) X (u + g)) := by
  unfold IsActive
  have h1 : ∑ v ∈ cluster (cayEnds a) X' u, σ (v + g) =
      ∑ v ∈ cluster (cayEnds a) X (u + g), σ v := by
    refine sum_bij (fun v _ => v + g) (fun v hv => ?_) (fun v _ w _ h => add_right_cancel h)
      (fun w hw => ⟨w - g, ?_, sub_add_cancel w g⟩) fun _ _ => rfl
    · exact mem_cluster.2 ((reachable_shift a h).1 (mem_cluster.1 hv))
    · refine mem_cluster.2 ((reachable_shift a h).2 ?_)
      rw [sub_add_cancel]
      exact mem_cluster.1 hw
  rw [h1]
  simp

/-- **The growth commutes with translations.** -/
theorem halves_shift (σ : G → F2) (g : G) (n : ℕ) : ∀ v j b,
    ((v, j), b) ∈ halves (cayEnds a) closed (fun v => σ (v + g)) ∅ n ↔
      ((v + g, j), b) ∈ halves (cayEnds a) closed σ ∅ n := by
  induction n with
  | zero => intro v j b; simp [halves_zero, initHalves]
  | succ n ih =>
    have hX : ∀ v j, (v, j) ∈ grownAt (cayEnds a) closed (fun v => σ (v + g)) ∅ n ↔
        (v + g, j) ∈ grownAt (cayEnds a) closed σ ∅ n := fun v j => by
      rw [mem_grownAt, mem_grownAt, ih, ih]
    have he : ∀ v j b, endOf (cayEnds a) ((v, j), b) + g = endOf (cayEnds a) ((v + g, j), b) := by
      intro v j b
      cases b <;> simp only [endOf, cayEnds, ite_true, Bool.false_eq_true, ite_false]
      exact add_right_comm _ _ _
    intro v j b
    rw [mem_halves_succ, mem_halves_succ, ih, ih, isActive_shift a σ hX, isActive_shift a σ hX,
      he, he]

theorem grownAt_shift (σ : G → F2) (g : G) (n : ℕ) (v : G) (j : J) :
    (v, j) ∈ grownAt (cayEnds a) closed (fun v => σ (v + g)) ∅ n ↔
      (v + g, j) ∈ grownAt (cayEnds a) closed σ ∅ n := by
  rw [mem_grownAt, mem_grownAt, halves_shift, halves_shift]

/-! ### The decoder -/

open Classical in
/-- The cluster of `v` in `X` and its syndrome. -/
noncomputable def config (X : Finset (G × J)) (σ : G → F2) (v : G) : Config G J :=
  (fun e => e ∈ X ∧ (LabelledCycles.graph (cayEnds a) X).Reachable v e.1,
    fun u => if (LabelledCycles.graph (cayEnds a) X).Reachable v u then σ u else 0)

/-- **The decoder**: `n` rounds of growth, and the chosen correction in every cluster. -/
noncomputable def eqCorr (σ : G → F2) (n : ℕ) : G × J → F2 := fun e =>
  canon a (config a (grownAt (cayEnds a) closed σ ∅ n) σ e.1) e

/-- **The decoder commutes with translations.** -/
theorem eqCorr_shift (σ : G → F2) (n : ℕ) (g : G) (e : G × J) :
    eqCorr a (fun v => σ (v + g)) n e = eqCorr a σ n (e.1 + g, e.2) := by
  classical
  unfold eqCorr
  rw [← canon_shift]
  congr 1
  have hX := grownAt_shift a σ g n
  refine Prod.ext (funext fun f => propext ?_) (funext fun u => ?_)
  · exact and_congr (hX _ _) (reachable_shift a hX)
  · change (if _ then _ else _) = if _ then _ else _
    simp only [reachable_shift a hX]

theorem eqCorr_ne_zero {σ : G → F2} {n : ℕ} {e : G × J} (h : eqCorr a σ n e ≠ 0) :
    e ∈ grownAt (cayEnds a) closed σ ∅ n := (canon_support a h).1

/-- **Locality**: the correction at `e` depends only on the syndrome within `n` hops. -/
theorem eqCorr_congr {σ σ' : G → F2} {n : ℕ} {e : G × J}
    (h : ∀ y, Hop (cayEnds a) (ufErasure (cayEnds a) closed σ ∅) n e.1 y → σ y = σ' y) :
    eqCorr a σ n e = eqCorr a σ' n e := by
  classical
  set U := ufErasure (cayEnds a) closed σ ∅
  set N : G → Prop := (LabelledCycles.graph (cayEnds a) U).Reachable e.1 with hNdef
  set X := grownAt (cayEnds a) closed σ ∅ n with hXdef
  set X' := grownAt (cayEnds a) closed σ' ∅ n with hXdef'
  have hX : ∀ g : (G × J) × Bool, N (endOf (cayEnds a) g) → (g.1 ∈ X ↔ g.1 ∈ X') := by
    intro g hg
    obtain ⟨h1, h2⟩ := halves_congr n _ (fun y hy => h y (hy.of_reachable hg)) g rfl
    rw [hXdef, hXdef']
    unfold grownAt
    rw [mem_grownEdges_half, mem_grownEdges_half, h1, h2]
  have hN : ∀ g : (G × J) × Bool, N (endOf (cayEnds a) g) → g.1 ∈ X →
      N (endOf (cayEnds a) (mirror g)) := fun g hg hgX =>
    hg.trans (endOf_reachable (grownAt_subset_ufErasure n hgX))
  have h0 : N e.1 := .refl _
  have hr : ∀ u, (LabelledCycles.graph (cayEnds a) X).Reachable e.1 u ↔
      (LabelledCycles.graph (cayEnds a) X').Reachable e.1 u := fun u =>
    ⟨reachable_of_closed (fun g hg hgX => ⟨(hX g hg).1 hgX, hN g hg hgX⟩) h0,
      reachable_of_closed (fun g hg hgX => ⟨(hX g hg).2 hgX, hN g hg ((hX g hg).2 hgX)⟩) h0⟩
  have hsub : ∀ u, (LabelledCycles.graph (cayEnds a) X).Reachable e.1 u → N u := fun u hu =>
    hu.mono (graph_mono (grownAt_subset_ufErasure n))
  unfold eqCorr
  congr 1
  refine Prod.ext (funext fun f => propext ?_) (funext fun u => ?_)
  · change (_ ∧ _) ↔ (_ ∧ _)
    rw [← hr]
    exact and_congr_left fun hf => hX (f, false) (hsub _ hf)
  · change (if (LabelledCycles.graph (cayEnds a) X).Reachable e.1 u then σ u else 0) =
      if (LabelledCycles.graph (cayEnds a) X').Reachable e.1 u then σ' u else 0
    simp only [← hr]
    split_ifs with hu
    · exact h u (.base (hsub u hu))
    · rfl

/-- **Validity**: if the growth has ended and no translation fixes a cluster with at least one edge,
the correction has the syndrome of the error. -/
theorem relBd_eqCorr {z : G × J → F2} {n : ℕ}
    (hn : grownAt (cayEnds a) closed (relBd (cayEnds a) closed z) ∅ n =
      ufErasure (cayEnds a) closed (relBd (cayEnds a) closed z) ∅)
    (hf : ∀ e ∈ grownAt (cayEnds a) closed (relBd (cayEnds a) closed z) ∅ n,
      Free (config a (grownAt (cayEnds a) closed (relBd (cayEnds a) closed z) ∅ n)
        (relBd (cayEnds a) closed z) e.1)) :
    relBd (cayEnds a) closed (eqCorr a (relBd (cayEnds a) closed z) n) =
      relBd (cayEnds a) closed z := by
  classical
  obtain ⟨x, hx, hxz⟩ := realisable_ufErasure (ends := cayEnds a) (O := closed) (z := z) ∅
  rw [← hn] at hx
  set σ := relBd (cayEnds a) closed z with hσ
  set X := grownAt (cayEnds a) closed σ ∅ n with hX
  have hxX : ∀ e, x e ≠ 0 → e ∈ X := fun e he => by
    by_contra h
    exact he (mem_supp.1 hx e h)
  funext v
  -- the edges at `v` see the cluster of `v`
  have hcfg : ∀ u u', (LabelledCycles.graph (cayEnds a) X).Reachable u u' →
      config a X σ u = config a X σ u' := by
    intro u u' h
    have h1 : ∀ y, (LabelledCycles.graph (cayEnds a) X).Reachable u y ↔
        (LabelledCycles.graph (cayEnds a) X).Reachable u' y :=
      fun y => ⟨h.symm.trans, h.trans⟩
    unfold config
    simp only [h1]
  have hloc : relBd (cayEnds a) closed (eqCorr a σ n) v =
      relBd (cayEnds a) closed (canon a (config a X σ v)) v := by
    rw [relBd_cay, relBd_cay]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    change canon a (config a X σ (v - a j)) _ = _
    by_cases he : (v - a j, j) ∈ X
    · rw [hcfg (v - a j) v]
      have h2 := endOf_reachable (ends := cayEnds a) (h := ((v - a j, j), false)) he
      simpa [endOf, cayEnds, mirror] using h2
    · have h2 : ∀ u, canon a (config a X σ u) (v - a j, j) = 0 := fun u => by
        by_contra h
        exact he (canon_support a h).1
      rw [h2, h2]
  rw [hloc]
  -- the part of `x` in the cluster of `v`
  have hpart : IsCorr a (config a X σ v) fun e =>
      if (LabelledCycles.graph (cayEnds a) X).Reachable v e.1 then x e else 0 := by
    refine ⟨fun e he => ?_, funext fun u => ?_⟩
    · dsimp only at he
      split_ifs at he with h
      · exact ⟨hxX e he, h⟩
      · exact absurd rfl he
    · change _ = if _ then _ else _
      rw [relBd_cay, ← hxz, relBd_cay]
      have h3 : ∀ j, (if (LabelledCycles.graph (cayEnds a) X).Reachable v (u - a j) then
          x (u - a j, j) else 0) = if (LabelledCycles.graph (cayEnds a) X).Reachable v u then
            x (u - a j, j) else 0 := by
        intro j
        by_cases he : x (u - a j, j) = 0
        · rw [he, ite_self, ite_self]
        · have h4 := endOf_reachable (ends := cayEnds a) (h := ((u - a j, j), false)) (hxX _ he)
          simp only [endOf, cayEnds, mirror, Bool.not_false, Bool.false_eq_true, ite_false,
            ite_true, sub_add_cancel] at h4
          have h5 : (LabelledCycles.graph (cayEnds a) X).Reachable v (u - a j) ↔
              (LabelledCycles.graph (cayEnds a) X).Reachable v u :=
            ⟨fun h => h.trans h4, fun h => h.trans h4.symm⟩
          simp only [h5]
      simp only [h3]
      split_ifs
      · rfl
      · simp
  have hv : (config a X σ v).2 v = σ v := ite_eq_left (.refl _)
  by_cases hne : ∃ e ∈ X, (LabelledCycles.graph (cayEnds a) X).Reachable v e.1
  · obtain ⟨e, he, hve⟩ := hne
    have h6 := hf e he
    rw [← hcfg _ _ hve] at h6
    rw [(isCorr_canon a h6 ⟨_, hpart⟩).2, hv]
  · -- a vertex without grown edges
    push Not at hne
    have h7 : ∀ y : G × J → F2, (∀ e, y e ≠ 0 → (config a X σ v).1 e) → y = 0 := fun y hy =>
      funext fun e => by
        by_contra h
        exact hne e (hy e h).1 (hy e h).2
    rw [h7 (canon a (config a X σ v)) fun e => canon_support a, ← hv, ← hpart.2, h7 _ hpart.1]

end UnionFind.Cayley
