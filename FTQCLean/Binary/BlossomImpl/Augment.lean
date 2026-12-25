/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.BlossomImpl.Adjust
import FTQCLean.Binary.BlossomImpl.Expand

/-!
# Edmonds' algorithm with explicit data structures: augmenting

Subroutine 17.1 and steps 6(a) and 6(b) of Gottesman's Algorithm 17.6 (*Surviving as a Quantum
Computer in a Classical World*, 2026 draft, §17.2.2): the matching is reversed along the path of
parent edges from the root, extended by the detected edge in case `Δ₂`, and rebuilt inside every
node on the path around the vertex left to the path edges.

`Edmonds.Blossom.Impl.coverF` rebuilds the matching inside a node by the recursion of the
factor-criticality of blossoms (`Edmonds.Blossom.covers_step`), at most `10 |X|` operations for a
node `X` (`Edmonds.Blossom.Impl.coverCost_le`). `Edmonds.Blossom.Impl.augment` assembles the new
matching (`Edmonds.Blossom.liftM`) and its partner array, and clears the tree;
`Edmonds.Blossom.Impl.augment_spec` proves that this is the step `Edmonds.Blossom.Step.augment`
and keeps the invariants.
-/

namespace Edmonds

namespace Blossom

namespace Impl

open Finset

variable {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) (w : Sym2 V → ℚ) (vs : List V)

/-- The index of the sub-node of a cycle containing a vertex: a scan of the cycle. -/
def subIdx (cy : Cyc V) (s : V) : ℕ := ((List.range cy.n).find? fun i => s ∈ cy.C i).getD 0

/-- A matching of a node covering every vertex but `s`, by the recursion of the factor-criticality
of blossoms with `f` levels. -/
def coverF (c : Conc V) : ℕ → Finset V → V → Finset (Sym2 V)
  | 0, _, _ => ∅
  | f + 1, X, s =>
    if X ∈ c.Ω then
      coverOf (c.cyc X) (subIdx (c.cyc X) s) fun i =>
        coverF c f ((c.cyc X).C i) (coverVertex (c.cyc X) (subIdx (c.cyc X) s) s i)
    else ∅

/-- The operations charged for `coverF`: for a blossom, the scan for the sub-node of `s`, the
vertices left to the cycle edges and the chosen cycle edges (at most six operations a sub-node),
and the matchings of the sub-nodes; one operation for a vertex. -/
def coverCost (c : Conc V) : ℕ → Finset V → V → ℕ
  | 0, _, _ => 1
  | f + 1, X, s =>
    if X ∈ c.Ω then
      6 * (c.cyc X).n + ∑ i ∈ range (c.cyc X).n,
        coverCost c f ((c.cyc X).C i) (coverVertex (c.cyc X) (subIdx (c.cyc X) s) s i)
    else 1

/-- The matching after augmenting along the path `node 0, …, node k` with edges `src t tgt t`,
ending at the free vertex `y` when `k` is even: `Edmonds.Blossom.liftM` with the matchings
`coverF` of the path nodes. -/
def augM [Fintype V] (c : Conc V) (k : ℕ) (node : ℕ → Finset V) (src tgt : ℕ → V) (y : V) :
    Finset (Sym2 V) :=
  (Conc.Medges c.mate).filter (fun e => ∀ v ∈ e.toFinset, ¬ ∃ t ≤ k, v ∈ node t) ∪
    ((range k).filter Even).image (fun t => s(src t, tgt t)) ∪
    (range (k + 1)).biUnion fun t => coverF c vs.length (node t) (liftVertex src tgt k y t)

/-- Augmenting (Subroutine 17.1): the partner array of the new matching; the tree is cleared. -/
def augment [Fintype V] (c : Conc V) (k : ℕ) (node : ℕ → Finset V) (src tgt : ℕ → V) (y : V) :
    Conc V :=
  { c with mate := mateOf vs (augM vs c k node src tgt y), O := ∅, I := ∅ }

/-- The path of an augmentation at event `Δ₁`: the parent edges from the root to the node of the
outer vertex `y` of weight `0`. -/
def augment1 [Fintype V] (c : Conc V) (y : V) : Conc V :=
  augment vs c ((c.chainL vs.length (c.top y)).length - 1)
    (Conc.nodeFn (c.chainL vs.length (c.top y))) (c.srcFn (c.chainL vs.length (c.top y)))
    (c.tgtFn (c.chainL vs.length (c.top y))) y

/-- The path of an augmentation at event `Δ₂`: the parent edges from the root to the node of the
outer vertex `u`, then the tight edge `uv` to the node of `v`, which no matched edge leaves. -/
def augment2 [Fintype V] (c : Conc V) (u v : V) : Conc V :=
  augment vs c ((c.chainL vs.length (c.top u)).length - 1 + 1)
    (fun t => if t ≤ (c.chainL vs.length (c.top u)).length - 1 then
      Conc.nodeFn (c.chainL vs.length (c.top u)) t else c.top v)
    (fun t => if t < (c.chainL vs.length (c.top u)).length - 1 then
      c.srcFn (c.chainL vs.length (c.top u)) t else u)
    (fun t => if t < (c.chainL vs.length (c.top u)).length - 1 then
      c.tgtFn (c.chainL vs.length (c.top u)) t else v) v

/-- A scan for a matched edge leaving the node `Y`. -/
def findMate (c : Conc V) (Y : Finset V) : Option V :=
  vs.find? fun c0 => decide (c.top c0 = Y) && (c.mate c0).any fun d => decide (c.top d ≠ Y)

/-- The operations charged for an augmentation on `n` vertices: the ancestor list (`3 n`), the
path and its vertices left to the path edges (`4 n`), the matchings of the path nodes (at most
`10 n` in all), the old matched edges off the path (at most `n` edges, each end tested against at
most `n + 1` path nodes), the partner array of the new matching (`n` vertices, each tested
against at most `n` edges), and the cleared labels. -/
def augmentCost (n : ℕ) : ℕ := 4 * n * n + 20 * n + 4

section Spec

variable {E w vs}

theorem subIdx_eq {cy : Cyc V} {s : V} {j : ℕ}
    (hj : (List.range cy.n).find? (fun i => decide (s ∈ cy.C i)) = some j) : subIdx cy s = j := by
  simp only [subIdx, hj, Option.getD_some]

theorem coverVertex_mem {T : Sym2 V → Prop} {Ω : Finset (Finset V)} {cyc : Finset V → Cyc V}
    (h : WF E T Ω cyc) {X : Finset V} (hX : X ∈ Ω) {s : V} {j : ℕ} (hsj : s ∈ (cyc X).C j)
    {i : ℕ} (hi : i < (cyc X).n) : coverVertex (cyc X) j s i ∈ (cyc X).C i := by
  have hn := h.n_pos hX
  simp only [coverVertex]
  split_ifs with h1 h2
  · exact h1 ▸ hsj
  · exact h.a_mem X hX i hi
  · have := h.b_mem X hX _ (prv_lt (i := i) hn)
    rwa [nxt_prv hi] at this

theorem covers_singleton {T : Sym2 V → Prop} {Ω : Finset (Finset V)} {cyc : Finset V → Cyc V}
    (h : WF E T Ω cyc) (v : V) : Covers E T Ω cyc {v} v ∅ := by
  refine ⟨⟨empty_subset _, by simp⟩, by simp, by simp, by simp [cover], ?_⟩
  intro B hB hBX
  have h1 := h.card_C_lt hB (h.n_pos hB)
  have h2 := card_le_card hBX
  have h3 := card_pos.mpr (h.C_nonempty hB (h.n_pos hB))
  rw [card_singleton] at h2
  omega

theorem liftVertex_mem {σ : State V} {k : ℕ} (P : APath E w σ k) {y : V}
    (hy : Even k → y ∈ P.node k) : ∀ t ≤ k, liftVertex P.src P.tgt k y t ∈ P.node t := by
  intro t ht
  unfold liftVertex
  by_cases ho : Odd t
  · have h1 : 1 ≤ t := by rcases ho with ⟨a, ha⟩; omega
    simp only [ho, ↓reduceIte]
    have := P.tgt_mem (t - 1) (by omega)
    rwa [show t - 1 + 1 = t by omega] at this
  · by_cases hk : t < k
    · simp only [ho, hk, ↓reduceIte]; exact P.src_mem t hk
    · simp only [ho, hk, ↓reduceIte]
      rw [show t = k by omega] at ho ⊢
      exact hy (Nat.not_odd_iff_even.mp ho)

variable [Fintype V]

/-- `coverF` covers a node around any of its vertices once it has as many levels as the node
has vertices. -/
theorem coverF_spec {c : Conc V} (hR : Rel E w c) :
    ∀ f X s, IsNode c.Ω X → s ∈ X → X.card ≤ f →
      Covers E (Tight w c.abs) c.Ω c.cyc X s (coverF c f X s)
  | 0, X, s, _, hs, hf => absurd hf (by have := card_pos.mpr ⟨s, hs⟩; omega)
  | f + 1, X, s, hX, hs, hf => by
    have wf : WF E (Tight w c.abs) c.Ω c.cyc := hR.inv.wf
    by_cases hXΩ : X ∈ c.Ω
    · obtain ⟨j, hj⟩ := find?_range_isSome (P := fun i => s ∈ (c.cyc X).C i)
        (wf.exists_idx hXΩ hs)
      obtain ⟨hjn, hjs⟩ := find?_range_some hj
      rw [coverF, ite_eq_left hXΩ, subIdx_eq hj]
      exact covers_step wf hXΩ hjn hjs _ fun i hi => coverF_spec hR f _ _ (wf.node X hXΩ i hi)
        (coverVertex_mem wf hXΩ hjs hi) (by have := wf.card_C_lt hXΩ hi; omega)
    · rcases hX with hX | ⟨v, rfl⟩
      · exact absurd hX hXΩ
      · rw [mem_singleton] at hs
        subst hs
        rw [coverF, ite_eq_right hXΩ]
        exact covers_singleton wf s

/-- `coverF` costs at most `10 |X| - 9` operations. -/
theorem coverCost_le {c : Conc V} (hR : Rel E w c) :
    ∀ f X s, IsNode c.Ω X → s ∈ X → X.card ≤ f → coverCost c f X s + 9 ≤ 10 * X.card
  | 0, X, s, _, hs, hf => absurd hf (by have := card_pos.mpr ⟨s, hs⟩; omega)
  | f + 1, X, s, hX, hs, hf => by
    have wf : WF E (Tight w c.abs) c.Ω c.cyc := hR.inv.wf
    by_cases hXΩ : X ∈ c.Ω
    · obtain ⟨j, hj⟩ := find?_range_isSome (P := fun i => s ∈ (c.cyc X).C i)
        (wf.exists_idx hXΩ hs)
      obtain ⟨hjn, hjs⟩ := find?_range_some hj
      rw [coverCost, ite_eq_left hXΩ, subIdx_eq hj]
      have hn := wf.three X hXΩ
      have hsum : ∑ i ∈ range (c.cyc X).n, ((c.cyc X).C i).card = X.card := by
        conv_rhs => rw [wf.union X hXΩ]
        rw [card_biUnion]
        intro i hi i' hi' hne
        exact disjoint_left.mpr fun v hv hv' => hne (wf.disj X hXΩ i (mem_range.mp hi) i'
          (mem_range.mp hi') v hv hv')
      have hih : ∑ i ∈ range (c.cyc X).n,
          (coverCost c f ((c.cyc X).C i) (coverVertex (c.cyc X) j s i) + 9) ≤
          ∑ i ∈ range (c.cyc X).n, 10 * ((c.cyc X).C i).card :=
        sum_le_sum fun i hi => coverCost_le hR f _ _ (wf.node X hXΩ i (mem_range.mp hi))
          (coverVertex_mem wf hXΩ hjs (mem_range.mp hi))
          (by have := wf.card_C_lt hXΩ (mem_range.mp hi); omega)
      rw [sum_add_distrib, ← mul_sum, hsum, sum_const, card_range, smul_eq_mul] at hih
      omega
    · rw [coverCost, ite_eq_right hXΩ]
      have := card_pos.mpr ⟨s, hs⟩
      omega

omit [DecidableEq V] in
theorem card_le_length (hvs : ∀ v, v ∈ vs) : Fintype.card V ≤ vs.length := by
  classical
  rw [← card_univ]
  exact (card_le_card fun v _ => List.mem_toFinset.mpr (hvs v)).trans (List.toFinset_card_le vs)

theorem augM_eq (c : Conc V) (k : ℕ) (node : ℕ → Finset V) (src tgt : ℕ → V) (y : V) :
    augM vs c k node src tgt y = liftM c.abs.M node src tgt k
      (fun t => coverF c vs.length (node t) (liftVertex src tgt k y t)) := by
  ext e
  simp only [augM, liftM, mem_union, mem_filter, Sym2.mem_toFinset]
  exact Iff.rfl

set_option linter.longDeclaration false in
/-- **Augmenting.** On a state with the invariants and an admissible tree, given a path of the
collapsed graph from the root that ends at a vertex `y` of weight `0` (even length) or at a node
no matched edge leaves (odd length), the arrays after `augment` represent the step
`Edmonds.Blossom.Step.augment` and keep the invariants. -/
theorem augment_spec (hE : Loopless E) (hvs : ∀ v, v ∈ vs) {c : Conc V} (hR : Rel E w c)
    (hr : c.top c.r ∈ c.O) (hxr : 0 < c.x c.r) {k : ℕ} (P : APath E w c.abs k) {y : V}
    (hy : Even k → y ∈ P.node k ∧ c.x y = 0)
    (hend : Odd k → ∀ e ∈ c.abs.M, ∀ u ∈ e, u ∈ P.node k → e.toFinset ⊆ P.node k) :
    Rel E w (augment vs c k P.node P.src P.tgt y) ∧
      Step E w c.abs (augment vs c k P.node P.src P.tgt y).abs := by
  have hv := hR.valid hr hxr
  have hroot : c.abs.r ∉ cover c.abs.M := hR.inv.root ⟨_, hr⟩
  have hN : ∀ t (_ : t ≤ k), Covers E (Tight w c.abs) c.abs.Ω c.abs.cyc (P.node t)
      (liftVertex P.src P.tgt k y t)
      (coverF c vs.length (P.node t) (liftVertex P.src P.tgt k y t)) :=
    fun t ht => coverF_spec hR _ _ _ (hR.inv.S_node _ (P.mem_S t ht))
      (liftVertex_mem P (fun h => (hy h).1) t ht) ((card_le_univ _).trans (card_le_length hvs))
  obtain ⟨hm, ht, hf, hc, -⟩ := lift_spec hR.inv hroot P hy hend hE _ hN
  rw [← augM_eq] at hm ht hf hc
  have hM := Medges_mateOf hvs hm hE
  have habs : (augment vs c k P.node P.src P.tgt y).abs =
      { c.abs with M := augM vs c k P.node P.src P.tgt y, O := ∅, I := ∅ } := by
    change State.mk (Conc.Medges (mateOf vs (augM vs c k P.node P.src P.tgt y))) _ _ _ _ _ _ _ _ =
      _
    rw [hM]
    rfl
  have hstep : Step E w c.abs (augment vs c k P.node P.src P.tgt y).abs := by
    rw [habs]; exact Step.augment hv _ hm ht hf hc
  refine ⟨⟨hstep.inv hE hR.inv, fun u v h => mateOf_symm hvs hm hE h,
    ⟨hR.stack.mem, hR.stack.chain⟩, fun h => ?_, fun h => ?_⟩, hstep⟩ <;>
  · obtain ⟨X, hX⟩ := h
    exact absurd hX (notMem_empty X)

/-- **Augmenting at event `Δ₁`.** -/
theorem augment1_spec (hE : Loopless E) (hvs : ∀ v, v ∈ vs) {c : Conc V} (hR : Rel E w c)
    (hr : c.top c.r ∈ c.O) (hxr : 0 < c.x c.r) {y : V} (hfind : find1 vs c = some y) :
    Rel E w (augment1 vs c y) ∧ Step E w c.abs (augment1 vs c y).abs := by
  have hy : c.top y ∈ c.O ∧ y ≠ c.r ∧ c.x y = 0 := by
    have := List.find?_some hfind; simpa using this
  obtain ⟨rk, hT⟩ := hR.tree ⟨_, hr⟩
  obtain ⟨hL, hlen, hlast, h0⟩ := chain_spec hR hT (card_le_length hvs) (Or.inl hy.1)
  have hk := (chainWalk hR hT _ hL hlen h0).lab _ le_rfl
  change (_ → Conc.nodeFn _ _ ∈ c.O) ∧ (_ → Conc.nodeFn _ _ ∈ c.I) at hk
  rw [Conc.nodeFn, hlast] at hk
  exact augment_spec hE hvs hR hr hxr
    ((chainWalk hR hT _ hL hlen h0).toAPath hR.inv (chainWalk_simple hR hT _ hL hlen h0))
    (fun _ => ⟨by change y ∈ Conc.nodeFn _ _; rw [Conc.nodeFn, hlast]; exact hR.mem_top y,
      hy.2.2⟩)
    (fun ho => absurd (hk.2 ho) (hR.inv.OI _ hy.1))

/-- **Augmenting at event `Δ₂`**, when no matched edge leaves the node of `v`. -/
theorem augment2_spec (hE : Loopless E) (hvs : ∀ v, v ∈ vs) {c : Conc V} (hR : Rel E w c)
    (hr : c.top c.r ∈ c.O) (hxr : 0 < c.x c.r) {u v : V} (hvO : c.top v ∉ c.O)
    (hvI : c.top v ∉ c.I) (hb2 : c.best2 v = some u) (hsl : c.slk w u v = 0)
    (hm : findMate vs c (c.top v) = none) :
    Rel E w (augment2 vs c u v) ∧ Step E w c.abs (augment2 vs c u v).abs := by
  have hO : c.O.Nonempty := ⟨_, hr⟩
  obtain ⟨huv, huO⟩ := ((hR.slack hO).best2 v hvO).mem hb2
  obtain ⟨rk, hT⟩ := hR.tree hO
  obtain ⟨hL, hlen, hlast, h0⟩ := chain_spec hR hT (card_le_length hvs) (Or.inl huO)
  have hk := (chainWalk hR hT _ hL hlen h0).lab _ le_rfl
  change (_ → Conc.nodeFn _ _ ∈ c.O) ∧ (_ → Conc.nodeFn _ _ ∈ c.I) at hk
  rw [Conc.nodeFn, hlast] at hk
  have hn : Even ((c.chainL vs.length (c.top u)).length - 1) := by
    rcases Nat.even_or_odd ((c.chainL vs.length (c.top u)).length - 1) with h | h
    · exact h
    · exact absurd (hk.2 h) (hR.inv.OI _ huO)
  have hne : c.top u ≠ c.top v := fun h => hvO (h ▸ huO)
  have ht : Tight w c.abs s(u, v) := (hR.tight_iff hne).mpr hsl
  have habM : s(u, v) ∉ c.abs.M := fun h => hvI ((hR.lab_of_mate (hR.mk_mem_M.mp h) hne).1 huO)
  have hend : ∀ e ∈ c.abs.M, ∀ a ∈ e, a ∈ c.top v → e.toFinset ⊆ c.top v := by
    intro e he a hae haY
    induction e using Sym2.ind with
    | mk p q =>
      have key : ∀ {a d : V}, c.mate a = some d → a ∈ c.top v → d ∈ c.top v := by
        intro a d had haY
        have hta : c.top a = c.top v := hR.top_eq (hR.top_mem_S v) haY
        by_contra hd
        have hne' : c.top d ≠ c.top v := fun h' => hd (h' ▸ hR.mem_top d)
        have := List.find?_eq_none.mp hm a (hvs a)
        simp [hta, had, hne'] at this
      have hpq := hR.mk_mem_M.mp he
      intro z hz
      rw [Sym2.mem_toFinset, Sym2.mem_iff] at hz
      rw [Sym2.mem_iff] at hae
      rcases hae with rfl | rfl <;> rcases hz with rfl | rfl
      · exact haY
      · exact key hpq haY
      · exact key (hR.mate_symm _ _ hpq) haY
      · exact haY
  exact augment_spec hE hvs hR hr hxr
    ((chainWalk hR hT _ hL hlen h0).extend hR.inv (chainWalk_simple hR hT _ hL hlen h0) hn
      (hR.top_mem_S v) hvO hvI
      (by change u ∈ Conc.nodeFn _ _; rw [Conc.nodeFn, hlast]; exact hR.mem_top u)
      (hR.mem_top v) huv ht habM)
    (fun he => absurd he (by rw [Nat.even_add_one]; exact not_not.mpr hn))
    (fun _ e he a hae haY => by
      have hlast : ¬ ((c.chainL vs.length (c.top u)).length - 1 + 1 ≤
          (c.chainL vs.length (c.top u)).length - 1) := by omega
      simp only [Walk.extend, hlast, ↓reduceIte] at haY ⊢
      exact hend e he a hae haY)

end Spec

end Impl

end Blossom

end Edmonds
