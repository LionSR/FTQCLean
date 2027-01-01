/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.BlossomImpl.Adjust
import FTQCLean.Binary.Matching.BlossomImpl.Expand

/-!
# Edmonds' algorithm with explicit data structures: augmenting

Subroutine 17.1 and steps 6(a) and 6(b) of Gottesman's Algorithm 17.6 (*Surviving as a Quantum
Computer in a Classical World*, 2026 draft, §17.2.2): the matching is reversed along the path of
parent edges from the root, extended by the detected edge in case `Δ₂`, and rebuilt inside every
node on the path around the vertex left to the path edges.

`Edmonds.Blossom.Impl.coverF` rebuilds the matching inside a node by the recursion of the
factor-criticality of blossoms (`Edmonds.Blossom.covers_step`). `Edmonds.Blossom.Impl.augment`
assembles the new matching (`Edmonds.Blossom.liftM`) and its partner array, and clears the tree;
`Edmonds.Blossom.Impl.augment_spec` proves that this is the step `Edmonds.Blossom.Step.augment`
and keeps the invariants.

The same steps are written in `Costed` (`Edmonds.Blossom.Impl.augment1C`, `augment2C`, built
from `coverFC` and `augMC`): the matching of a node `X` costs at most `17 f |X|` operations with
`f` levels (`Edmonds.Blossom.Impl.coverFC_cost_le`), and an augmentation at most `120 n²` on `n`
vertices (`Edmonds.Blossom.Impl.augment1C_cost_le`, `augment2C_cost_le`).
-/

namespace Edmonds

namespace Blossom

namespace Impl

open Finset

variable {V : Type} [DecidableEq V] (E : Finset (Sym2 V)) (w : Sym2 V → ℚ) (vs : List V)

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
  obtain ⟨hm, ht, hf, hc, -⟩ := lift_spec hR.inv hroot P hy hend _ hN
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

/-! ### Augmenting with its operation count -/

section Costed

open Costed

variable {E w}

/-- `subIdx` with its operation count: a scan of the cycle, with a read of each sub-node and a
test of the membership of the vertex in it. -/
def subIdxC (cy : Cyc V) (s : V) : Costed ℕ := do
  let o ← findC (fun i => do
    let X ← op (cy.C i)
    mem s X) (List.range cy.n)
  op (o.getD 0)

/-- `coverVertex` with its operation count. -/
def coverVertexC (cy : Cyc V) (j : ℕ) (s : V) (i : ℕ) : Costed V := do
  let e ← op (decide (i = j))
  if e then pure s else do
    let d ← op (off cy.n j i)
    let o ← op (decide (Odd d))
    if o then op (cy.a i) else do
      let p ← op (prv cy.n i)
      op (cy.b p)

/-- One sub-node in `coverFC`: the vertex left to the cycle edges, then the matching of the
sub-node by `rec`. -/
def coverSubC (rec : Finset V → V → Finset (Sym2 V) → Costed (Finset (Sym2 V))) (cy : Cyc V)
    (j : ℕ) (s : V) (M : Finset (Sym2 V)) (i : ℕ) : Costed (Finset (Sym2 V)) := do
  let v ← coverVertexC cy j s i
  rec (cy.C i) v M

/-- One cycle edge in `coverFC`: it is written into the matching when its distance from the
sub-node `j` is odd. -/
def coverEdgeC (cy : Cyc V) (j : ℕ) (M : Finset (Sym2 V)) (i : ℕ) :
    Costed (Finset (Sym2 V)) := do
  let d ← op (off cy.n j i)
  let o ← op (decide (Odd d))
  if o then do
    let e ← op (cy.edge i)
    op (M ∪ {e})
  else pure M

/-- `coverF` with its operation count, writing the matching into `M`: for a blossom, a read of
its cycle, the scan `subIdxC`, a pass over the sub-nodes with their matchings, and a pass over
the cycle edges. -/
def coverFC (c : Conc V) : ℕ → Finset V → V → Finset (Sym2 V) → Costed (Finset (Sym2 V))
  | 0, _, _, M => pure M
  | f + 1, X, s, M => do
    let b ← op (decide (X ∈ c.Ω))
    if b then do
      let cy ← op (c.cyc X)
      let j ← subIdxC cy s
      let M1 ← foldlC (coverSubC (coverFC c f) cy j s) (List.range cy.n) M
      foldlC (coverEdgeC cy j) (List.range cy.n) M1
    else pure M

theorem subIdxC_val (cy : Cyc V) (s : V) : (subIdxC cy s).val = subIdx cy s := by
  simp only [subIdxC, subIdx, bind_val, findC_val, op_val]
  rfl

omit [DecidableEq V] in
theorem coverVertexC_val (cy : Cyc V) (j : ℕ) (s : V) (i : ℕ) :
    (coverVertexC cy j s i).val = coverVertex cy j s i := by
  by_cases h1 : i = j
  · simp [coverVertexC, coverVertex, h1]
  · by_cases h2 : Odd (off cy.n j i) <;> simp [coverVertexC, coverVertex, h1, h2]

theorem coverEdgeC_val (cy : Cyc V) (j : ℕ) (M : Finset (Sym2 V)) (i : ℕ) :
    (coverEdgeC cy j M i).val = if Odd (off cy.n j i) then M ∪ {cy.edge i} else M := by
  by_cases h : Odd (off cy.n j i) <;> simp [coverEdgeC, h]

theorem coverFC_val (c : Conc V) :
    ∀ f X s M, (coverFC c f X s M).val = M ∪ coverF c f X s
  | 0, X, s, M => by simp [coverFC, coverF]
  | f + 1, X, s, M => by
    by_cases hX : X ∈ c.Ω
    · have h1 : ∀ M i, (coverSubC (coverFC c f) (c.cyc X) (subIdx (c.cyc X) s) s M i).val =
          M ∪ coverF c f ((c.cyc X).C i) (coverVertex (c.cyc X) (subIdx (c.cyc X) s) s i) := by
        intro M i
        simp only [coverSubC, bind_val, coverVertexC_val, coverFC_val c f]
      simp only [coverFC, coverF, bind_val, op_val, hX, decide_eq_true_eq, ↓reduceIte,
        subIdxC_val, foldlC_val, h1, coverEdgeC_val]
      rw [Costed.foldl_union_eq, Costed.foldl_ite_union_eq, List.toFinset_range, coverOf,
        union_assoc]
    · simp [coverFC, coverF, hX]

theorem subIdxC_cost_le (cy : Cyc V) (s : V) :
    (subIdxC cy s).cost ≤ ∑ i ∈ range cy.n, (cy.C i).card + 3 * cy.n + 1 := by
  have h := findC_cost_le_sum (fun i => (do
    let X ← op (cy.C i)
    mem s X : Costed Bool)) (l := List.range cy.n) (g := fun i => (cy.C i).card + 2)
    fun i _ => by simp only [bind_cost, op_cost, Costed.mem_cost, op_val]; omega
  rw [sum_map_range] at h
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul] at h
  simp only [subIdxC, bind_cost, op_cost]
  omega

omit [DecidableEq V] in
theorem coverVertexC_cost_le (cy : Cyc V) (j : ℕ) (s : V) (i : ℕ) :
    (coverVertexC cy j s i).cost ≤ 5 := by
  simp only [coverVertexC, bind_cost, op_cost]
  split
  · simp
  · simp only [bind_cost, op_cost]
    split <;> simp

theorem coverEdgeC_cost_le (cy : Cyc V) (j : ℕ) (M : Finset (Sym2 V)) (i : ℕ) :
    (coverEdgeC cy j M i).cost ≤ 4 := by
  simp only [coverEdgeC, bind_cost, op_cost]
  split <;> simp

/-- The matching of a node `X` with `f` levels costs at most `17 f |X|` operations: a blossom
pays at most `14` operations for each of its vertices and each of its sub-nodes, besides the
matchings of the sub-nodes. -/
theorem coverFC_cost_le {T : Sym2 V → Prop} {c : Conc V} (h : WF E T c.Ω c.cyc) :
    ∀ f X s M, IsNode c.Ω X → (coverFC c f X s M).cost ≤ 17 * f * X.card
  | 0, X, s, M, _ => by simp [coverFC]
  | f + 1, X, s, M, hX => by
    have hne := (h.node_nonempty hX).card_pos
    simp only [coverFC, bind_cost, op_cost]
    split
    · rename_i hb
      have hXΩ : X ∈ c.Ω := by simpa using hb
      have hn := h.three X hXΩ
      have hnX := n_le_card h hXΩ
      have hsum := sum_card_C h hXΩ
      have e1 := subIdxC_cost_le (c.cyc X) s
      have e2 := foldlC_cost_le_sum
        (coverSubC (coverFC c f) (c.cyc X) (subIdxC (c.cyc X) s).val s)
        (l := List.range (c.cyc X).n) (g := fun i => 5 + 17 * f * ((c.cyc X).C i).card)
        (fun M i hi => by
          have h1 := coverFC_cost_le h f ((c.cyc X).C i)
            (coverVertexC (c.cyc X) (subIdxC (c.cyc X) s).val s i).val M
            (h.node X hXΩ i (List.mem_range.mp hi))
          have h2 := coverVertexC_cost_le (c.cyc X) (subIdxC (c.cyc X) s).val s i
          simp only [coverSubC, bind_cost]
          omega) M
      have e3 := foldlC_cost_le (coverEdgeC (c.cyc X) (subIdxC (c.cyc X) s).val)
        (l := List.range (c.cyc X).n) (k := 4) (fun M i _ => coverEdgeC_cost_le _ _ M i)
        (foldlC (coverSubC (coverFC c f) (c.cyc X) (subIdxC (c.cyc X) s).val s)
          (List.range (c.cyc X).n) M).val
      rw [sum_map_range] at e2
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul, hsum] at e1 e2
      simp only [List.length_range] at e3
      simp only [bind_cost, op_cost, op_val]
      have e4 : 17 * (f + 1) * X.card = 17 * f * X.card + 17 * X.card := by ring
      omega
    · simp only [pure_cost]
      have := Nat.mul_pos (show 0 < 17 * (f + 1) by omega) hne
      omega

/-- The set of the vertices of the path nodes, built in one pass over the nodes. -/
def pathSetC (k : ℕ) (node : ℕ → Finset V) : Costed (Finset V) :=
  foldlC (fun U t => do
    let X ← op (node t)
    union U X) (List.range (k + 1)) ∅

theorem pathSetC_val (k : ℕ) (node : ℕ → Finset V) :
    (pathSetC k node).val = (range (k + 1)).biUnion node := by
  simp only [pathSetC, foldlC_val, bind_val, op_val, Costed.union_val]
  rw [Costed.foldl_union_eq, empty_union, List.toFinset_range]

theorem pathSetC_cost_le (k : ℕ) (node : ℕ → Finset V) :
    (pathSetC k node).cost ≤ ∑ t ∈ range (k + 1), (node t).card + 2 * (k + 1) := by
  have h := foldlC_cost_le_sum (fun U t => (do
    let X ← op (node t)
    union U X : Costed (Finset V))) (l := List.range (k + 1)) (g := fun t => (node t).card + 1)
    (fun _ t _ => by simp only [bind_cost, op_cost, Costed.union_cost, op_val]; omega) ∅
  rw [sum_map_range] at h
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul] at h
  change (pathSetC k node).cost ≤ _ at h
  omega

/-- The path vertices marked in an array of flags, written at the elements of `pathSetC`. -/
def pathMarkC (k : ℕ) (node : ℕ → Finset V) : Costed (V → Bool) := do
  let U ← pathSetC k node
  let p0 ← tab vs fun _ => op false
  patch U (fun _ => op true) p0

theorem pathMarkC_val (k : ℕ) (node : ℕ → Finset V) (v : V) :
    (pathMarkC vs k node).val v = decide (∃ t ≤ k, v ∈ node t) := by
  have hU : v ∈ (range (k + 1)).biUnion node ↔ ∃ t ≤ k, v ∈ node t := by
    simp only [mem_biUnion, mem_range, Nat.lt_add_one_iff]
  simp only [pathMarkC, bind_val, pathSetC_val, tab_val, patch_val, op_val]
  by_cases h : ∃ t ≤ k, v ∈ node t
  · simp only [hU, h, ↓reduceIte, decide_true]
  · simp only [hU, h, ↓reduceIte, decide_false]

theorem pathMarkC_cost_le (hvs : ∀ v, v ∈ vs) (k : ℕ) (node : ℕ → Finset V) :
    (pathMarkC vs k node).cost ≤
      ∑ t ∈ range (k + 1), (node t).card + 2 * (k + 1) + 4 * vs.length := by
  have h1 := pathSetC_cost_le k node
  have h2 := tab_cost_le vs (fun _ => op false) (k := 1) fun _ _ => le_refl 1
  have h3 := patch_cost_le (pathSetC k node).val (fun _ => op true)
    (tab vs fun _ => op false).val (k := 1) fun _ _ => le_refl 1
  have h4 : (pathSetC k node).val.card ≤ vs.length :=
    (card_le_card fun v _ => List.mem_toFinset.mpr (hvs v)).trans (List.toFinset_card_le vs)
  simp only [pathMarkC, bind_cost]
  omega

/-- One vertex in the pass for the old matched edges off the path: its partner is read, and the
edge to it is written into the matching when neither end is marked. -/
def oldEdgeC (c : Conc V) (onP : V → Bool) (M : Finset (Sym2 V)) (u : V) :
    Costed (Finset (Sym2 V)) := do
  let o ← op (c.mate u)
  let pu ← op (onP u)
  let pv ← op (o.elim true onP)
  op (M ∪ (if pu || pv then ∅ else o.elim ∅ fun v => {s(u, v)}))

theorem oldEdgeC_cost (c : Conc V) (onP : V → Bool) (M : Finset (Sym2 V)) (u : V) :
    (oldEdgeC c onP M u).cost = 4 := by
  simp [oldEdgeC]

theorem oldEdges_eq [Fintype V] (hvs : ∀ v, v ∈ vs) (c : Conc V) (P : V → Prop)
    [DecidablePred P] :
    (foldlC (oldEdgeC c fun v => decide (P v)) vs ∅).val =
      (Conc.Medges c.mate).filter fun e => ∀ v ∈ e.toFinset, ¬ P v := by
  simp only [foldlC_val, oldEdgeC, bind_val, op_val]
  rw [Costed.foldl_union_eq, empty_union]
  ext e
  simp only [mem_biUnion, List.mem_toFinset, mem_filter, Conc.Medges, mem_univ, true_and]
  constructor
  · rintro ⟨u, -, hu⟩
    cases hm : c.mate u with
    | none => simp [hm] at hu
    | some v =>
      simp only [hm, Option.elim_some] at hu
      split_ifs at hu with hP
      · simp at hu
      · simp only [mem_singleton] at hu
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hP
        subst hu
        exact ⟨⟨u, by simp [hm]⟩, by simp [hP.1, hP.2]⟩
  · rintro ⟨⟨u, hu⟩, hP⟩
    refine ⟨u, hvs u, ?_⟩
    cases hm : c.mate u with
    | none => simp [hm] at hu
    | some v =>
      simp only [hm, Option.elim_some, mem_singleton] at hu
      subst hu
      have h1 : ¬ P u := hP u (by simp)
      have h2 : ¬ P v := hP v (by simp)
      simp [h1, h2]

/-- One position in the pass for the path edges: the edge is written into the matching at an
even position. -/
def evenEdgeC (src tgt : ℕ → V) (M : Finset (Sym2 V)) (t : ℕ) : Costed (Finset (Sym2 V)) := do
  let ev ← op (decide (Even t))
  if ev then do
    let a ← op (src t)
    let b ← op (tgt t)
    op (M ∪ {s(a, b)})
  else pure M

theorem evenEdgeC_val (src tgt : ℕ → V) (M : Finset (Sym2 V)) (t : ℕ) :
    (evenEdgeC src tgt M t).val = if Even t then M ∪ {s(src t, tgt t)} else M := by
  by_cases h : Even t <;> simp [evenEdgeC, h]

theorem evenEdgeC_cost_le (src tgt : ℕ → V) (M : Finset (Sym2 V)) (t : ℕ) :
    (evenEdgeC src tgt M t).cost ≤ 4 := by
  simp only [evenEdgeC, bind_cost, op_cost]
  split <;> simp

/-- `liftVertex` with its operation count. -/
def liftVertexC (src tgt : ℕ → V) (k : ℕ) (y : V) (t : ℕ) : Costed V := do
  let o ← op (decide (Odd t))
  if o then op (tgt (t - 1)) else do
    let l ← op (decide (t < k))
    if l then op (src t) else pure y

omit [DecidableEq V] in
theorem liftVertexC_val (src tgt : ℕ → V) (k : ℕ) (y : V) (t : ℕ) :
    (liftVertexC src tgt k y t).val = liftVertex src tgt k y t := by
  by_cases h1 : Odd t
  · simp [liftVertexC, liftVertex, h1]
  · by_cases h2 : t < k <;> simp [liftVertexC, liftVertex, h1, h2]

omit [DecidableEq V] in
theorem liftVertexC_cost_le (src tgt : ℕ → V) (k : ℕ) (y : V) (t : ℕ) :
    (liftVertexC src tgt k y t).cost ≤ 3 := by
  simp only [liftVertexC, bind_cost, op_cost]
  split
  · simp
  · simp only [bind_cost, op_cost]
    split <;> simp

/-- One path node in `augMC`: a read of the node, the vertex left to the path edges, and the
matching of the node with `f` levels. -/
def coverNodeC (c : Conc V) (f k : ℕ) (node : ℕ → Finset V) (src tgt : ℕ → V) (y : V)
    (M : Finset (Sym2 V)) (t : ℕ) : Costed (Finset (Sym2 V)) := do
  let X ← op (node t)
  let v ← liftVertexC src tgt k y t
  coverFC c f X v M

theorem coverNodeC_val (c : Conc V) (f k : ℕ) (node : ℕ → Finset V) (src tgt : ℕ → V) (y : V)
    (M : Finset (Sym2 V)) (t : ℕ) :
    (coverNodeC c f k node src tgt y M t).val =
      M ∪ coverF c f (node t) (liftVertex src tgt k y t) := by
  simp only [coverNodeC, bind_val, op_val, liftVertexC_val, coverFC_val]

/-- `augM` with its operation count. The new matching is written into an `n × n` array of flags,
cleared first; the path vertices are marked; a pass over the vertices keeps the old matched edges
off the path; then the path edges at even positions and the matchings of the path nodes are
written. -/
def augMC (c : Conc V) (k : ℕ) (node : ℕ → Finset V) (src tgt : ℕ → V) (y : V) :
    Costed (Finset (Sym2 V)) := do
  let _ ← tab vs fun _ => tab vs fun _ => op false
  let onP ← pathMarkC vs k node
  let M0 ← foldlC (oldEdgeC c onP) vs ∅
  let M1 ← foldlC (evenEdgeC src tgt) (List.range k) M0
  foldlC (coverNodeC c vs.length k node src tgt y) (List.range (k + 1)) M1

theorem augMC_val [Fintype V] (hvs : ∀ v, v ∈ vs) (c : Conc V) (k : ℕ) (node : ℕ → Finset V)
    (src tgt : ℕ → V) (y : V) :
    (augMC vs c k node src tgt y).val = augM vs c k node src tgt y := by
  have hP : (pathMarkC vs k node).val = fun v => decide (∃ t ≤ k, v ∈ node t) :=
    funext (pathMarkC_val vs k node)
  simp only [augMC, bind_val, hP]
  rw [oldEdges_eq vs hvs c (fun v => ∃ t ≤ k, v ∈ node t)]
  simp only [foldlC_val, evenEdgeC_val, coverNodeC_val]
  rw [Costed.foldl_ite_union_eq, Costed.foldl_union_eq]
  simp only [List.toFinset_range]
  rfl

/-- Distinct nodes of `c.S` along a path are disjoint: together they have at most `n` vertices,
and at least one each. -/
theorem sum_card_node_le [Fintype V] (hvs : ∀ v, v ∈ vs) {c : Conc V} (hR : Rel E w c) {k : ℕ}
    {node : ℕ → Finset V} (hmem : ∀ t ≤ k, node t ∈ c.S)
    (hinj : ∀ t ≤ k, ∀ t' ≤ k, node t = node t' → t = t') :
    k + 1 ≤ ∑ t ∈ range (k + 1), (node t).card ∧
      ∑ t ∈ range (k + 1), (node t).card ≤ vs.length := by
  constructor
  · have := sum_le_sum fun t (ht : t ∈ range (k + 1)) => Nat.one_le_iff_ne_zero.mpr
      (card_pos.mpr (hR.inv.wf.node_nonempty
        (hR.inv.S_node _ (hmem t (Nat.lt_add_one_iff.mp (mem_range.mp ht)))))).ne'
    simpa using this
  · rw [← card_biUnion]
    · exact (card_le_univ _).trans (card_le_length hvs)
    · intro t ht t' ht' hne
      have h1 := Nat.lt_add_one_iff.mp (mem_range.mp ht)
      have h2 := Nat.lt_add_one_iff.mp (mem_range.mp ht')
      exact disjoint_left.mpr fun v hv hv' => hne (hinj t h1 t' h2
        ((hR.top_eq (hmem t h1) hv).symm.trans (hR.top_eq (hmem t' h2) hv')))

theorem augMC_cost_le [Fintype V] (hvs : ∀ v, v ∈ vs) {c : Conc V} (hR : Rel E w c) {k : ℕ}
    {node : ℕ → Finset V} (hmem : ∀ t ≤ k, node t ∈ c.S)
    (hinj : ∀ t ≤ k, ∀ t' ≤ k, node t = node t' → t = t') (src tgt : ℕ → V) (y : V) :
    (augMC vs c k node src tgt y).cost ≤ 19 * (vs.length * vs.length) + 23 * vs.length := by
  have wf : WF E (Tight w c.abs) c.Ω c.cyc := hR.inv.wf
  obtain ⟨hk, hS⟩ := sum_card_node_le vs hvs hR hmem hinj
  have e1 := tab_cost_le vs (fun _ => tab vs fun _ => op false) (k := vs.length * 2)
    fun _ _ => by simpa using tab_cost_le vs (fun _ => op false) (k := 1) fun _ _ => le_refl 1
  have e2 := pathMarkC_cost_le vs hvs k node
  have e3 := foldlC_cost_le (oldEdgeC c (pathMarkC vs k node).val) (l := vs) (k := 4)
    (fun M u _ => (oldEdgeC_cost c _ M u).le) ∅
  have e4 := foldlC_cost_le (evenEdgeC src tgt) (l := List.range k) (k := 4)
    (fun M t _ => evenEdgeC_cost_le src tgt M t)
    (foldlC (oldEdgeC c (pathMarkC vs k node).val) vs ∅).val
  have e5 := foldlC_cost_le_sum (coverNodeC c vs.length k node src tgt y)
    (l := List.range (k + 1)) (g := fun t => 4 + 17 * vs.length * (node t).card)
    (fun M t ht => by
      have ht' := Nat.lt_add_one_iff.mp (List.mem_range.mp ht)
      have h1 := coverFC_cost_le wf vs.length (node t) (liftVertexC src tgt k y t).val M
        (hR.inv.S_node _ (hmem t ht'))
      have h2 := liftVertexC_cost_le src tgt k y t
      simp only [coverNodeC, bind_cost, op_cost, op_val]
      omega)
    (foldlC (evenEdgeC src tgt) (List.range k)
      (foldlC (oldEdgeC c (pathMarkC vs k node).val) vs ∅).val).val
  rw [sum_map_range] at e5
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul] at e5
  simp only [List.length_range] at e4
  have f1 := Nat.mul_le_mul_left (17 * vs.length) hS
  simp only [augMC, bind_cost]
  linarith

/-- `augment` with its operation count: the new matching, its partner array (for each vertex a
scan of the vertices, reading the array of the matching), and the cleared labels. -/
def augmentC (c : Conc V) (k : ℕ) (node : ℕ → Finset V) (src tgt : ℕ → V) (y : V) :
    Costed (Conc V) := do
  let M ← augMC vs c k node src tgt y
  let mate' ← tab vs (mateOfC vs M)
  let O' ← Costed.sdiff c.O c.O
  let I' ← Costed.sdiff c.I c.I
  pure { c with mate := mate', O := O', I := I' }

theorem augmentC_val [Fintype V] (hvs : ∀ v, v ∈ vs) (c : Conc V) (k : ℕ)
    (node : ℕ → Finset V) (src tgt : ℕ → V) (y : V) :
    (augmentC vs c k node src tgt y).val = augment vs c k node src tgt y := by
  simp only [augmentC, bind_val, augMC_val vs hvs, tab_val, mateOfC_val, Costed.sdiff_val,
    Finset.sdiff_self, pure_val]
  rfl

theorem augmentC_cost_le [Fintype V] (hvs : ∀ v, v ∈ vs) {c : Conc V} (hR : Rel E w c) {k : ℕ}
    {node : ℕ → Finset V} (hmem : ∀ t ≤ k, node t ∈ c.S)
    (hinj : ∀ t ≤ k, ∀ t' ≤ k, node t = node t' → t = t') (src tgt : ℕ → V) (y : V) :
    (augmentC vs c k node src tgt y).cost ≤ 50 * (vs.length * vs.length) := by
  have e1 := augMC_cost_le vs hvs hR hmem hinj src tgt y
  have e2 := tab_cost_le vs (mateOfC vs (augMC vs c k node src tgt y).val)
    (k := vs.length * 2) fun u _ => mateOfC_cost_le vs _ u
  have hO := hR.card_O_le hvs
  have hI := hR.card_I_le hvs
  have f : vs.length ≤ vs.length * vs.length := Nat.le_mul_self _
  simp only [augmentC, bind_cost, Costed.sdiff_cost, pure_cost]
  linarith

/-- `augment1` with its operation count: the chain of nodes from the root to the node of `y`,
its length, the arrays of its nodes and of the ends of its edges, and `augmentC`. -/
def augment1C (c : Conc V) (y : V) : Costed (Conc V) := do
  let X ← op (c.top y)
  let L ← c.chainLC vs.length X
  let len ← lengthC L
  let k ← op (len - 1)
  let node ← Conc.nodeArrC L
  let src ← c.srcArrC L
  let tgt ← c.tgtArrC L
  augmentC vs c k node src tgt y

theorem augment1C_val [Fintype V] (hvs : ∀ v, v ∈ vs) (c : Conc V) (y : V) :
    (augment1C vs c y).val = augment1 vs c y := by
  simp only [augment1C, bind_val, op_val, Conc.chainLC_val, lengthC_val, Conc.nodeArrC_val,
    Conc.srcArrC_val, Conc.tgtArrC_val, augmentC_val vs hvs]
  rfl

theorem augment1C_cost_le [Fintype V] (hvs : ∀ v, v ∈ vs) {c : Conc V} (hR : Rel E w c)
    {y : V} (hy : c.top y ∈ c.O) :
    (augment1C vs c y).cost ≤ 120 * (vs.length * vs.length) := by
  have hn1 : 1 ≤ vs.length := List.length_pos_of_mem (hvs y)
  obtain ⟨rk, hT⟩ := hR.tree ⟨_, hy⟩
  obtain ⟨hL, hlen, -, h0⟩ := chain_spec hR hT (card_le_length hvs) (Or.inl hy)
  have e := augmentC_cost_le vs hvs hR (k := (c.chainL vs.length (c.top y)).length - 1)
    (node := Conc.nodeFn (c.chainL vs.length (c.top y)))
    (fun t ht => (chainWalk hR hT _ hL hlen h0).node_mem_S hR.inv ht)
    (chainWalk_simple hR hT _ hL hlen h0)
    (c.srcFn (c.chainL vs.length (c.top y))) (c.tgtFn (c.chainL vs.length (c.top y))) y
  have e1 := c.chainLC_cost_le vs.length (c.top y)
  have e2 := c.length_chainL_le vs.length (c.top y)
  have e3 := c.srcArrC_cost_le (c.chainL vs.length (c.top y))
  have e4 := c.tgtArrC_cost_le (c.chainL vs.length (c.top y))
  simp only [augment1C, bind_cost, op_cost, op_val, lengthC_cost, lengthC_val,
    Conc.chainLC_val, Conc.nodeArrC_cost, Conc.nodeArrC_val, Conc.srcArrC_val, Conc.tgtArrC_val]
  have f1 : vs.length ≤ vs.length * vs.length := Nat.le_mul_self _
  have f2 : 1 ≤ vs.length * vs.length := Nat.mul_le_mul hn1 hn1
  linarith

/-- An array extending `f` past the position `k`: `f t` for `t ≤ k` and `y` after, filled at `m`
positions (a comparison and a read at each). -/
def extLeC {α : Type} (m k : ℕ) (f : ℕ → α) (y : α) : Costed (ℕ → α) :=
  tab (List.range m) fun t => do
    let b ← op (decide (t ≤ k))
    if b then op (f t) else op y

/-- An array extending `f` from the position `k` on: `f t` for `t < k` and `y` after, filled at
`m` positions (a comparison and a read at each). -/
def extLtC {α : Type} (m k : ℕ) (f : ℕ → α) (y : α) : Costed (ℕ → α) :=
  tab (List.range m) fun t => do
    let b ← op (decide (t < k))
    if b then op (f t) else op y

theorem extLeC_val {α : Type} (m k : ℕ) (f : ℕ → α) (y : α) :
    (extLeC m k f y).val = fun t => if t ≤ k then f t else y := by
  funext t
  by_cases h : t ≤ k <;> simp [extLeC, h]

theorem extLtC_val {α : Type} (m k : ℕ) (f : ℕ → α) (y : α) :
    (extLtC m k f y).val = fun t => if t < k then f t else y := by
  funext t
  by_cases h : t < k <;> simp [extLtC, h]

theorem extLeC_cost_le {α : Type} (m k : ℕ) (f : ℕ → α) (y : α) :
    (extLeC m k f y).cost ≤ 3 * m := by
  have := tab_cost_le (List.range m) (fun t => (do
    let b ← op (decide (t ≤ k))
    if b then op (f t) else op y : Costed α)) (k := 2) fun t _ => by
      simp only [bind_cost, op_cost]
      split <;> simp
  simp only [List.length_range] at this
  change (extLeC m k f y).cost ≤ _ at this
  omega

theorem extLtC_cost_le {α : Type} (m k : ℕ) (f : ℕ → α) (y : α) :
    (extLtC m k f y).cost ≤ 3 * m := by
  have := tab_cost_le (List.range m) (fun t => (do
    let b ← op (decide (t < k))
    if b then op (f t) else op y : Costed α)) (k := 2) fun t _ => by
      simp only [bind_cost, op_cost]
      split <;> simp
  simp only [List.length_range] at this
  change (extLtC m k f y).cost ≤ _ at this
  omega

/-- `augment2` with its operation count: as `augment1C` for the chain to the node of `u`, with
the arrays extended by the node of `v` and the edge `uv`. -/
def augment2C (c : Conc V) (u v : V) : Costed (Conc V) := do
  let X ← op (c.top u)
  let L ← c.chainLC vs.length X
  let len ← lengthC L
  let k ← op (len - 1)
  let Y ← op (c.top v)
  let node0 ← Conc.nodeArrC L
  let src0 ← c.srcArrC L
  let tgt0 ← c.tgtArrC L
  let node ← extLeC (k + 2) k node0 Y
  let src ← extLtC (k + 1) k src0 u
  let tgt ← extLtC (k + 1) k tgt0 v
  augmentC vs c (k + 1) node src tgt v

theorem augment2C_val [Fintype V] (hvs : ∀ v, v ∈ vs) (c : Conc V) (u v : V) :
    (augment2C vs c u v).val = augment2 vs c u v := by
  simp only [augment2C, bind_val, op_val, Conc.chainLC_val, lengthC_val, Conc.nodeArrC_val,
    Conc.srcArrC_val, Conc.tgtArrC_val, extLeC_val, extLtC_val, augmentC_val vs hvs]
  rfl

theorem augment2C_cost_le [Fintype V] (hvs : ∀ v, v ∈ vs) {c : Conc V} (hR : Rel E w c)
    {u v : V} (huO : c.top u ∈ c.O) (hvO : c.top v ∉ c.O) (hvI : c.top v ∉ c.I) :
    (augment2C vs c u v).cost ≤ 120 * (vs.length * vs.length) := by
  have hn1 : 1 ≤ vs.length := List.length_pos_of_mem (hvs u)
  obtain ⟨rk, hT⟩ := hR.tree ⟨_, huO⟩
  have e1 := c.chainLC_cost_le vs.length (c.top u)
  have e2 := c.length_chainL_le vs.length (c.top u)
  have e3 := c.srcArrC_cost_le (c.chainL vs.length (c.top u))
  have e4 := c.tgtArrC_cost_le (c.chainL vs.length (c.top u))
  have hL := chain_spec hR hT (card_le_length hvs) (Or.inl huO)
  simp only [augment2C, bind_cost, op_cost, op_val, lengthC_cost, lengthC_val,
    Conc.chainLC_val, Conc.nodeArrC_cost, Conc.nodeArrC_val, Conc.srcArrC_val,
    Conc.tgtArrC_val, extLeC_val, extLtC_val]
  generalize c.chainL vs.length (c.top u) = L at e2 e3 e4 hL ⊢
  obtain ⟨hL, hlen, -, h0⟩ := hL
  have hWY : ∀ t ≤ L.length - 1, (chainWalk hR hT L hL hlen h0).node t ≠ c.top v :=
    fun t ht h => by
      rcases Nat.even_or_odd t with he | ho
      · exact hvO (h ▸ ((chainWalk hR hT L hL hlen h0).lab t ht).1 he)
      · exact hvI (h ▸ ((chainWalk hR hT L hL hlen h0).lab t ht).2 ho)
  have e := augmentC_cost_le vs hvs hR (k := L.length - 1 + 1)
    (node := fun t => if t ≤ L.length - 1 then Conc.nodeFn L t else c.top v)
    (fun t _ => by
      show (if t ≤ L.length - 1 then Conc.nodeFn L t else c.top v) ∈ c.S
      split_ifs with h
      · exact (chainWalk hR hT L hL hlen h0).node_mem_S hR.inv h
      · exact hR.top_mem_S v)
    (fun t _ t' _ heq => by
      by_cases h1 : t ≤ L.length - 1 <;> by_cases h2 : t' ≤ L.length - 1 <;>
        simp only [h1, h2, ↓reduceIte] at heq
      · exact chainWalk_simple hR hT L hL hlen h0 t h1 t' h2 heq
      · exact absurd heq (hWY t h1)
      · exact absurd heq.symm (hWY t' h2)
      · omega)
    (fun t => if t < L.length - 1 then c.srcFn L t else u)
    (fun t => if t < L.length - 1 then c.tgtFn L t else v) v
  have e5 := extLeC_cost_le (L.length - 1 + 2) (L.length - 1) (Conc.nodeFn L) (c.top v)
  have e6 := extLtC_cost_le (L.length - 1 + 1) (L.length - 1) (c.srcFn L) u
  have e7 := extLtC_cost_le (L.length - 1 + 1) (L.length - 1) (c.tgtFn L) v
  have f1 : vs.length ≤ vs.length * vs.length := Nat.le_mul_self _
  have f2 : 1 ≤ vs.length * vs.length := Nat.mul_le_mul hn1 hn1
  have f3 : L.length - 1 ≤ L.length := Nat.sub_le _ _
  linarith

/-- `findMate` with its operation count: a scan of the vertices, with two reads at each and, at a
matched vertex, a read and a comparison of nodes. -/
def findMateC (c : Conc V) (Y : Finset V) : Costed (Option V) :=
  findC (fun c0 => do
    let X ← op (c.top c0)
    let o ← op (c.mate c0)
    let Z ← op (o.elim Y c.top)
    op (decide (X = Y) && !decide (Z = Y))) vs

theorem findMateC_val (c : Conc V) (Y : Finset V) :
    (findMateC vs c Y).val = findMate vs c Y := by
  simp only [findMateC, findC_val, findMate, bind_val, op_val]
  congr 1
  funext c0
  cases c.mate c0 with
  | none => simp
  | some d =>
    simp only [Option.elim_some, Option.any_some, decide_not]
    rfl

theorem findMateC_cost_le (c : Conc V) (Y : Finset V) :
    (findMateC vs c Y).cost ≤ 5 * vs.length := by
  have := findC_cost_le (l := vs) (k := 4) (fun c0 => (do
    let X ← op (c.top c0)
    let o ← op (c.mate c0)
    let Z ← op (o.elim Y c.top)
    op (decide (X = Y) && !decide (Z = Y)) : Costed Bool)) fun c0 _ => by simp
  change (findMateC vs c Y).cost ≤ _ at this
  omega

end Costed


end Impl

end Blossom

end Edmonds
