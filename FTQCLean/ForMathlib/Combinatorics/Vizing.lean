/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card

/-!
# Vizing's edge-colouring theorem

Every finite simple graph of maximum degree at most `K` admits a proper edge colouring with
`K + 1` colours (each colour class is a matching).

The proof follows the standard Vizing-fan and Kempe-component recolouring argument:
1. Every connected component of a finite graph of maximum degree at most `2` has at most two
   vertices of degree at most `1` (by growing a spanning tree to get `|V| ≤ |E| + 1` and applying
   the handshaking lemma).
2. Given a partial proper `(K + 1)`-edge colouring and an uncoloured edge `{x, y₀}`, grow a
   maximal Vizing fan `F = [y₀, y₁, …, y_k]` around `x`. Either a colour missing at `y_k` is also
   missing at `x` (allowing an immediate fan shift), or it appears on `{x, y_j}` (`1 ≤ j < k`),
   so `x`, `y_{j-1}`, `y_k` are three distinct vertices of degree at most `1` in the
   `(α, β)`-Kempe subgraph (`α` missing at `x`, `β` missing at `y_{j-1}` and `y_k`). Hence `x`
   cannot lie in the same Kempe component as both `y_{j-1}` and `y_k`; swapping `α ↔ β` on the
   component separated from `x` makes `α` available at the end of the corresponding sub-fan and
   completes the shift.

Sources:
* V. G. Vizing, *On an estimate of the chromatic class of a p-graph*, Diskret. Analiz 3 (1964),
  25–30;
* R. Diestel, *Graph Theory*, Theorem 5.3.2;
* H. Yamasaki, M. Koashi, *Time-efficient constant-space-overhead fault-tolerant quantum
  computation* (`2207.08826v3`), Section `main_file.tex`, lines 2351–2357 (edge colouring of
  the register-interaction graph with `K + 1` colours).

## Main statements

* `SimpleGraph.exists_edgeColoring_vizing`: every finite simple graph of maximum degree at most
  `K` has a proper `(K + 1)`-edge colouring `c : Sym2 V → Fin (K + 1)`.
-/

open Finset

namespace Vizing

/-! ### Graphs of maximum degree at most 2 -/

section DegLeTwo

variable {V : Type*}

private lemma exists_adj_of_walk_mem_notMem {H : SimpleGraph V} {U : Finset V}
    {a b : V} (W : H.Walk a b) (ha : a ∈ U) (hb : b ∉ U) :
    ∃ p ∈ U, ∃ q, q ∉ U ∧ H.Adj p q := by
  classical
  induction W with
  | nil => exact (hb ha).elim
  | @cons u v c hadj W' ih =>
    by_cases hv : v ∈ U
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

/-- Every connected component `K` of a finite graph `H` satisfies `K.card ≤ E_K.card + 1`, where
`E_K` is the set of edges of `H` with both endpoints in `K`. -/
private lemma card_component_le_card_edges_add_one [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (v₀ : V) :
    open scoped Classical in
    let K := univ.filter fun u => H.Reachable v₀ u
    let EK := H.edgeFinset.filter fun e => ∀ w ∈ e, w ∈ K
    K.card ≤ EK.card + 1 := by
  classical
  set K : Finset V := univ.filter fun u => H.Reachable v₀ u
  set EK : Finset (Sym2 V) := H.edgeFinset.filter fun e => ∀ w ∈ e, w ∈ K
  suffices hgrow : ∀ (n : ℕ) (T : Finset V) (F : Finset (Sym2 V)),
      T ⊆ K → v₀ ∈ T → F ⊆ EK → (∀ e ∈ F, ∀ w ∈ e, w ∈ T) →
      T.card = F.card + 1 → (K \ T).card = n →
      ∃ F' ⊆ EK, K.card = F'.card + 1 by
    have hv₀K : v₀ ∈ K := mem_filter.2 ⟨mem_univ _, SimpleGraph.Reachable.refl v₀⟩
    obtain ⟨F', hF'sub, hF'card⟩ := hgrow (K \ {v₀}).card {v₀} ∅
      (singleton_subset_iff.2 hv₀K) (mem_singleton_self v₀) (empty_subset _)
      (fun _ h => (notMem_empty _ h).elim) (by simp) rfl
    dsimp only
    rw [hF'card]
    exact Nat.add_le_add_right (card_le_card hF'sub) 1
  intro n
  induction n with
  | zero =>
    intro T F hTK _ hFEK _ hcard hrem
    have hKT : K = T := Subset.antisymm (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hrem)) hTK
    exact ⟨F, hFEK, hKT ▸ hcard⟩
  | succ n ih =>
    intro T F hTK hv₀T hFEK hFT hcard hrem
    obtain ⟨w, hw⟩ := card_pos.1 (show 0 < (K \ T).card by omega)
    obtain ⟨hwK, hwT⟩ := mem_sdiff.1 hw
    obtain ⟨W⟩ := (mem_filter.1 hwK).2
    obtain ⟨p, hpT, q, hqT, hadj⟩ := exists_adj_of_walk_mem_notMem W hv₀T hwT
    have hpK : p ∈ K := hTK hpT
    have hqK : q ∈ K := mem_filter.2 ⟨mem_univ _, (mem_filter.1 hpK).2.trans hadj.reachable⟩
    have heEK : s(p, q) ∈ EK := by
      refine mem_filter.2 ⟨H.mem_edgeFinset.2 hadj, fun x hx => ?_⟩
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact hpK
      · exact hqK
    have heF : s(p, q) ∉ F := fun h => hqT (hFT _ h q (Sym2.mem_mk_right p q))
    have hT'sub : insert q T ⊆ K := insert_subset_iff.2 ⟨hqK, hTK⟩
    have hF'sub : insert s(p, q) F ⊆ EK := insert_subset_iff.2 ⟨heEK, hFEK⟩
    have hF'T' : ∀ e ∈ insert s(p, q) F, ∀ x ∈ e, x ∈ insert q T := by
      intro e he x hx
      rcases mem_insert.1 he with rfl | heF'
      · rcases Sym2.mem_iff.1 hx with hxp | hxq
        · rw [hxp]; exact mem_insert_of_mem hpT
        · rw [hxq]; exact mem_insert_self q T
      · exact mem_insert_of_mem (hFT e heF' x hx)
    have hcard' : (insert q T).card = (insert s(p, q) F).card + 1 := by
      rw [card_insert_of_notMem hqT, card_insert_of_notMem heF, hcard]
    have hrem' : (K \ insert q T).card = n := by
      have h1 : K \ insert q T = (K \ T).erase q := by
        ext x; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
      rw [h1, card_erase_of_mem (mem_sdiff.2 ⟨hqK, hqT⟩), hrem]
      omega
    exact ih (insert q T) (insert s(p, q) F) hT'sub (mem_insert_of_mem hv₀T) hF'sub hF'T' hcard'
      hrem'

/-- Handshaking lemma restricted to a connected component `K` of `H`. -/
private lemma sum_deg_component_eq_twice_edges [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (v₀ : V) :
    open scoped Classical in
    let K := univ.filter fun u => H.Reachable v₀ u
    let EK := H.edgeFinset.filter fun e => ∀ w ∈ e, w ∈ K
    ∑ u ∈ K, (H.neighborFinset u).card = 2 * EK.card := by
  classical
  set K : Finset V := univ.filter fun u => H.Reachable v₀ u
  set EK : Finset (Sym2 V) := H.edgeFinset.filter fun e => ∀ w ∈ e, w ∈ K
  have h1 : ∑ u ∈ K, (H.neighborFinset u).card =
      ∑ u ∈ K, ∑ e ∈ EK, if u ∈ e then 1 else 0 := by
    refine sum_congr rfl fun u hu => ?_
    rw [H.card_neighborFinset_eq_degree, ← H.card_incidenceFinset_eq_degree, ← card_filter]
    congr 1
    ext e
    simp only [EK, mem_filter, SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_edgeFinset]
    constructor
    · intro ⟨he, hue⟩
      refine ⟨⟨he, fun w hw => ?_⟩, hue⟩
      obtain ⟨x, hx, rfl⟩ := Sym2.mem_iff_exists.1 hue
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact hu
      · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2.trans (H.mem_edgeSet.1 he).reachable⟩
    · rintro ⟨⟨he, -⟩, hue⟩
      exact ⟨he, hue⟩
  dsimp only
  rw [h1, sum_comm]
  have h2 : ∀ e ∈ EK, (∑ u ∈ K, if u ∈ e then 1 else 0) = 2 := by
    intro e he
    obtain ⟨heE, heK⟩ := mem_filter.1 he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := (H.mem_edgeFinset.1 heE).ne
      have haK : a ∈ K := heK a (Sym2.mem_mk_left a b)
      have hbK : b ∈ K := heK b (Sym2.mem_mk_right a b)
      rw [← card_filter]
      have hset : (K.filter fun u => u ∈ s(a, b)) = {a, b} := by
        ext u
        simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
        constructor
        · exact And.right
        · rintro (rfl | rfl)
          · exact ⟨haK, Or.inl rfl⟩
          · exact ⟨hbK, Or.inr rfl⟩
      rw [hset, card_pair hab]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

/-- In a finite graph `H` of maximum degree at most `2`, three pairwise distinct vertices of
degree at most `1` cannot all belong to the same connected component. -/
private lemma not_all_three_reachable_of_deg_le_two [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj]
    (hdeg : ∀ v, (H.neighborFinset v).card ≤ 2) {u₁ u₂ u₃ : V}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hd1 : (H.neighborFinset u₁).card ≤ 1)
    (hd2 : (H.neighborFinset u₂).card ≤ 1)
    (hd3 : (H.neighborFinset u₃).card ≤ 1) :
    ¬ (H.Reachable u₁ u₂ ∧ H.Reachable u₁ u₃) := by
  classical
  rintro ⟨hr12, hr13⟩
  set K : Finset V := univ.filter fun u => H.Reachable u₁ u
  set EK : Finset (Sym2 V) := H.edgeFinset.filter fun e => ∀ w ∈ e, w ∈ K
  have htree := card_component_le_card_edges_add_one H u₁
  have hhand := sum_deg_component_eq_twice_edges H u₁
  change K.card ≤ EK.card + 1 at htree
  change ∑ u ∈ K, (H.neighborFinset u).card = 2 * EK.card at hhand
  have hsum_def : ∑ u ∈ K, (2 - (H.neighborFinset u).card) + ∑ u ∈ K, (H.neighborFinset u).card =
      2 * K.card := by
    rw [← sum_add_distrib]
    calc ∑ u ∈ K, ((2 - (H.neighborFinset u).card) + (H.neighborFinset u).card)
        = ∑ _u ∈ K, 2 := sum_congr rfl fun u _ => Nat.sub_add_cancel (hdeg u)
      _ = 2 * K.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hle2 : ∑ u ∈ K, (2 - (H.neighborFinset u).card) ≤ 2 := by omega
  have h3sub : ({u₁, u₂, u₃} : Finset V) ⊆ K.filter fun u => (H.neighborFinset u).card ≤ 1 := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with h | h | h
    · rw [h]; exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, SimpleGraph.Reachable.refl u₁⟩, hd1⟩
    · rw [h]; exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hr12⟩, hd2⟩
    · rw [h]; exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hr13⟩, hd3⟩
  have hcard3 : 3 ≤ (K.filter fun u => (H.neighborFinset u).card ≤ 1).card := by
    have hpair : ({u₁, u₂, u₃} : Finset V).card = 3 := by
      rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
    exact hpair ▸ card_le_card h3sub
  have hfilt_le : (K.filter fun u => (H.neighborFinset u).card ≤ 1).card ≤
      ∑ u ∈ K, (2 - (H.neighborFinset u).card) := by
    calc (K.filter fun u => (H.neighborFinset u).card ≤ 1).card
        = ∑ _u ∈ K.filter (fun u => (H.neighborFinset u).card ≤ 1), 1 := by simp
      _ ≤ ∑ u ∈ K.filter (fun u => (H.neighborFinset u).card ≤ 1),
            (2 - (H.neighborFinset u).card) := by
          refine sum_le_sum fun u hu => ?_
          have := (mem_filter.1 hu).2
          omega
      _ ≤ ∑ u ∈ K, (2 - (H.neighborFinset u).card) :=
          sum_le_sum_of_subset (filter_subset _ _)
  omega

end DegLeTwo

/-! ### Partial proper edge colourings, Kempe components, and Vizing fans -/

section Coloring

variable {V : Type*}

/-- A partial proper `(K + 1)`-edge colouring of `G`. -/
private structure PartialEdgeColoring (G : SimpleGraph V) (K : ℕ) where
  col : Sym2 V → Option (Fin (K + 1))
  mem_edge : ∀ e a, col e = some a → e ∈ G.edgeSet
  proper : ∀ e f a, col e = some a → col f = some a → e ≠ f → ∀ v ∈ e, v ∉ f

namespace PartialEdgeColoring

variable {G : SimpleGraph V} {K : ℕ}

/-- Colour `α` is missing at vertex `v` if no edge incident to `v` has colour `α`. -/
def IsMissing (c : PartialEdgeColoring G K) (v : V) (α : Fin (K + 1)) : Prop :=
  ∀ u : V, c.col s(v, u) ≠ some α

lemma unique_neighbor (c : PartialEdgeColoring G K) {v u₁ u₂ : V} {α : Fin (K + 1)}
    (h₁ : c.col s(v, u₁) = some α) (h₂ : c.col s(v, u₂) = some α) : u₁ = u₂ := by
  by_contra hne
  have hene : s(v, u₁) ≠ s(v, u₂) := fun h => by
    rcases Sym2.eq_iff.1 h with ⟨_, h'⟩ | ⟨hvu₂, hu₁v⟩
    · exact hne h'
    · exact hne (hu₁v.trans hvu₂)
  exact c.proper _ _ _ h₁ h₂ hene v (Sym2.mem_mk_left v u₁) (Sym2.mem_mk_left v u₂)

lemma exists_isMissing [Fintype V] [DecidableRel G.Adj] (c : PartialEdgeColoring G K)
    (hK : ∀ v, (G.neighborFinset v).card ≤ K) (v : V) :
    ∃ α : Fin (K + 1), c.IsMissing v α := by
  classical
  set used : Finset (Fin (K + 1)) :=
    (G.neighborFinset v).biUnion fun u => (c.col s(v, u)).toFinset
  have hcard : used.card ≤ (G.neighborFinset v).card := by
    calc used.card ≤ ∑ u ∈ G.neighborFinset v, ((c.col s(v, u)).toFinset).card := card_biUnion_le
      _ ≤ ∑ _u ∈ G.neighborFinset v, 1 := by
          refine sum_le_sum fun u _ => ?_
          cases c.col s(v, u) <;> simp
      _ = (G.neighborFinset v).card := by simp
  have hlt : used.card < (univ : Finset (Fin (K + 1))).card := by
    rw [card_univ, Fintype.card_fin]
    have := hK v
    omega
  obtain ⟨α, -, hα⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨α, fun u hu => hα (mem_biUnion.2 ⟨u, ?_, by simp [hu]⟩)⟩
  exact (G.mem_neighborFinset v u).2 (G.mem_edgeSet.1 (c.mem_edge _ _ hu))

/-- Recolour (or colour) a single edge `s(x, y)` with a colour `α` missing at both `x` and `y`. -/
noncomputable def setEdge (c : PartialEdgeColoring G K) {x y : V} (hadj : G.Adj x y)
    {α : Fin (K + 1)} (hx : c.IsMissing x α) (hy : c.IsMissing y α) :
    PartialEdgeColoring G K := by
  classical
  refine
    { col := fun e => if e = s(x, y) then some α else c.col e
      mem_edge := fun e a he => ?_
      proper := fun e f a he hf hef v hve hvf => ?_ }
  · split_ifs at he with hxy
    · rw [hxy]; exact hadj
    · exact c.mem_edge e a he
  · by_cases h1 : e = s(x, y) <;> by_cases h2 : f = s(x, y)
    · exact hef (h1.trans h2.symm)
    · rw [ite_eq_left h1] at he
      rw [ite_eq_right h2] at hf
      have ha : α = a := Option.some.inj he
      subst ha
      rw [h1] at hve
      obtain ⟨w, -, rfl⟩ := Sym2.mem_iff_exists.1 hvf
      rcases Sym2.mem_iff.1 hve with rfl | rfl
      · exact hx w hf
      · exact hy w hf
    · rw [ite_eq_right h1] at he
      rw [ite_eq_left h2] at hf
      have ha : α = a := Option.some.inj hf
      subst ha
      rw [h2] at hvf
      obtain ⟨w, -, rfl⟩ := Sym2.mem_iff_exists.1 hve
      rcases Sym2.mem_iff.1 hvf with rfl | rfl
      · exact hx w he
      · exact hy w he
    · rw [ite_eq_right h1] at he
      rw [ite_eq_right h2] at hf
      exact c.proper e f a he hf hef v hve hvf

/-- Swap two colours `α` and `β`, leaving all other colours fixed. -/
def swapColor (α β γ : Fin (K + 1)) : Fin (K + 1) :=
  if γ = α then β else if γ = β then α else γ

lemma swapColor_invol (α β γ : Fin (K + 1)) : swapColor α β (swapColor α β γ) = γ := by
  unfold swapColor
  split_ifs <;> simp_all

lemma swapColor_of_ne {α β γ : Fin (K + 1)} (hα : γ ≠ α) (hβ : γ ≠ β) :
    swapColor α β γ = γ := by
  simp [swapColor, hα, hβ]

/-- The `(α, β)`-Kempe subgraph induced by edges of colour `α` or `β`. -/
def kempeGraph (c : PartialEdgeColoring G K) (α β : Fin (K + 1)) : SimpleGraph V where
  Adj u w := c.col s(u, w) = some α ∨ c.col s(u, w) = some β
  symm := ⟨fun u w h => by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun u h => by
    rcases h with h | h
    · exact G.loopless.irrefl u (G.mem_edgeSet.1 (c.mem_edge _ _ h))
    · exact G.loopless.irrefl u (G.mem_edgeSet.1 (c.mem_edge _ _ h))⟩

lemma kempeGraph_deg_le_two [Fintype V] (c : PartialEdgeColoring G K) (α β : Fin (K + 1))
    [DecidableRel (c.kempeGraph α β).Adj] (u : V) :
    ((c.kempeGraph α β).neighborFinset u).card ≤ 2 := by
  classical
  set A := (c.kempeGraph α β).neighborFinset u |>.filter fun w => c.col s(u, w) = some α
  set B := (c.kempeGraph α β).neighborFinset u |>.filter fun w => c.col s(u, w) = some β
  have hsub : (c.kempeGraph α β).neighborFinset u ⊆ A ∪ B := by
    intro w hw
    rcases (SimpleGraph.mem_neighborFinset _ u w).1 hw with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨hw, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hw, h⟩)
  have hA : A.card ≤ 1 := card_le_one.2 fun w₁ hw₁ w₂ hw₂ =>
    c.unique_neighbor (mem_filter.1 hw₁).2 (mem_filter.1 hw₂).2
  have hB : B.card ≤ 1 := card_le_one.2 fun w₁ hw₁ w₂ hw₂ =>
    c.unique_neighbor (mem_filter.1 hw₁).2 (mem_filter.1 hw₂).2
  exact (card_le_card hsub).trans ((card_union_le A B).trans (Nat.add_le_add hA hB))

lemma kempeGraph_deg_le_one_of_isMissing_left [Fintype V] (c : PartialEdgeColoring G K)
    {α β : Fin (K + 1)} [DecidableRel (c.kempeGraph α β).Adj] {u : V} (h : c.IsMissing u α) :
    ((c.kempeGraph α β).neighborFinset u).card ≤ 1 := by
  refine card_le_one.2 fun w₁ hw₁ w₂ hw₂ => ?_
  have h1 := ((SimpleGraph.mem_neighborFinset _ u w₁).1 hw₁).resolve_left (h w₁)
  have h2 := ((SimpleGraph.mem_neighborFinset _ u w₂).1 hw₂).resolve_left (h w₂)
  exact c.unique_neighbor h1 h2

lemma kempeGraph_deg_le_one_of_isMissing_right [Fintype V] (c : PartialEdgeColoring G K)
    {α β : Fin (K + 1)} [DecidableRel (c.kempeGraph α β).Adj] {u : V} (h : c.IsMissing u β) :
    ((c.kempeGraph α β).neighborFinset u).card ≤ 1 := by
  refine card_le_one.2 fun w₁ hw₁ w₂ hw₂ => ?_
  have h1 := ((SimpleGraph.mem_neighborFinset _ u w₁).1 hw₁).resolve_right (h w₁)
  have h2 := ((SimpleGraph.mem_neighborFinset _ u w₂).1 hw₂).resolve_right (h w₂)
  exact c.unique_neighbor h1 h2

/-- Swap `α ↔ β` on the `(α, β)`-Kempe connected component of `v₀`. -/
noncomputable def swapOnComponent (c : PartialEdgeColoring G K) (α β : Fin (K + 1)) (v₀ : V) :
    PartialEdgeColoring G K := by
  classical
  refine
    { col := fun e =>
        if (∃ u ∈ e, (c.kempeGraph α β).Reachable v₀ u) then (c.col e).map (swapColor α β)
        else c.col e
      mem_edge := fun e a he => ?_
      proper := fun e f a he hf hef v hve hvf => ?_ }
  · split_ifs at he with hreach
    · cases hc : c.col e with
      | none => simp [hc] at he
      | some γ => exact c.mem_edge e γ hc
    · exact c.mem_edge e a he
  · have hstep : ∀ g γ,
        (if (∃ u ∈ g, (c.kempeGraph α β).Reachable v₀ u) then (c.col g).map (swapColor α β)
          else c.col g) = some γ →
        v ∈ g →
        c.col g = some (if (c.kempeGraph α β).Reachable v₀ v then swapColor α β γ else γ) := by
      intro g γ hg hvg
      by_cases hγ : γ = α ∨ γ = β
      · have hkempe : ∀ x ∈ g, ∀ y ∈ g, x ≠ y → (c.kempeGraph α β).Adj x y := by
          intro x hxg y hyg hxy
          have hg_eq : g = s(x, y) := by
            induction g using Sym2.ind with
            | _ a b =>
              rcases Sym2.mem_iff.1 hxg with rfl | rfl <;> rcases Sym2.mem_iff.1 hyg with rfl | rfl
              · exact (hxy rfl).elim
              · rfl
              · exact Sym2.eq_swap
              · exact (hxy rfl).elim
          rw [hg_eq] at hg
          split_ifs at hg with hr
          · cases hc : c.col s(x, y) with
            | none => simp [hc] at hg
            | some δ =>
              rw [hc, Option.map_some] at hg
              have hδ : swapColor α β δ = γ := Option.some.inj hg
              have hδ' : δ = swapColor α β γ := by rw [← hδ, swapColor_invol]
              change c.col s(x, y) = some α ∨ c.col s(x, y) = some β
              rw [hc, hδ']
              rcases hγ with hγα | hγβ
              · rw [hγα]; right; simp [swapColor]
              · rw [hγβ]
                by_cases hαβ : α = β
                · rw [hαβ]; left; simp [swapColor]
                · left; simp [swapColor, Ne.symm hαβ]
          · change c.col s(x, y) = some α ∨ c.col s(x, y) = some β
            rcases hγ with rfl | rfl <;> simp [hg]
        have hiff : (∃ u ∈ g, (c.kempeGraph α β).Reachable v₀ u) ↔
            (c.kempeGraph α β).Reachable v₀ v := by
          constructor
          · rintro ⟨u, hug, hru⟩
            by_cases huv : u = v
            · exact huv ▸ hru
            · exact hru.trans (hkempe u hug v hvg huv).reachable
          · intro hrv
            exact ⟨v, hvg, hrv⟩
        rw [if_congr hiff rfl rfl] at hg
        split_ifs at hg ⊢ with hrv
        · cases hc : c.col g with
          | none => simp [hc] at hg
          | some δ =>
            rw [hc, Option.map_some] at hg
            have hδ : swapColor α β δ = γ := Option.some.inj hg
            rw [← hδ, swapColor_invol]
        · exact hg
      · push Not at hγ
        have hswap : swapColor α β γ = γ := swapColor_of_ne hγ.1 hγ.2
        have hcol : c.col g = some γ := by
          split_ifs at hg with hr
          · cases hc : c.col g with
            | none => simp [hc] at hg
            | some δ =>
              rw [hc, Option.map_some] at hg
              have hδ : swapColor α β δ = γ := Option.some.inj hg
              have hδ' : δ = swapColor α β γ := by rw [← hδ, swapColor_invol]
              rw [hδ', hswap]
          · exact hg
        split_ifs <;> simp [hcol, hswap]
    exact c.proper e f _ (hstep e a he hve) (hstep f a hf hvf) hef v hve hvf

lemma swapOnComponent_isSome (c : PartialEdgeColoring G K) (α β : Fin (K + 1)) (v₀ : V)
    (e : Sym2 V) : ((c.swapOnComponent α β v₀).col e).isSome ↔ (c.col e).isSome := by
  classical
  dsimp only [swapOnComponent]
  split_ifs with h
  · cases c.col e <;> simp
  · rfl

lemma swapOnComponent_col_of_not_reachable (c : PartialEdgeColoring G K) (α β : Fin (K + 1))
    {v₀ u : V} (hnot : ¬ (c.kempeGraph α β).Reachable v₀ u) (w : V) :
    (c.swapOnComponent α β v₀).col s(u, w) = c.col s(u, w) := by
  classical
  dsimp only [swapOnComponent]
  split_ifs with hr
  · cases hc : c.col s(u, w) with
    | none => simp
    | some γ =>
      by_cases hγ : γ = α ∨ γ = β
      · exfalso
        obtain ⟨z, hz, hrz⟩ := hr
        rcases Sym2.mem_iff.1 hz with hzu | hzw
        · exact hnot (hzu ▸ hrz)
        · rw [hzw] at hrz
          exact hnot (hrz.trans (show (c.kempeGraph α β).Adj w u by
            change c.col s(w, u) = some α ∨ c.col s(w, u) = some β
            rw [Sym2.eq_swap, hc]
            rcases hγ with rfl | rfl <;> simp).reachable)
      · push Not at hγ
        simp [swapColor_of_ne hγ.1 hγ.2]
  · rfl

lemma swapOnComponent_isMissing_of_not_reachable (c : PartialEdgeColoring G K) (α β : Fin (K + 1))
    {v₀ u : V} (hnot : ¬ (c.kempeGraph α β).Reachable v₀ u) (γ : Fin (K + 1)) :
    (c.swapOnComponent α β v₀).IsMissing u γ ↔ c.IsMissing u γ := by
  simp only [IsMissing, swapOnComponent_col_of_not_reachable c α β hnot]

lemma swapOnComponent_isMissing_of_ne (c : PartialEdgeColoring G K) {α β γ : Fin (K + 1)}
    (hα : γ ≠ α) (hβ : γ ≠ β) (v₀ u : V) :
    (c.swapOnComponent α β v₀).IsMissing u γ ↔ c.IsMissing u γ := by
  classical
  refine forall_congr' fun w => ?_
  dsimp only [swapOnComponent]
  split_ifs with hr
  · cases hc : c.col s(u, w) with
    | none => simp
    | some δ =>
      simp only [Option.map_some, ne_eq, Option.some.injEq]
      constructor
      · intro h heq; subst heq; exact h (swapColor_of_ne hα hβ)
      · intro h heq
        have : δ = swapColor α β γ := by rw [← heq, swapColor_invol]
        rw [swapColor_of_ne hα hβ] at this
        exact h this
  · rfl

lemma swapOnComponent_isMissing_self (c : PartialEdgeColoring G K) {α β : Fin (K + 1)}
    (v₀ : V) (hβ : c.IsMissing v₀ β) :
    (c.swapOnComponent α β v₀).IsMissing v₀ α := by
  classical
  intro w
  dsimp only [swapOnComponent]
  rw [ite_eq_left ⟨v₀, Sym2.mem_mk_left v₀ w, SimpleGraph.Reachable.refl v₀⟩]
  cases hc : c.col s(v₀, w) with
  | none => simp
  | some δ =>
    simp only [Option.map_some, ne_eq, Option.some.injEq]
    intro heq
    have hδ : δ = swapColor α β α := by
      conv_lhs => rw [← swapColor_invol α β δ]
      rw [heq]
    simp only [swapColor, ite_true] at hδ
    exact hβ w (hδ ▸ hc)

/-! ### Vizing fans and fan shifting -/

/-- A Vizing fan around `x`: a nonempty nodup list `F` of neighbors of `x` whose first edge
`s(x, F[0])` is uncoloured, and for each `i + 1 < F.length`, the edge `s(x, F[i + 1])` has a
colour missing at `F[i]`. -/
private structure IsFan (c : PartialEdgeColoring G K) (x : V) (F : List V) : Prop where
  ne_nil : F ≠ []
  nodup : F.Nodup
  adj : ∀ y ∈ F, G.Adj x y
  head_none : c.col s(x, F.head ne_nil) = none
  tail_some : ∀ (i : ℕ) (hi : i + 1 < F.length),
    ∃ γ : Fin (K + 1), c.col s(x, F[i + 1]) = some γ ∧ c.IsMissing F[i] γ

/-- Taking a nonempty prefix of a Vizing fan preserves `IsFan`. -/
private lemma IsFan.take {c : PartialEdgeColoring G K} {x : V} {F : List V}
    (hF : IsFan c x F) {m : ℕ} (hm1 : 1 ≤ m) (hmF : m ≤ F.length) :
    IsFan c x (F.take m) := by
  have hne : F.take m ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_take, List.length_nil] at this
    omega
  refine ⟨hne, hF.nodup.take, fun y hy => hF.adj y (List.mem_of_mem_take hy), ?_, ?_⟩
  · have hhead : (F.take m).head hne = F.head hF.ne_nil := by
      rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero, List.getElem_take]
    rw [hhead]
    exact hF.head_none
  · intro i hi
    have him : i + 1 < m := by
      simp only [List.length_take] at hi; omega
    have hiF : i + 1 < F.length := lt_of_lt_of_le him hmF
    simpa [List.getElem_take] using hF.tail_some i hiF

/-- **Fan shift**: if `α` is missing at both `x` and the last vertex of a Vizing fan `F`, then
recolouring along `F` yields a partial proper colouring preserving all coloured edges and also
colouring `s(x, F.head)`. -/
private lemma shiftFan {x : V} :
    ∀ (n : ℕ) (c : PartialEdgeColoring G K) (F : List V) (hF : IsFan c x F)
      (_hFlen : F.length = n) {α : Fin (K + 1)},
      c.IsMissing x α →
      c.IsMissing (F[F.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hF.ne_nil)
        Nat.zero_lt_one)) α →
      ∃ c' : PartialEdgeColoring G K,
        (∀ e, (c.col e).isSome → (c'.col e).isSome) ∧ (c'.col s(x, F.head hF.ne_nil)).isSome := by
  intro n
  induction n with
  | zero =>
    intro c F hF hlen
    exact (hF.ne_nil (List.eq_nil_of_length_eq_zero hlen)).elim
  | succ m ih =>
    intro c F hF hlen α hxα hlastα
    rcases m with _ | m'
    · -- `F.length = 1`: `F.head = F[0]`, so simply colour `s(x, F.head)` with `α`.
      have hhead : F.head hF.ne_nil =
          F[F.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hF.ne_nil) Nat.zero_lt_one) := by
        rw [List.head_eq_getElem_zero]
        congr 1
        omega
      let c' := c.setEdge (hF.adj _ (List.head_mem hF.ne_nil)) hxα (hhead ▸ hlastα)
      refine ⟨c', fun e he => ?_, by simp [c', setEdge]⟩
      dsimp only [c', setEdge]
      split_ifs <;> simp [he]
    · -- `F.length = m' + 2`: recolour the last edge `s(x, F[m' + 1])` from `γ` to `α` and recurse.
      have hlen2 : F.length = m' + 2 := hlen
      have hidx : m' + 1 < F.length := by omega
      obtain ⟨γ, hγcol, hγmiss⟩ := hF.tail_some m' hidx
      set y_last := F[m' + 1]
      set y_prev := F[m']
      have hlast_eq :
          F[F.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hF.ne_nil) Nat.zero_lt_one) =
            y_last := by
        congr 1; omega
      rw [hlast_eq] at hlastα
      have hadj_last : G.Adj x y_last := hF.adj y_last (List.getElem_mem hidx)
      let c₁ := c.setEdge hadj_last hxα hlastα
      have hc₁_isSome : ∀ e, (c.col e).isSome → (c₁.col e).isSome := by
        intro e he; dsimp only [c₁, setEdge]; split_ifs <;> simp [he]
      have hF'len : (F.take (m' + 1)).length = m' + 1 := by
        rw [List.length_take]; omega
      have hF'_ne : F.take (m' + 1) ≠ [] := by
        intro h; have := congrArg List.length h; rw [hF'len] at this; simp at this
      have hhead_eq : (F.take (m' + 1)).head hF'_ne = F.head hF.ne_nil := by
        rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero, List.getElem_take]
      have hne_last : ∀ i (hi : i < m' + 1), F[i] ≠ y_last := fun i hi heq => by
        have := (List.Nodup.getElem_inj_iff hF.nodup).1 heq
        omega
      have hF' : IsFan c₁ x (F.take (m' + 1)) := by
        have htake := hF.take (by omega : 1 ≤ m' + 1) (by omega : m' + 1 ≤ F.length)
        refine ⟨htake.ne_nil, htake.nodup, htake.adj, ?_, ?_⟩
        · rw [hhead_eq]
          have hne0 : s(x, F.head hF.ne_nil) ≠ s(x, y_last) := by
            intro h
            have h0 : F.head hF.ne_nil = F[0] := List.head_eq_getElem_zero hF.ne_nil
            rw [h0] at h
            rcases Sym2.eq_iff.1 h with ⟨_, heq⟩ | ⟨hxy, _⟩
            · exact hne_last 0 (by omega) heq
            · exact hadj_last.ne hxy
          dsimp only [c₁, setEdge]
          rw [ite_eq_right hne0]
          exact hF.head_none
        · intro i hi
          have him : i + 1 < m' + 1 := by rw [hF'len] at hi; exact hi
          obtain ⟨δ, hδcol, hδmiss⟩ := hF.tail_some i (by omega)
          refine ⟨δ, ?_, ?_⟩
          · have hne1 : s(x, F[i + 1]) ≠ s(x, y_last) := by
              intro h
              rcases Sym2.eq_iff.1 h with ⟨_, heq⟩ | ⟨hxy, _⟩
              · exact hne_last (i + 1) him heq
              · exact hadj_last.ne hxy
            simpa [c₁, setEdge, List.getElem_take, hne1] using hδcol
          · intro u hu
            dsimp only [c₁, setEdge] at hu
            rw [List.getElem_take] at hu
            split_ifs at hu with hxy
            · have hδα : α = δ := Option.some.inj hu
              exact hxα F[i + 1] (hδα ▸ hδcol)
            · exact hδmiss u hu
      have hc₁_xγ : c₁.IsMissing x γ := by
        intro u hu
        dsimp only [c₁, setEdge] at hu
        split_ifs at hu with hxy
        · have hαγ : α = γ := Option.some.inj hu
          exact hxα y_last (hαγ ▸ hγcol)
        · have huy : u = y_last := c.unique_neighbor hu hγcol
          exact hxy (by rw [huy])
      have hc₁_prevγ :
          c₁.IsMissing ((F.take (m' + 1))[(F.take (m' + 1)).length - 1]'(Nat.sub_lt
            (List.length_pos_of_ne_nil hF'.ne_nil) Nat.zero_lt_one)) γ := by
        have hprev_eq :
            (F.take (m' + 1))[(F.take (m' + 1)).length - 1]'(Nat.sub_lt
              (List.length_pos_of_ne_nil hF'.ne_nil) Nat.zero_lt_one) = y_prev := by
          rw [List.getElem_take]; congr 1; omega
        rw [hprev_eq]
        intro u hu
        dsimp only [c₁, setEdge] at hu
        split_ifs at hu with hxy
        · have hαγ : α = γ := Option.some.inj hu
          exact hxα y_last (hαγ ▸ hγcol)
        · exact hγmiss u hu
      obtain ⟨c', hc'sub, hc'head⟩ := ih c₁ (F.take (m' + 1)) hF' hF'len hc₁_xγ hc₁_prevγ
      refine ⟨c', fun e he => hc'sub e (hc₁_isSome e he), ?_⟩
      rwa [hhead_eq] at hc'head

/-- **Single-edge extension (Vizing's recolouring step)**: any uncoloured edge `s(x, y₀)` of `G`
can be added to a partial proper `(K + 1)`-edge colouring without uncolouring any existing edge. -/
private lemma extend_one [Fintype V] [DecidableRel G.Adj]
    (hK : ∀ v, (G.neighborFinset v).card ≤ K)
    {x : V} (c : PartialEdgeColoring G K) {y₀ : V} (hadj : G.Adj x y₀)
    (hnone : c.col s(x, y₀) = none) :
    ∃ c' : PartialEdgeColoring G K,
      (∀ e, (c.col e).isSome → (c'.col e).isSome) ∧ (c'.col s(x, y₀)).isSome := by
  classical
  suffices hfan : ∀ (r : ℕ) (F : List V) (hF : IsFan c x F),
      Fintype.card V - F.length ≤ r →
      ∃ c' : PartialEdgeColoring G K,
        (∀ e, (c.col e).isSome → (c'.col e).isSome) ∧ (c'.col s(x, F.head hF.ne_nil)).isSome by
    have hF0 : IsFan c x [y₀] :=
      ⟨List.cons_ne_nil _ _, List.nodup_singleton y₀,
        fun y hy => (List.mem_singleton.1 hy) ▸ hadj, hnone, fun i hi => by simp at hi⟩
    exact hfan (Fintype.card V) [y₀] hF0 (Nat.sub_le _ _)
  intro r
  induction r with
  | zero =>
    intro F hF hcard
    exfalso
    have hxF : x ∉ F.toFinset := fun hx => G.loopless.irrefl x (hF.adj x (List.mem_toFinset.1 hx))
    have hlt : F.toFinset.card < Fintype.card V := by
      rw [← card_univ]
      exact card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨subset_univ _, fun h => by
        rw [h] at hxF; exact hxF (mem_univ x)⟩)
    rw [List.toFinset_card_of_nodup hF.nodup] at hlt
    omega
  | succ r ih =>
    intro F hF hrem
    have hFpos : 0 < F.length := List.length_pos_of_ne_nil hF.ne_nil
    set y_last := F[F.length - 1]
    obtain ⟨β, hβlast⟩ := c.exists_isMissing hK y_last
    by_cases hβx : c.IsMissing x β
    · exact shiftFan F.length c F hF rfl hβx hβlast
    · simp only [IsMissing, not_forall, not_not] at hβx
      obtain ⟨z, hzβ⟩ := hβx
      by_cases hzF : z ∈ F
      · -- `z = F[j]` for some `1 ≤ j < F.length - 1`: Kempe swap!
        obtain ⟨j, hj, hFj⟩ := List.getElem_of_mem hzF
        have hj0 : 0 < j := by
          by_contra h
          have hjz : j = 0 := by omega
          subst hjz
          have h0 : F[0] = F.head hF.ne_nil := (List.head_eq_getElem_zero hF.ne_nil).symm
          rw [h0] at hFj
          rw [← hFj, hF.head_none] at hzβ
          exact Option.some_ne_none β hzβ.symm
        have hjlast : j < F.length - 1 := by
          by_contra h
          have hjeq : j = F.length - 1 := by omega
          have hzy : z = y_last := by rw [← hFj]; congr 1
          exact hβlast x (by rw [Sym2.eq_swap, ← hzy]; exact hzβ)
        set y_prev := F[j - 1]
        have hβprev : c.IsMissing y_prev β := by
          have hj1 : (j - 1) + 1 < F.length := by omega
          obtain ⟨γ, hγcol, hγmiss⟩ := hF.tail_some (j - 1) hj1
          have hidx_eq : F[(j - 1) + 1] = z := by
            rw [← hFj]; congr 1; omega
          rw [hidx_eq, hzβ] at hγcol
          have hγβ : γ = β := (Option.some.inj hγcol).symm
          exact hγβ ▸ hγmiss
        obtain ⟨α, hαx⟩ := c.exists_isMissing hK x
        set H := c.kempeGraph α β
        have hdegH : ∀ v, (H.neighborFinset v).card ≤ 2 := c.kempeGraph_deg_le_two α β
        have hdx : (H.neighborFinset x).card ≤ 1 :=
          c.kempeGraph_deg_le_one_of_isMissing_left hαx
        have hdprev : (H.neighborFinset y_prev).card ≤ 1 :=
          c.kempeGraph_deg_le_one_of_isMissing_right hβprev
        have hdlast : (H.neighborFinset y_last).card ≤ 1 :=
          c.kempeGraph_deg_le_one_of_isMissing_right hβlast
        have hxprev : x ≠ y_prev := (hF.adj y_prev (List.getElem_mem (by omega))).ne
        have hxlast : x ≠ y_last := (hF.adj y_last (List.getElem_mem (by omega))).ne
        have hprevlast : y_prev ≠ y_last := fun heq => by
          have := (List.Nodup.getElem_inj_iff hF.nodup).1 heq
          omega
        have hnot3 := not_all_three_reachable_of_deg_le_two H hdegH hxprev hxlast hprevlast
          hdx hdprev hdlast
        by_cases hrprev : H.Reachable x y_prev
        · -- `x` and `y_last` are in different Kempe components: swap on component of `y_last`.
          have hrlast : ¬ H.Reachable x y_last := fun h => hnot3 ⟨hrprev, h⟩
          have hnot_x : ¬ H.Reachable y_last x := fun h => hrlast h.symm
          have hnot_prev : ¬ H.Reachable y_last y_prev := fun h => hrlast (hrprev.trans h.symm)
          let c₁ := c.swapOnComponent α β y_last
          have hc₁_isSome : ∀ e, (c.col e).isSome → (c₁.col e).isSome := fun e he =>
            (c.swapOnComponent_isSome α β y_last e).2 he
          have hc₁_colx : ∀ w, c₁.col s(x, w) = c.col s(x, w) :=
            c.swapOnComponent_col_of_not_reachable α β hnot_x
          have hc₁_xα : c₁.IsMissing x α :=
            (c.swapOnComponent_isMissing_of_not_reachable α β hnot_x α).2 hαx
          have hc₁_lastα : c₁.IsMissing y_last α :=
            c.swapOnComponent_isMissing_self y_last hβlast
          have hc₁_prevβ : c₁.IsMissing y_prev β :=
            (c.swapOnComponent_isMissing_of_not_reachable α β hnot_prev β).2 hβprev
          have hF₁ : IsFan c₁ x F := by
            refine ⟨hF.ne_nil, hF.nodup, hF.adj, ?_, ?_⟩
            · rw [hc₁_colx]; exact hF.head_none
            · intro i hi
              obtain ⟨γ, hγcol, hγmiss⟩ := hF.tail_some i hi
              refine ⟨γ, by rw [hc₁_colx]; exact hγcol, ?_⟩
              have hγα : γ ≠ α := fun h => hαx F[i + 1] (h ▸ hγcol)
              by_cases hγβ : γ = β
              · subst hγβ
                have hFz : F[i + 1] = z := c.unique_neighbor hγcol hzβ
                have hij : i + 1 = j :=
                  (List.Nodup.getElem_inj_iff hF.nodup).1 (hFz.trans hFj.symm)
                have hiprev : F[i] = y_prev := by congr 1; omega
                rw [hiprev]
                exact hc₁_prevβ
              · exact (c.swapOnComponent_isMissing_of_ne hγα hγβ y_last F[i]).2 hγmiss
          obtain ⟨c', hc'sub, hc'head⟩ := shiftFan F.length c₁ F hF₁ rfl hc₁_xα hc₁_lastα
          exact ⟨c', fun e he => hc'sub e (hc₁_isSome e he), hc'head⟩
        · -- `x` and `y_prev` are in different Kempe components: swap on component of `y_prev`.
          have hnot_x : ¬ H.Reachable y_prev x := fun h => hrprev h.symm
          let c₁ := c.swapOnComponent α β y_prev
          have hc₁_isSome : ∀ e, (c.col e).isSome → (c₁.col e).isSome := fun e he =>
            (c.swapOnComponent_isSome α β y_prev e).2 he
          have hc₁_colx : ∀ w, c₁.col s(x, w) = c.col s(x, w) :=
            c.swapOnComponent_col_of_not_reachable α β hnot_x
          have hc₁_xα : c₁.IsMissing x α :=
            (c.swapOnComponent_isMissing_of_not_reachable α β hnot_x α).2 hαx
          have hc₁_prevα : c₁.IsMissing y_prev α :=
            c.swapOnComponent_isMissing_self y_prev hβprev
          have htake := hF.take hj0 hj.le
          have htake_len : (F.take j).length = j := by rw [List.length_take]; omega
          have hhead_eq : (F.take j).head htake.ne_nil = F.head hF.ne_nil := by
            rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero, List.getElem_take]
          have hF₁ : IsFan c₁ x (F.take j) := by
            refine ⟨htake.ne_nil, htake.nodup, htake.adj, ?_, ?_⟩
            · rw [hc₁_colx]; exact htake.head_none
            · intro i hi
              have hij : i + 1 < j := by rw [htake_len] at hi; exact hi
              obtain ⟨γ, hγcol, hγmiss⟩ := hF.tail_some i (by omega)
              have hγα : γ ≠ α := fun h => hαx F[i + 1] (h ▸ hγcol)
              have hγβ : γ ≠ β := fun h => by
                have hFz : F[i + 1] = z := c.unique_neighbor (h ▸ hγcol) hzβ
                have := (List.Nodup.getElem_inj_iff hF.nodup).1 (hFz.trans hFj.symm)
                omega
              refine ⟨γ, ?_, ?_⟩
              · rw [List.getElem_take, hc₁_colx]; exact hγcol
              · rw [List.getElem_take]
                exact (c.swapOnComponent_isMissing_of_ne hγα hγβ y_prev F[i]).2 hγmiss
          have hlast_take :
              (F.take j)[(F.take j).length - 1]'(Nat.sub_lt
                (List.length_pos_of_ne_nil hF₁.ne_nil) Nat.zero_lt_one) = y_prev := by
            rw [List.getElem_take]; congr 1; omega
          obtain ⟨c', hc'sub, hc'head⟩ :=
            shiftFan (F.take j).length c₁ (F.take j) hF₁ rfl hc₁_xα (hlast_take ▸ hc₁_prevα)
          refine ⟨c', fun e he => hc'sub e (hc₁_isSome e he), ?_⟩
          rwa [hhead_eq] at hc'head
      · -- `z ∉ F`: extend the fan to `F ++ [z]`.
        have hadjz : G.Adj x z := G.mem_edgeSet.1 (c.mem_edge _ _ hzβ)
        have hF'_ne : F ++ [z] ≠ [] := List.append_ne_nil_of_left_ne_nil hF.ne_nil _
        have hF'_head : (F ++ [z]).head hF'_ne = F.head hF.ne_nil := by
          cases F with
          | nil => exact (hF.ne_nil rfl).elim
          | cons a tl => rfl
        have hF' : IsFan c x (F ++ [z]) := by
          refine ⟨hF'_ne, ?_, ?_, ?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨hF.nodup, List.nodup_singleton z, fun a ha b hb => ?_⟩
            rw [List.mem_singleton.1 hb]
            exact fun h => hzF (h ▸ ha)
          · intro y hy
            rcases List.mem_append.1 hy with hy | hy
            · exact hF.adj y hy
            · exact (List.mem_singleton.1 hy) ▸ hadjz
          · rw [hF'_head]; exact hF.head_none
          · intro i hi
            rw [List.length_append, List.length_singleton] at hi
            by_cases hil : i + 1 < F.length
            · obtain ⟨γ, hγcol, hγmiss⟩ := hF.tail_some i hil
              refine ⟨γ, ?_, ?_⟩
              · rw [List.getElem_append_left hil]; exact hγcol
              · rw [List.getElem_append_left (by omega : i < F.length)]; exact hγmiss
            · have hieq : i = F.length - 1 := by omega
              refine ⟨β, ?_, ?_⟩
              · have h1 : (F ++ [z])[i + 1] = z := by
                  rw [List.getElem_append_right (by omega : F.length ≤ i + 1)]
                  have : i + 1 - F.length = 0 := by omega
                  simp [this]
                rw [h1]; exact hzβ
              · have h2 : (F ++ [z])[i] = y_last := by
                  rw [List.getElem_append_left (by omega : i < F.length)]
                  congr 1
                rw [h2]; exact hβlast
        have hrem' : Fintype.card V - (F ++ [z]).length ≤ r := by
          rw [List.length_append, List.length_singleton]
          omega
        obtain ⟨c', hc'sub, hc'head⟩ := ih (F ++ [z]) hF' hrem'
        refine ⟨c', hc'sub, ?_⟩
        rwa [hF'_head] at hc'head

end PartialEdgeColoring

end Coloring

end Vizing

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Vizing's theorem** (Vizing 1964; Yamasaki–Koashi, arXiv:2207.08826v3, `main_file.tex`,
lines 2351–2357): every finite simple graph of maximum degree at most `K` admits a proper edge
colouring with `K + 1` colours, so that any two distinct edges of the same colour share no vertex
(each colour class is a matching). -/
theorem exists_edgeColoring_vizing {K : ℕ} (hK : ∀ v, (G.neighborFinset v).card ≤ K) :
    ∃ c : Sym2 V → Fin (K + 1), ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f →
      c e = c f → ∀ v ∈ e, v ∉ f := by
  classical
  suffices hsub : ∀ S ⊆ G.edgeFinset, ∃ c : Vizing.PartialEdgeColoring G K,
      ∀ e ∈ S, (c.col e).isSome by
    obtain ⟨c, hc⟩ := hsub G.edgeFinset Subset.rfl
    refine ⟨fun e => (c.col e).getD 0, fun e he f hf hef hcef v hve hvf => ?_⟩
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hc e (G.mem_edgeFinset.2 he))
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hc f (G.mem_edgeFinset.2 hf))
    have hab : a = b := by simpa [ha, hb] using hcef
    exact c.proper e f a ha (hab ▸ hb) hef v hve hvf
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨⟨fun _ => none, fun _ a h => (Option.some_ne_none a h.symm).elim,
      fun _ _ a h => (Option.some_ne_none a h.symm).elim⟩, fun _ h => (notMem_empty _ h).elim⟩
  | insert e₀ S he₀ ih =>
    intro hsub
    obtain ⟨c, hc⟩ := ih ((subset_insert e₀ S).trans hsub)
    by_cases hcol : (c.col e₀).isSome
    · refine ⟨c, fun e he => ?_⟩
      rcases mem_insert.1 he with rfl | heS
      · exact hcol
      · exact hc e heS
    · have hnone : c.col e₀ = none := Option.not_isSome_iff_eq_none.1 hcol
      have he₀E : e₀ ∈ G.edgeSet := G.mem_edgeFinset.1 (hsub (mem_insert_self e₀ S))
      induction e₀ using Sym2.ind with
      | _ x y =>
        obtain ⟨c', hc'sub, hc'xy⟩ := Vizing.PartialEdgeColoring.extend_one hK c he₀E hnone
        refine ⟨c', fun e he => ?_⟩
        rcases mem_insert.1 he with rfl | heS
        · exact hc'xy
        · exact hc'sub e (hc e heS)

end SimpleGraph
