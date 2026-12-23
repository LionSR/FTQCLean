/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Lattice

/-!
# The Tutte–Berge formula

For a finite graph `G` on `n` vertices, the **Tutte–Berge formula** (Berge 1958) says that the
largest number of vertices covered by a matching is the minimum of `n + |U| - odd(G - U)` over
vertex sets `U`. Here `odd(G - U)` counts the odd components of `G - U`. Equivalently, the
smallest number of unmatched vertices equals `max_U (odd(G - U) - |U|)`.

Both directions go through the graph `aug G k`, which adds `k` new vertices adjacent to
everything:
* a matching missing `k` vertices extends to a perfect matching of `aug G k`, and Tutte's
  condition there gives `odd(G - U) ≤ |U| + k` (the easy direction);
* if `odd(G - U) ≤ |U| + k` for all `U` and `n + k` is even, then `aug G k` has no Tutte
  violator, so it has a perfect matching, which restricts to a matching of `G` missing at most `k`
  vertices (the hard direction).

## Main results

* `TutteBerge.numOdd G U`: the number of odd components of `G - U`.
* `TutteBerge.numOdd_le`: `odd(G - U) ≤ |U| + (n - |V(M)|)` for every matching `M`.
* `TutteBerge.exists_isMatching`: if `odd(G - U) ≤ |U| + k` for all `U`, some matching misses at
  most `k` vertices.
* `TutteBerge.tutteBerge`: the formula, with the extremal `M` and `U`.
-/

open Function

namespace TutteBerge

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The number of odd components of `G - U`. -/
noncomputable abbrev numOdd (U : Set V) : ℕ :=
  ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard

/-- `G` with `k` new vertices adjacent to every other vertex. -/
def aug (k : ℕ) : SimpleGraph (V ⊕ Fin k) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr i, .inr j => i ≠ j
  symm := ⟨by
    rintro (a | i) (b | j) h
    · exact h.symm
    · trivial
    · trivial
    · exact Ne.symm h⟩
  loopless := by
    constructor
    rintro (a | i) h
    · exact G.loopless.irrefl a h
    · exact h rfl

variable {G}

@[simp] theorem aug_inl_inl {k : ℕ} {a b : V} : (aug G k).Adj (.inl a) (.inl b) ↔ G.Adj a b :=
  Iff.rfl

@[simp] theorem aug_inl_inr {k : ℕ} {a : V} {i : Fin k} : (aug G k).Adj (.inl a) (.inr i) :=
  trivial

@[simp] theorem aug_inr_inl {k : ℕ} {a : V} {i : Fin k} : (aug G k).Adj (.inr i) (.inl a) :=
  trivial

@[simp] theorem aug_inr_inr {k : ℕ} {i j : Fin k} : (aug G k).Adj (.inr i) (.inr j) ↔ i ≠ j :=
  Iff.rfl

/-- Isomorphic graphs have equally many odd components. -/
theorem ncard_oddComponents_congr {W W' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'}
    (φ : H ≃g H') : H.oddComponents.ncard = H'.oddComponents.ncard := by
  have hsupp : ∀ c : H.ConnectedComponent,
      (φ.connectedComponentEquiv c).supp.ncard = c.supp.ncard := fun c => by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr (ConnectedComponent.isoEquivSupp φ c)).symm
  refine Set.ncard_congr (fun c _ => φ.connectedComponentEquiv c) (fun c hc => ?_)
    (fun c d _ _ h => φ.connectedComponentEquiv.injective h) (fun c' hc' => ?_)
  · change Odd _
    rw [hsupp]
    exact hc
  · refine ⟨φ.connectedComponentEquiv.symm c', ?_, by simp⟩
    change Odd _
    rw [← hsupp, Equiv.apply_symm_apply]
    exact hc'

/-- The vertex set of `aug G k` with `U` and all new vertices removed. -/
def augDel (k : ℕ) (U : Set V) : Set (V ⊕ Fin k) := Sum.inl '' U ∪ Set.range Sum.inr

theorem not_mem_augDel {k : ℕ} {U : Set V} {x : V ⊕ Fin k} :
    x ∉ augDel k U ↔ ∃ v, x = .inl v ∧ v ∉ U := by
  rcases x with v | i
  · simp [augDel]
  · simp [augDel]

/-- Removing `U` and all new vertices from `aug G k` leaves a copy of `G - U`. -/
noncomputable def augDelIso (k : ℕ) (U : Set V) :
    ((⊤ : G.Subgraph).deleteVerts U).coe ≃g
      ((⊤ : (aug G k).Subgraph).deleteVerts (augDel k U)).coe where
  toEquiv := Equiv.ofBijective
    (fun v => ⟨.inl v.val, by
      have := v.property
      simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
        true_and] at this ⊢
      exact not_mem_augDel.2 ⟨v.val, rfl, this⟩⟩)
    ⟨fun v w h => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)), fun x => by
      have hx := x.property
      simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
        true_and] at hx
      obtain ⟨v, hv, hvU⟩ := not_mem_augDel.1 hx
      exact ⟨⟨v, by simpa using hvU⟩, Subtype.ext hv.symm⟩⟩
  map_rel_iff' := by
    intro a b
    have ha : a.val ∉ U := by simpa using a.property
    have hb : b.val ∉ U := by simpa using b.property
    have ha' : (Sum.inl a.val : V ⊕ Fin k) ∉ augDel k U := not_mem_augDel.2 ⟨_, rfl, ha⟩
    have hb' : (Sum.inl b.val : V ⊕ Fin k) ∉ augDel k U := not_mem_augDel.2 ⟨_, rfl, hb⟩
    simp only [Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.top_adj, Subgraph.verts_top,
      Set.mem_univ, true_and]
    exact ⟨fun h => ⟨ha, hb, h.2.2⟩, fun h => ⟨ha', hb', h.2.2⟩⟩

theorem numOdd_aug (k : ℕ) (U : Set V) : numOdd (aug G k) (augDel k U) = numOdd G U :=
  (ncard_oddComponents_congr (augDelIso k U)).symm

variable [Finite V]

theorem ncard_augDel (k : ℕ) (U : Set V) : (augDel k U).ncard = U.ncard + k := by
  rw [augDel, Set.ncard_union_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Set.disjoint_left]
  rintro _ ⟨v, -, rfl⟩ ⟨i, hi⟩
  cases hi

/-- **Easy direction.** For every matching `M` and every `U`,
`odd(G - U) ≤ |U| + (n - |V(M)|)`. -/
theorem numOdd_le {M : G.Subgraph} (hM : M.IsMatching) (U : Set V) :
    numOdd G U ≤ U.ncard + (Nat.card V - M.verts.ncard) := by
  classical
  set S : Set V := M.vertsᶜ
  set k := Nat.card S
  let e : S ≃ Fin k := Finite.equivFin S
  have hk : k = Nat.card V - M.verts.ncard := by
    have := Set.ncard_add_ncard_compl M.verts
    simp only [k, S, Nat.card_coe_set_eq]
    omega
  let M' : (aug G k).Subgraph :=
    { verts := Set.univ
      Adj := fun x y => match x, y with
        | .inl a, .inl b => M.Adj a b
        | .inl a, .inr i => (e.symm i).val = a
        | .inr i, .inl a => (e.symm i).val = a
        | .inr _, .inr _ => False
      adj_sub := by
        rintro (a | i) (b | j) h
        · exact M.adj_sub h
        · trivial
        · trivial
        · exact h.elim
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨by
        rintro (a | i) (b | j) h
        · exact M.adj_symm h
        · exact h
        · exact h
        · exact h⟩ }
  have hM' : M'.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    rintro (a | i)
    · by_cases ha : a ∈ M.verts
      · obtain ⟨b, hb, hbu⟩ := hM ha
        refine ⟨.inl b, hb, ?_⟩
        rintro (b' | j) h
        · exact congrArg Sum.inl (hbu b' h)
        · exact absurd (h ▸ (e.symm j).property : a ∈ S) (by simpa [S] using ha)
      · refine ⟨.inr (e ⟨a, ha⟩), by simp [M'], ?_⟩
        rintro (b | j) h
        · exact absurd (M.edge_vert h) ha
        · change (e.symm j).val = a at h
          have : e.symm j = ⟨a, ha⟩ := Subtype.ext h
          rw [← this, Equiv.apply_symm_apply]
    · refine ⟨.inl (e.symm i).val, rfl, ?_⟩
      rintro (b | j) h
      · exact congrArg Sum.inl (Eq.symm h)
      · exact h.elim
  have := not_isTutteViolator_of_isPerfectMatching hM' (augDel k U)
  rw [IsTutteViolator, not_lt, ncard_augDel] at this
  have h2 := numOdd_aug (G := G) k U
  unfold numOdd at h2 ⊢
  omega

/-- Parity: `odd(G - U) ≡ n - |U| (mod 2)`. -/
theorem numOdd_mod_two (U : Set V) : numOdd G U % 2 = (Nat.card V - U.ncard) % 2 := by
  have h := odd_ncard_oddComponents ((⊤ : G.Subgraph).deleteVerts U).coe
  have hc : Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts = Nat.card V - U.ncard := by
    simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top]
    rw [Nat.card_coe_set_eq, Set.ncard_sdiff (Set.subset_univ U), Set.ncard_univ]
  rw [hc, Nat.odd_iff, Nat.odd_iff] at h
  unfold numOdd
  by_cases hh : (Nat.card V - U.ncard) % 2 = 1
  · have := h.2 hh
    omega
  · have := mt h.1 hh
    omega

/-- The hard direction when `n + k` is even. -/
theorem exists_isMatching_of_even (k : ℕ) (heven : Even (Nat.card V + k))
    (hk : ∀ U : Set V, numOdd G U ≤ U.ncard + k) :
    ∃ M : G.Subgraph, M.IsMatching ∧ Nat.card V ≤ M.verts.ncard + k := by
  classical
  have htut : ∀ U' : Set (V ⊕ Fin k), ¬ (aug G k).IsTutteViolator U' := by
    intro U' hU'
    rw [IsTutteViolator] at hU'
    by_cases hall : ∀ i, (Sum.inr i : V ⊕ Fin k) ∈ U'
    · set U : Set V := Sum.inl ⁻¹' U'
      have hU : U' = augDel k U := by
        ext x
        rcases x with v | i
        · simp [augDel, U]
        · simp [augDel, hall]
      rw [hU, ncard_augDel] at hU'
      have h1 := numOdd_aug (G := G) k U
      have h2 := hk U
      unfold numOdd at h1 h2
      omega
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      set H := ((⊤ : (aug G k).Subgraph).deleteVerts U').coe
      have hr : (Sum.inr i : V ⊕ Fin k) ∈ ((⊤ : (aug G k).Subgraph).deleteVerts U').verts := by
        simpa using hi
      have hconn : ∀ x, H.connectedComponentMk x = H.connectedComponentMk ⟨_, hr⟩ := by
        intro x
        by_cases hx : x = ⟨_, hr⟩
        · rw [hx]
        · apply ConnectedComponent.sound
          apply Adj.reachable
          have hx2 := x.property
          simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
            true_and] at hx2
          simp only [H, Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.top_adj,
            Subgraph.verts_top, Set.mem_univ, true_and]
          refine ⟨hx2, hi, ?_⟩
          obtain ⟨v | j, hxv⟩ := x
          · exact aug_inl_inr
          · rw [aug_inr_inr]
            rintro rfl
            exact hx rfl
      have hle : H.oddComponents.ncard ≤ 1 := by
        rw [Set.ncard_le_one]
        rintro a - b -
        exact ConnectedComponent.ind (fun x => ConnectedComponent.ind
          (fun y => by rw [hconn x, hconn y]) b) a
      by_cases h0 : U'.ncard = 0
      · have hU0 : U' = ∅ := (Set.ncard_eq_zero (Set.toFinite U')).1 h0
        have hodd : Odd H.oddComponents.ncard := by
          have : H.oddComponents.ncard = 1 := by omega
          rw [this]
          exact odd_one
        rw [odd_ncard_oddComponents] at hodd
        have hcard : Nat.card ((⊤ : (aug G k).Subgraph).deleteVerts U').verts =
            Nat.card V + k := by
          simp only [hU0, Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.sdiff_empty]
          rw [Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_sum,
            Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin]
        rw [hcard] at hodd
        exact (Nat.not_odd_iff_even.2 heven) hodd
      · omega
  obtain ⟨M', hM'⟩ := tutte.2 htut
  let M : G.Subgraph :=
    { verts := {v | ∃ w, M'.Adj (.inl v) (.inl w)}
      Adj := fun v w => M'.Adj (.inl v) (.inl w)
      adj_sub := fun h => by simpa using M'.adj_sub h
      edge_vert := fun h => ⟨_, h⟩
      symm := ⟨fun _ _ h => M'.adj_symm h⟩ }
  have hM : M.IsMatching := by
    rintro v ⟨w, hw⟩
    exact ⟨w, hw, fun y hy => Sum.inl_injective (hM'.1.eq_of_adj_left hy hw)⟩
  refine ⟨M, hM, ?_⟩
  have hp : ∀ v ∉ M.verts, ∃ i, M'.Adj (.inl v) (.inr i) := by
    intro v hv
    obtain ⟨w, hw, -⟩ := Subgraph.isPerfectMatching_iff.1 hM' (.inl v)
    rcases w with w | i
    · exact absurd ⟨w, hw⟩ hv
    · exact ⟨i, hw⟩
  choose f hf using hp
  let g : (M.vertsᶜ : Set V) → Fin k := fun v => f v.val v.property
  have hinj : Injective g := fun v w h => Subtype.ext <|
    Sum.inl_injective (hM'.1.eq_of_adj_right (hf v.val v.property) (by
      change f v.val v.property = f w.val w.property at h
      rw [h]
      exact hf w.val w.property))
  have hcard : M.vertsᶜ.ncard ≤ k := by
    have := Nat.card_le_card_of_injective g hinj
    rwa [Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin] at this
  have := Set.ncard_add_ncard_compl M.verts
  omega

/-- **Hard direction.** If `odd(G - U) ≤ |U| + k` for every `U`, some matching misses at most `k`
vertices. -/
theorem exists_isMatching (k : ℕ) (hk : ∀ U : Set V, numOdd G U ≤ U.ncard + k) :
    ∃ M : G.Subgraph, M.IsMatching ∧ Nat.card V ≤ M.verts.ncard + k := by
  rcases Nat.even_or_odd (Nat.card V + k) with he | ho
  · exact exists_isMatching_of_even k he hk
  · have hpar : ∀ U : Set V, numOdd G U ≤ U.ncard + (k - 1) := by
      intro U
      have h1 := hk U
      have h2 := numOdd_mod_two (G := G) U
      have h3 : U.ncard ≤ Nat.card V := Set.ncard_le_card U
      rw [Nat.odd_iff] at ho
      omega
    have hk1 : 1 ≤ k := by
      have h1 := hk ∅
      have h2 := numOdd_mod_two (G := G) ∅
      rw [Nat.odd_iff] at ho
      simp only [Set.ncard_empty] at h1 h2
      omega
    have he : Even (Nat.card V + (k - 1)) := by
      rw [Nat.even_iff]
      rw [Nat.odd_iff] at ho
      omega
    obtain ⟨M, hM, hle⟩ := exists_isMatching_of_even (k - 1) he hpar
    exact ⟨M, hM, by omega⟩

/-- **The Tutte–Berge formula.** Some matching `M` and vertex set `U` satisfy
`n - |V(M)| = odd(G - U) - |U|`. By `numOdd_le`, `M` then covers the most vertices of any matching
and `U` maximizes `odd(G - U) - |U|`. -/
theorem tutteBerge : ∃ M : G.Subgraph, M.IsMatching ∧
    ∃ U : Set V, Nat.card V - M.verts.ncard = numOdd G U - U.ncard := by
  obtain ⟨U₀, hU₀⟩ := Finite.exists_max (fun U : Set V => numOdd G U - U.ncard)
  obtain ⟨M, hM, hle⟩ := exists_isMatching (G := G) (numOdd G U₀ - U₀.ncard)
    (fun U => by have := hU₀ U; omega)
  refine ⟨M, hM, U₀, ?_⟩
  have := numOdd_le hM U₀
  omega

/-- The Tutte–Berge formula as a min-max statement: a maximum matching `M` and a vertex set `U`
attaining `n - |V(M)| = odd(G - U) - |U|`. -/
theorem tutteBerge_max : ∃ M : G.Subgraph, M.IsMatching ∧
    (∀ M' : G.Subgraph, M'.IsMatching → M'.verts.ncard ≤ M.verts.ncard) ∧
    ∃ U : Set V, (∀ U' : Set V, numOdd G U' - U'.ncard ≤ numOdd G U - U.ncard) ∧
      Nat.card V - M.verts.ncard = numOdd G U - U.ncard := by
  obtain ⟨M, hM, U, hU⟩ := tutteBerge (G := G)
  have hMn : M.verts.ncard ≤ Nat.card V := Set.ncard_le_card _
  refine ⟨M, hM, fun M' hM' => ?_, U, fun U' => ?_, hU⟩
  · have := numOdd_le hM' U
    have : M'.verts.ncard ≤ Nat.card V := Set.ncard_le_card _
    omega
  · have := numOdd_le hM U'
    omega

/-- **Tutte's theorem** as the case `k = 0`: if `odd(G - U) ≤ |U|` for all `U`, there is a perfect
matching. -/
example (h : ∀ U : Set V, numOdd G U ≤ U.ncard) :
    ∃ M : G.Subgraph, M.IsMatching ∧ Nat.card V ≤ M.verts.ncard :=
  exists_isMatching 0 h

end TutteBerge
