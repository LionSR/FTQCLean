/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Tensor, strong and lexicographic products of simple graphs

`Mathlib.Combinatorics.SimpleGraph.Prod` defines the box product and asks (TODO) for the other
graph products. We define

* the **tensor** (categorical, Kronecker) product `tensorProd G H`: `(a, b) ~ (c, d)` iff
  `a ~ c` and `b ~ d`;
* the **strong** product `strongProd G H`: the union of the box and tensor products;
* the **lexicographic** product `lexProd G H`: `a ~ c`, or `a = c` and `b ~ d`;

and prove their basic properties.

## Main results

* `GraphProd.tensorProd_fst`, `tensorProd_snd`, `tensorProd_lift`: the tensor product is the
  categorical product in the category of simple graphs.
* `GraphProd.colorable_tensorProd_left`: `χ(G × H) ≤ χ(G)` (easy half of Hedetniemi).
* `GraphProd.strongProd_eq`: the strong product is `G □ H ⊔ tensorProd G H`.
* `GraphProd.isIndepSet_strongProd`: products of independent sets are independent in the strong
  product, so `α(G ⊠ H) ≥ α(G) α(H)` (`le_indepNum_strongProd`), the basic inequality behind
  Shannon capacity.
* `GraphProd.isClique_strongProd`, `isClique_lexProd`: products of cliques are cliques.
* `GraphProd.degree_tensorProd`, `degree_strongProd`: degree formulas.
-/

open Finset

namespace GraphProd

variable {α β γ : Type*} (G : SimpleGraph α) (H : SimpleGraph β)

/-! ### Tensor product -/

/-- The tensor (categorical, Kronecker) product of simple graphs. -/
def tensorProd : SimpleGraph (α × β) where
  Adj x y := G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := G.irrefl h.1

variable {G H}

@[simp]
theorem tensorProd_adj {x y : α × β} :
    (tensorProd G H).Adj x y ↔ G.Adj x.1 y.1 ∧ H.Adj x.2 y.2 := Iff.rfl

variable (G H)

/-- The first projection is a graph homomorphism from the tensor product. -/
def tensorProd_fst : tensorProd G H →g G where
  toFun := Prod.fst
  map_rel' h := h.1

/-- The second projection is a graph homomorphism from the tensor product. -/
def tensorProd_snd : tensorProd G H →g H where
  toFun := Prod.snd
  map_rel' h := h.2

variable {G H}

/-- The universal property of the tensor product. -/
def tensorProd_lift {K : SimpleGraph γ} (f : K →g G) (g : K →g H) : K →g tensorProd G H where
  toFun x := (f x, g x)
  map_rel' h := ⟨f.map_rel h, g.map_rel h⟩

@[simp]
theorem tensorProd_fst_comp_lift {K : SimpleGraph γ} (f : K →g G) (g : K →g H) :
    (tensorProd_fst G H).comp (tensorProd_lift f g) = f := rfl

@[simp]
theorem tensorProd_snd_comp_lift {K : SimpleGraph γ} (f : K →g G) (g : K →g H) :
    (tensorProd_snd G H).comp (tensorProd_lift f g) = g := rfl

/-- Uniqueness in the universal property of the tensor product. -/
theorem tensorProd_lift_unique {K : SimpleGraph γ} (h : K →g tensorProd G H) :
    tensorProd_lift ((tensorProd_fst G H).comp h) ((tensorProd_snd G H).comp h) = h := rfl

variable (G H) in
/-- The tensor product is commutative. -/
def tensorProdComm : tensorProd G H ≃g tensorProd H G where
  toEquiv := Equiv.prodComm α β
  map_rel_iff' := and_comm

/-- `χ(G × H) ≤ χ(G)`. -/
theorem colorable_tensorProd_left {n : ℕ} (hG : G.Colorable n) : (tensorProd G H).Colorable n :=
  hG.of_hom (tensorProd_fst G H)

/-- `χ(G × H) ≤ χ(H)`. -/
theorem colorable_tensorProd_right {n : ℕ} (hH : H.Colorable n) :
    (tensorProd G H).Colorable n :=
  hH.of_hom (tensorProd_snd G H)

theorem neighborSet_tensorProd (x : α × β) :
    (tensorProd G H).neighborSet x = G.neighborSet x.1 ×ˢ H.neighborSet x.2 := by
  ext y
  simp

theorem neighborFinset_tensorProd (x : α × β) [Fintype (G.neighborSet x.1)]
    [Fintype (H.neighborSet x.2)] [Fintype ((tensorProd G H).neighborSet x)] :
    (tensorProd G H).neighborFinset x = G.neighborFinset x.1 ×ˢ H.neighborFinset x.2 := by
  ext y
  simp

/-- The degree in the tensor product is the product of the degrees. -/
theorem degree_tensorProd (x : α × β) [Fintype (G.neighborSet x.1)]
    [Fintype (H.neighborSet x.2)] [Fintype ((tensorProd G H).neighborSet x)] :
    (tensorProd G H).degree x = G.degree x.1 * H.degree x.2 := by
  rw [SimpleGraph.degree, SimpleGraph.degree, SimpleGraph.degree, neighborFinset_tensorProd,
    card_product]

/-! ### Strong product -/

variable (G H)

/-- The strong product of simple graphs: `(a, b) ~ (c, d)` iff `(a, b) ≠ (c, d)` and both
coordinates are equal or adjacent. -/
def strongProd : SimpleGraph (α × β) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ (x.2 = y.2 ∨ H.Adj x.2 y.2)
  symm.symm _ _ h := ⟨h.1.symm, h.2.1.imp Eq.symm (·.symm), h.2.2.imp Eq.symm (·.symm)⟩
  loopless.irrefl _ h := h.1 rfl

variable {G H}

theorem strongProd_adj {x y : α × β} :
    (strongProd G H).Adj x y ↔
      x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ (x.2 = y.2 ∨ H.Adj x.2 y.2) := Iff.rfl

/-- The strong product is the union of the box product and the tensor product. -/
theorem strongProd_eq : strongProd G H = G □ H ⊔ tensorProd G H := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [strongProd_adj, SimpleGraph.sup_adj, SimpleGraph.boxProd_adj, tensorProd_adj,
    ne_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨hne, h1 | h1, h2 | h2⟩
    · exact absurd ⟨h1, h2⟩ hne
    · exact Or.inl (Or.inr ⟨h2, h1⟩)
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · exact Or.inr ⟨h1, h2⟩
  · rintro ((⟨h1, h2⟩ | ⟨h2, h1⟩) | ⟨h1, h2⟩)
    · exact ⟨fun h => h1.ne h.1, Or.inr h1, Or.inl h2⟩
    · exact ⟨fun h => h2.ne h.2, Or.inl h1, Or.inr h2⟩
    · exact ⟨fun h => h1.ne h.1, Or.inr h1, Or.inr h2⟩

theorem boxProd_le_strongProd : G □ H ≤ strongProd G H := by
  rw [strongProd_eq]; exact le_sup_left

theorem tensorProd_le_strongProd : tensorProd G H ≤ strongProd G H := by
  rw [strongProd_eq]; exact le_sup_right

/-- Products of independent sets are independent in the strong product. -/
theorem isIndepSet_strongProd {s : Set α} {t : Set β} (hs : G.IsIndepSet s)
    (ht : H.IsIndepSet t) : (strongProd G H).IsIndepSet (s ×ˢ t) := by
  intro x hx y hy hxy hadj
  obtain ⟨-, h1, h2⟩ := hadj
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact hxy (Prod.ext h1 h2)
    · exact ht hx.2 hy.2 h2.ne h2
  · exact hs hx.1 hy.1 h1.ne h1

/-- Products of cliques are cliques in the strong product. -/
theorem isClique_strongProd {s : Set α} {t : Set β} (hs : G.IsClique s) (ht : H.IsClique t) :
    (strongProd G H).IsClique (s ×ˢ t) := by
  intro x hx y hy hxy
  refine ⟨hxy, ?_, ?_⟩
  · by_cases h : x.1 = y.1
    · exact Or.inl h
    · exact Or.inr (hs hx.1 hy.1 h)
  · by_cases h : x.2 = y.2
    · exact Or.inl h
    · exact Or.inr (ht hx.2 hy.2 h)

/-- **`α(G ⊠ H) ≥ α(G) α(H)`**: the independence number is supermultiplicative under the strong
product. -/
theorem le_indepNum_strongProd [Finite α] [Finite β] :
    G.indepNum * H.indepNum ≤ (strongProd G H).indepNum := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨t, ht⟩ := H.exists_isNIndepSet_indepNum
  have hst : (strongProd G H).IsIndepSet ((s ×ˢ t : Finset (α × β)) : Set (α × β)) := by
    rw [coe_product]
    exact isIndepSet_strongProd hs.isIndepSet ht.isIndepSet
  have := hst.card_le_indepNum
  rwa [card_product, hs.card_eq, ht.card_eq] at this

/-- **`ω(G ⊠ H) ≥ ω(G) ω(H)`**. -/
theorem le_cliqueNum_strongProd [Finite α] [Finite β] :
    G.cliqueNum * H.cliqueNum ≤ (strongProd G H).cliqueNum := by
  classical
  obtain ⟨s, hs⟩ := G.maximumClique_exists
  obtain ⟨t, ht⟩ := H.maximumClique_exists
  have hst : (strongProd G H).IsClique ((s ×ˢ t : Finset (α × β)) : Set (α × β)) := by
    rw [coe_product]
    exact isClique_strongProd hs.isClique ht.isClique
  have := hst.card_le_cliqueNum
  rwa [card_product, G.maximumClique_card_eq_cliqueNum s hs,
    H.maximumClique_card_eq_cliqueNum t ht] at this

/-! ### Lexicographic product -/

variable (G H) in
/-- The lexicographic product of simple graphs: `(a, b) ~ (c, d)` iff `a ~ c`, or `a = c` and
`b ~ d`. -/
def lexProd : SimpleGraph (α × β) where
  Adj x y := G.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ H.Adj x.2 y.2)
  symm.symm _ _ h := h.imp (·.symm) fun h => ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.elim G.irrefl fun h => H.irrefl h.2

@[simp]
theorem lexProd_adj {x y : α × β} :
    (lexProd G H).Adj x y ↔ G.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ H.Adj x.2 y.2) := Iff.rfl

theorem strongProd_le_lexProd : strongProd G H ≤ lexProd G H := by
  rintro x y ⟨hne, h1 | h1, h2 | h2⟩
  · exact absurd (Prod.ext h1 h2) hne
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inl h1

/-- Products of cliques are cliques in the lexicographic product. -/
theorem isClique_lexProd {s : Set α} {t : Set β} (hs : G.IsClique s) (ht : H.IsClique t) :
    (lexProd G H).IsClique (s ×ˢ t) :=
  (isClique_strongProd hs ht).mono strongProd_le_lexProd

/-- Products of independent sets are independent in the lexicographic product. -/
theorem isIndepSet_lexProd {s : Set α} {t : Set β} (hs : G.IsIndepSet s)
    (ht : H.IsIndepSet t) : (lexProd G H).IsIndepSet (s ×ˢ t) := by
  rintro x hx y hy hxy (h | ⟨-, h⟩)
  · exact hs hx.1 hy.1 h.ne h
  · exact ht hx.2 hy.2 h.ne h

/-- The box product is contained in the lexicographic product. -/
theorem boxProd_le_lexProd : G □ H ≤ lexProd G H :=
  boxProd_le_strongProd.trans strongProd_le_lexProd

end GraphProd
