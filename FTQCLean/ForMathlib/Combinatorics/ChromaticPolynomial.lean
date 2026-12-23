/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Whitney's expansion of the chromatic polynomial

For a finite simple graph `G` with edge set `E` and a finite colour set `α` with `k` colours,
let `P(G, α)` be the number of proper colourings `V → α`.

**Theorem** (Whitney 1932, `card_proper_eq`).

`P(G, α) = ∑_{S ⊆ E} (-1)^{|S|} k^{c(S)}`,

where `c(S)` is the number of connected components of the spanning subgraph `(V, S)`.  So the
number of proper `k`-colourings is the value at `k` of the integer polynomial
`χ_G = ∑_{S ⊆ E} (-1)^{|S|} X^{c(S)}`: the *chromatic polynomial* (`eval_chromaticPoly`).

The proof combines two steps:

* `card_proper_eq_sum_mono`: inclusion–exclusion over the set of monochromatic edges;
* `card_mono_eq`: a colouring is monochromatic on every edge of `S` iff it is constant on the
  connected components of `(V, S)`, so there are `k^{c(S)}` of them.
-/

open Finset

namespace ChromaticPolynomial

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (α : Type*) [Fintype α] [DecidableEq α]

/-- `c` is monochromatic on the edge `e`. -/
def MonoEdge (c : V → α) (e : Sym2 V) : Prop := ∀ u ∈ e, ∀ v ∈ e, c u = c v

instance (c : V → α) (e : Sym2 V) : Decidable (MonoEdge α c e) := by
  unfold MonoEdge; infer_instance

/-- `c` is a proper colouring of `G`. -/
def Proper (c : V → α) : Prop := ∀ u v, G.Adj u v → c u ≠ c v

instance (c : V → α) : Decidable (Proper G α c) := by unfold Proper; infer_instance

/-- The number of proper colourings. -/
def numProper : ℕ := #{c : V → α | Proper G α c}

/-- The spanning subgraph with edge set `S`. -/
abbrev sub (S : Finset (Sym2 V)) : SimpleGraph V := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))

/-- Number of connected components of the spanning subgraph `(V, S)`. -/
noncomputable def comps (S : Finset (Sym2 V)) : ℕ := Nat.card (sub S).ConnectedComponent

omit [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] in
lemma monoEdge_mk {c : V → α} {u v : V} : MonoEdge α c s(u, v) ↔ c u = c v := by
  constructor
  · intro h; exact h u (Sym2.mem_mk_left u v) v (Sym2.mem_mk_right u v)
  · intro h a ha b hb
    rcases Sym2.mem_iff.1 ha with rfl | rfl <;> rcases Sym2.mem_iff.1 hb with rfl | rfl <;>
      simp [h]

omit [DecidableEq V] [Fintype α] [DecidableEq α] in
lemma proper_iff (c : V → α) : Proper G α c ↔ ∀ e ∈ G.edgeFinset, ¬ MonoEdge α c e := by
  constructor
  · intro h e he
    induction e using Sym2.ind with
    | mk u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rw [monoEdge_mk]; exact h u v he
  · intro h u v huv
    have := h s(u, v) (by simpa using huv)
    rwa [monoEdge_mk] at this

/-- **Inclusion–exclusion** over monochromatic edges. -/
theorem card_proper_eq_sum_mono :
    (numProper G α : ℤ) = ∑ S ∈ G.edgeFinset.powerset,
      (-1) ^ #S * (#{c : V → α | ∀ e ∈ S, MonoEdge α c e} : ℤ) := by
  classical
  -- `B c` is the set of monochromatic edges of `c`
  set B : (V → α) → Finset (Sym2 V) := fun c => G.edgeFinset.filter (MonoEdge α c)
  have hsub : ∀ c (S : Finset (Sym2 V)), S ∈ G.edgeFinset.powerset →
      ((∀ e ∈ S, MonoEdge α c e) ↔ S ⊆ B c) := by
    intro c S hS
    rw [mem_powerset] at hS
    constructor
    · intro h e he; exact mem_filter.2 ⟨hS he, h e he⟩
    · intro h e he; exact (mem_filter.1 (h he)).2
  calc (numProper G α : ℤ)
      = ∑ c : V → α, if B c = ∅ then (1 : ℤ) else 0 := by
        rw [numProper, sum_boole]
        congr 2
        ext c
        simp only [mem_filter, mem_univ, true_and, proper_iff, B, filter_eq_empty_iff]
    _ = ∑ c : V → α, ∑ S ∈ (B c).powerset, (-1 : ℤ) ^ #S := by
        refine sum_congr rfl fun c _ => ?_
        rw [sum_powerset_neg_one_pow_card]
    _ = ∑ c : V → α, ∑ S ∈ G.edgeFinset.powerset,
          if ∀ e ∈ S, MonoEdge α c e then (-1 : ℤ) ^ #S else 0 := by
        refine sum_congr rfl fun c _ => ?_
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext S
        simp only [mem_powerset, mem_filter]
        constructor
        · intro h
          have hS : S ⊆ G.edgeFinset := h.trans (filter_subset _ _)
          exact ⟨hS, (hsub c S (mem_powerset.2 hS)).2 h⟩
        · rintro ⟨hS, h⟩
          exact (hsub c S (mem_powerset.2 hS)).1 h
    _ = ∑ S ∈ G.edgeFinset.powerset,
          (-1) ^ #S * (#{c : V → α | ∀ e ∈ S, MonoEdge α c e} : ℤ) := by
        rw [sum_comm]
        refine sum_congr rfl fun S _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

omit [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] in
/-- A colouring monochromatic on all edges of `S` is constant along walks of `(V, S)`. -/
lemma eq_of_reachable {S : Finset (Sym2 V)} {c : V → α} (h : ∀ e ∈ S, MonoEdge α c e)
    {u v : V} (huv : (sub S).Reachable u v) : c u = c v := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => rfl
  | cons hadj _ ih =>
    rw [← ih]
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    exact (monoEdge_mk α).1 (h _ hadj.1)

omit [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] in
lemma mono_of_comp {S : Finset (Sym2 V)} (f : (sub S).ConnectedComponent → α) :
    ∀ e ∈ S, MonoEdge α (fun v => f ((sub S).connectedComponentMk v)) e := by
  intro e he
  induction e using Sym2.ind with
  | mk u v =>
    rw [monoEdge_mk]
    by_cases huv : u = v
    · rw [huv]
    · exact congrArg f (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨he, huv⟩))

/-- Colourings monochromatic on `S` correspond to colourings of the components of `(V, S)`. -/
noncomputable def monoEquiv (S : Finset (Sym2 V)) :
    ((sub S).ConnectedComponent → α) ≃ {c : V → α // ∀ e ∈ S, MonoEdge α c e} where
  toFun f := ⟨fun v => f ((sub S).connectedComponentMk v), mono_of_comp α f⟩
  invFun c := Quot.lift c.val fun _ _ h => eq_of_reachable α c.property h
  left_inv f := by
    funext x
    induction x using SimpleGraph.ConnectedComponent.ind with
    | h v => rfl
  right_inv c := rfl

/-- There are `k^{c(S)}` colourings monochromatic on every edge of `S`. -/
theorem card_mono_eq (S : Finset (Sym2 V)) :
    #{c : V → α | ∀ e ∈ S, MonoEdge α c e} = Fintype.card α ^ comps S := by
  classical
  rw [comps, ← Nat.card_eq_fintype_card, ← Nat.card_fun, Nat.card_congr (monoEquiv α S),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Whitney's theorem.**  `P(G, α) = ∑_{S ⊆ E} (-1)^{|S|} k^{c(S)}`. -/
theorem card_proper_eq :
    (numProper G α : ℤ) = ∑ S ∈ G.edgeFinset.powerset,
      (-1) ^ #S * (Fintype.card α : ℤ) ^ comps S := by
  rw [card_proper_eq_sum_mono]
  refine sum_congr rfl fun S _ => ?_
  rw [card_mono_eq]
  push_cast
  rfl

/-- The chromatic polynomial `χ_G = ∑_{S ⊆ E} (-1)^{|S|} X^{c(S)}`. -/
noncomputable def chromaticPoly : Polynomial ℤ :=
  ∑ S ∈ G.edgeFinset.powerset, Polynomial.C ((-1) ^ #S) * Polynomial.X ^ comps S

/-- The chromatic polynomial evaluated at `k = |α|` counts proper `α`-colourings. -/
theorem eval_chromaticPoly : (chromaticPoly G).eval (Fintype.card α : ℤ) = numProper G α := by
  rw [card_proper_eq, chromaticPoly, Polynomial.eval_finsetSum]
  simp

end ChromaticPolynomial
