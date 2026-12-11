/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation


/-!
# The Gallai–Roy–Vitaver theorem

**Theorem** (`GallaiRoy.colorable_of_orientation`; Gallai 1968, Roy 1967, Vitaver 1962). If `D`
orients every edge of `G` and every directed path of `D` has at most `k` vertices, then `G` is
`k`-colourable. Conversely (`GallaiRoy.exists_orientation`), a `k`-colouring gives an orientation,
from smaller to larger colours, whose directed walks have at most `k` vertices. Hence
(`GallaiRoy.colorable_iff`) the chromatic number is the minimum, over orientations, of the number
of vertices of a longest directed path.

**Proof.** Choose a maximal acyclic subset `E` of the arcs of `D`. Paths in `E` are paths in `D`,
so they have at most `k` vertices. Colour `v` by the number `f v` of vertices of a longest
`E`-path ending at `v`. For an arc `u → v` of `D`: if it lies in `E`, then a longest path to `u`
extends to `v`, so `f u < f v`; otherwise adding it to `E` creates a cycle, so `E` has a path
from `v` to `u` and `f v < f u`. Either way `f u ≠ f v`.

Directed paths are lists `l` with `l.Nodup` and `l.IsChain D`. Acyclicity of a relation `R` is
`∀ x, ¬ TransGen R x x`; chains of an acyclic relation have no repeated vertices
(`GallaiRoy.nodup_of_isChain`).
-/

open Relation Finset

namespace GallaiRoy

variable {V : Type*}

/-- A chain ending at `a` extends along `TransGen R a b` to a longer chain ending at `b`. -/
theorem exists_chain_of_transGen {R : V → V → Prop} {l : List V} {a b : V}
    (hl : l.IsChain R) (ha : l.getLast? = some a) (hab : TransGen R a b) :
    ∃ l' : List V, l'.IsChain R ∧ l'.getLast? = some b ∧ l.length < l'.length := by
  induction hab with
  | single h =>
    exact ⟨l ++ [_], hl.append (List.isChain_singleton _) (by simpa [ha] using h), by simp,
      by simp⟩
  | tail _ hcb ih =>
    obtain ⟨l', hl', hc, hlen⟩ := ih
    exact ⟨l' ++ [_], hl'.append (List.isChain_singleton _) (by simpa [hc] using hcb), by simp,
      by simp; omega⟩

/-- Chains of an acyclic relation have no repeated entries. -/
theorem nodup_of_isChain {R : V → V → Prop} (hR : ∀ x, ¬ TransGen R x x) {l : List V}
    (hl : l.IsChain R) : l.Nodup := by
  have : l.Pairwise (TransGen R) := (hl.imp fun _ _ h => TransGen.single h).pairwise
  refine this.imp ?_
  intro a b h heq
  subst heq
  exact hR a h

/-- A path using the extra arc `u → v` passes through `u` and then leaves `v`. -/
theorem transGen_insert {R : V → V → Prop} {u v a b : V}
    (h : TransGen (fun x y => R x y ∨ (x = u ∧ y = v)) a b) :
    TransGen R a b ∨
      (ReflTransGen R a u ∧ ReflTransGen (fun x y => R x y ∨ (x = u ∧ y = v)) v b) := by
  induction h with
  | single h =>
    rcases h with h | ⟨rfl, rfl⟩
    · exact Or.inl (.single h)
    · exact Or.inr ⟨.refl, .refl⟩
  | tail _ hcb ih =>
    rcases ih with ih | ⟨h1, h2⟩
    · rcases hcb with h | ⟨rfl, rfl⟩
      · exact Or.inl (ih.tail h)
      · exact Or.inr ⟨ih.to_reflTransGen, .refl⟩
    · exact Or.inr ⟨h1, h2.tail hcb⟩

/-- If adding the arc `u → v` to an acyclic relation creates a cycle, there is a path from `v`
to `u`. -/
theorem reflTransGen_of_cycle {R : V → V → Prop} {u v x : V} (hR : ∀ x, ¬ TransGen R x x)
    (h : TransGen (fun x y => R x y ∨ (x = u ∧ y = v)) x x) : ReflTransGen R v u := by
  rcases transGen_insert h with h | ⟨h1, h2⟩
  · exact absurd h (hR x)
  · rcases reflTransGen_iff_eq_or_transGen.1 h2 with rfl | h
    · exact h1
    · rcases transGen_insert h with h | ⟨h3, -⟩
      · exact h.to_reflTransGen.trans h1
      · exact h3

variable [Finite V]

/-- **Gallai–Roy–Vitaver.** If every directed path of an orientation `D` of `G` has at most `k`
vertices, then `G` is `k`-colourable. -/
theorem colorable_of_orientation (G : SimpleGraph V) (D : V → V → Prop)
    (hD : ∀ u v, G.Adj u v → D u v ∨ D v u) (k : ℕ)
    (hk : ∀ l : List V, l.Nodup → l.IsChain D → l.length ≤ k) : G.Colorable k := by
  classical
  have := Fintype.ofFinite V
  let S : Finset (V × V) := univ.filter fun p => D p.1 p.2
  let Acyc : Finset (V × V) → Prop := fun E => ∀ x, ¬ TransGen (fun a b => (a, b) ∈ E) x x
  obtain ⟨E, hE, hmax⟩ := exists_max_image (S.powerset.filter Acyc) card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, fun x h => by cases h <;> simp_all⟩⟩
  rw [mem_filter, mem_powerset] at hE
  obtain ⟨hES, hacyc⟩ := hE
  set R : V → V → Prop := fun a b => (a, b) ∈ E with hRdef
  have hRD : ∀ a b, R a b → D a b := fun a b h => (mem_filter.1 (hES h)).2
  have hlen : ∀ l : List V, l.IsChain R → l.length ≤ k ∧ l.length ≤ Fintype.card V := by
    intro l hl
    have hnd := nodup_of_isChain hacyc hl
    exact ⟨hk l hnd (hl.imp fun a b h => hRD a b h), hnd.length_le_card⟩
  let P : V → ℕ → Prop := fun v n => ∃ l : List V, l.IsChain R ∧ l.getLast? = some v ∧
    l.length = n
  let f : V → ℕ := fun v => Nat.findGreatest (P v) (Fintype.card V)
  have hP1 : ∀ v, P v 1 := fun v => ⟨[v], List.isChain_singleton _, rfl, rfl⟩
  have hcard : ∀ v : V, 1 ≤ Fintype.card V := fun v => Fintype.card_pos_iff.2 ⟨v⟩
  have hP : ∀ v, P v (f v) := fun v => Nat.findGreatest_spec (hcard v) (hP1 v)
  have hle : ∀ v (l : List V), l.IsChain R → l.getLast? = some v → l.length ≤ f v :=
    fun v l hl hv => Nat.le_findGreatest (hlen l hl).2 ⟨l, hl, hv, rfl⟩
  have hlt : ∀ u v, TransGen R u v → f u < f v := by
    intro u v h
    obtain ⟨l, hl, hu, hl'⟩ := hP u
    obtain ⟨l', hl'', hv, hlen'⟩ := exists_chain_of_transGen hl hu h
    have := hle v l' hl'' hv
    omega
  have hf1 : ∀ v, 1 ≤ f v := fun v => Nat.le_findGreatest (hcard v) (hP1 v)
  have hfk : ∀ v, f v ≤ k := by
    intro v
    obtain ⟨l, hl, -, hl'⟩ := hP v
    rw [← hl']
    exact (hlen l hl).1
  have key : ∀ u v, G.Adj u v → D u v → f u ≠ f v := by
    intro u v huv hDuv
    by_cases hE : (u, v) ∈ E
    · exact (hlt u v (.single hE)).ne
    · have hnot : ¬ Acyc (insert (u, v) E) := by
        intro hA
        have hmem : insert (u, v) E ∈ S.powerset.filter Acyc :=
          mem_filter.2 ⟨mem_powerset.2 (insert_subset (mem_filter.2 ⟨mem_univ _, hDuv⟩) hES),
            hA⟩
        have := hmax _ hmem
        rw [card_insert_of_notMem hE] at this
        omega
      simp only [Acyc, not_forall, not_not] at hnot
      obtain ⟨x, hx⟩ := hnot
      have hx' : TransGen (fun a b => R a b ∨ (a = u ∧ b = v)) x x := by
        refine TransGen.mono (fun a b h => ?_) x x hx
        rw [mem_insert, Prod.mk.injEq] at h
        exact h.symm
      have hvu := reflTransGen_of_cycle hacyc hx'
      rcases reflTransGen_iff_eq_or_transGen.1 hvu with h | h
      · exact absurd h (G.ne_of_adj huv)
      · exact (hlt v u h).ne'
  refine ⟨SimpleGraph.Coloring.mk (fun v => (⟨f v - 1, by have := hf1 v; have := hfk v; omega⟩ :
    Fin k)) fun {u v} huv heq => ?_⟩
  rw [Fin.ext_iff] at heq
  have h1 := hf1 u
  have h2 := hf1 v
  rcases hD u v huv with h | h
  · exact key u v huv h (by simp only at heq; omega)
  · exact key v u huv.symm h (by simp only at heq; omega)

omit [Finite V] in
/-- An orientation from smaller to larger colours: every directed walk has at most `k` vertices.
-/
theorem exists_orientation {G : SimpleGraph V} {k : ℕ} (hG : G.Colorable k) :
    ∃ D : V → V → Prop, (∀ u v, G.Adj u v → D u v ∨ D v u) ∧ (∀ u v, D u v → G.Adj u v) ∧
      ∀ l : List V, l.IsChain D → l.length ≤ k := by
  obtain ⟨c⟩ := hG
  refine ⟨fun u v => G.Adj u v ∧ c u < c v, fun u v huv => ?_, fun u v h => h.1, fun l hl => ?_⟩
  · rcases lt_or_gt_of_ne (c.valid huv) with h | h
    · exact Or.inl ⟨huv, h⟩
    · exact Or.inr ⟨huv.symm, h⟩
  · have hc : (l.map c).IsChain (· < ·) := (List.isChain_map c).2 (hl.imp fun _ _ h => h.2)
    have hnd : (l.map c).Nodup := hc.pairwise.imp ne_of_lt
    simpa using hnd.length_le_card

/-- **Gallai–Roy–Vitaver.** `G` is `k`-colourable if and only if some orientation of `G` has no
directed path on more than `k` vertices. -/
theorem colorable_iff (G : SimpleGraph V) (k : ℕ) :
    G.Colorable k ↔ ∃ D : V → V → Prop, (∀ u v, G.Adj u v → D u v ∨ D v u) ∧
      ∀ l : List V, l.Nodup → l.IsChain D → l.length ≤ k := by
  constructor
  · intro hG
    obtain ⟨D, hD, -, hl⟩ := exists_orientation hG
    exact ⟨D, hD, fun l _ h => hl l h⟩
  · rintro ⟨D, hD, hl⟩
    exact colorable_of_orientation G D hD k hl

end GallaiRoy
