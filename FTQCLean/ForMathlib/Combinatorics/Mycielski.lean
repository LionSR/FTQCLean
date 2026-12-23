/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Mycielski's construction: triangle-free graphs of large chromatic number

The *Mycielskian* `μ(G)` of a graph `G` on `V` has vertices `x_v` (copies), `y_v` (shadows) for
`v ∈ V`, and an apex `z`. The edges are `x_u x_v` and `x_u y_v` for every edge `uv` of `G`, and
`y_v z` for every `v`.

**Theorem** (`Mycielski.cliqueFree_three`). If `G` is triangle-free, so is `μ(G)`.

**Theorem** (`Mycielski.not_colorable_succ`). If `G` is not `k`-colourable, `μ(G)` is not
`(k+1)`-colourable.

**Corollary** (`Mycielski.exists_triangleFree_not_colorable`, Mycielski 1955). For every `k`
there is a finite triangle-free graph that is not `k`-colourable. This is the explicit,
deterministic counterpart of Erdős's probabilistic theorem `ErdosGirth.exists_girth_chromatic`
(for girth `4`).

**Proof of the colouring step.** Given a `(k+1)`-colouring `c` of `μ(G)`, recolour each `v` with
`c(x_v)`, unless `c(x_v) = c(z)`, in which case use `c(y_v) ≠ c(z)`. Adjacent `u, v` keep distinct
colours: two recoloured copies would share the colour `c(z)` although `x_u ∼ x_v`, and a mixed
pair is protected by the edge `y_u x_v`. The colour `c(z)` is never used, so `G` is
`k`-colourable.

## References

* J. Mycielski, *Sur le coloriage des graphes*, Colloq. Math. 3 (1955).
-/

open Finset SimpleGraph

namespace Mycielski

variable {V : Type*} (G : SimpleGraph V)

/-- The adjacency of the Mycielskian on `Option (V ⊕ V)`: `some (inl v)` is the copy `x_v`,
`some (inr v)` the shadow `y_v`, and `none` the apex `z`. -/
def adj : Option (V ⊕ V) → Option (V ⊕ V) → Prop
  | some (.inl u), some (.inl v) => G.Adj u v
  | some (.inl u), some (.inr v) => G.Adj u v
  | some (.inr u), some (.inl v) => G.Adj u v
  | some (.inr _), none => True
  | none, some (.inr _) => True
  | _, _ => False

/-- The Mycielskian `μ(G)`. -/
def myc : SimpleGraph (Option (V ⊕ V)) where
  Adj := adj G
  symm := ⟨by
    rintro (_ | _ | _) (_ | _ | _) h <;> simp only [adj] at h ⊢ <;> exact h.symm⟩
  loopless := ⟨by
    rintro (_ | _ | _) h <;> simp only [adj] at h
    exact G.irrefl h⟩

@[simp] theorem myc_adj_inl_inl (u v : V) :
    (myc G).Adj (some (.inl u)) (some (.inl v)) ↔ G.Adj u v := Iff.rfl

@[simp] theorem myc_adj_inl_inr (u v : V) :
    (myc G).Adj (some (.inl u)) (some (.inr v)) ↔ G.Adj u v := Iff.rfl

@[simp] theorem myc_adj_inr_inl (u v : V) :
    (myc G).Adj (some (.inr u)) (some (.inl v)) ↔ G.Adj u v := Iff.rfl

@[simp] theorem myc_adj_inr_inr (u v : V) :
    ¬ (myc G).Adj (some (.inr u)) (some (.inr v)) := id

@[simp] theorem myc_adj_inr_none (u : V) : (myc G).Adj (some (.inr u)) none := trivial

@[simp] theorem myc_adj_none_inr (u : V) : (myc G).Adj none (some (.inr u)) := trivial

@[simp] theorem myc_adj_inl_none (u : V) : ¬ (myc G).Adj (some (.inl u)) none := id

@[simp] theorem myc_adj_none_inl (u : V) : ¬ (myc G).Adj none (some (.inl u)) := id

theorem cliqueFree_three_iff {W : Type*} (H : SimpleGraph W) :
    H.CliqueFree 3 ↔ ∀ a b c, H.Adj a b → H.Adj a c → H.Adj b c → False := by
  classical
  constructor
  · intro h a b c hab hac hbc
    refine h {a, b, c} (is3Clique_iff.2 ⟨a, b, c, hab, hac, hbc, rfl⟩)
  · intro h s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.1 hs
    exact h a b c hab hac hbc

/-- **The Mycielskian of a triangle-free graph is triangle-free.** -/
theorem cliqueFree_three (hG : G.CliqueFree 3) : (myc G).CliqueFree 3 := by
  classical
  rw [cliqueFree_three_iff] at hG ⊢
  rintro (_ | a | a) (_ | b | b) (_ | c | c) hab hac hbc <;>
    simp only [myc, adj] at hab hac hbc <;> exact hG _ _ _ hab hac hbc

/-- **The colouring step.** If `μ(G)` is `(k+1)`-colourable then `G` is `k`-colourable. -/
theorem colorable_of_myc {k : ℕ} (h : (myc G).Colorable (k + 1)) : G.Colorable k := by
  classical
  obtain ⟨C⟩ := h
  set p := C none with hp
  have hy : ∀ v, C (some (.inr v)) ≠ p := fun v => C.valid (myc_adj_inr_none G v)
  let col : V → {a : Fin (k + 1) // a ≠ p} := fun v =>
    if hx : C (some (.inl v)) = p then ⟨C (some (.inr v)), hy v⟩ else ⟨C (some (.inl v)), hx⟩
  have hcol : ∀ {u v}, G.Adj u v → col u ≠ col v := by
    intro u v huv heq
    simp only [col] at heq
    by_cases hu : C (some (.inl u)) = p <;> by_cases hv : C (some (.inl v)) = p <;>
      simp only [hu, hv, ↓reduceDIte, Subtype.mk.injEq] at heq
    · exact C.valid ((myc_adj_inl_inl G u v).2 huv) (hu.trans hv.symm)
    · exact C.valid ((myc_adj_inr_inl G u v).2 huv) heq
    · exact C.valid ((myc_adj_inl_inr G u v).2 huv) heq
    · exact C.valid ((myc_adj_inl_inl G u v).2 huv) heq
  have := (Coloring.mk col hcol).colorable
  simpa [Fintype.card_subtype_compl] using this

theorem not_colorable_succ {k : ℕ} (h : ¬ G.Colorable k) : ¬ (myc G).Colorable (k + 1) :=
  fun h' => h (colorable_of_myc G h')

/-- **Mycielski's theorem.** For every `k` there is a finite triangle-free graph that is not
`k`-colourable. -/
theorem exists_triangleFree_not_colorable (k : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), H.CliqueFree 3 ∧ ¬ H.Colorable k := by
  induction k with
  | zero =>
    refine ⟨Unit, inferInstance, ⊥, ?_, ?_⟩
    · rw [cliqueFree_three_iff]
      intro a b c hab
      simp at hab
    · rw [colorable_zero_iff]
      exact not_isEmpty_of_nonempty Unit
  | succ k ih =>
    obtain ⟨W, _, H, hH, hk⟩ := ih
    classical
    exact ⟨Option (W ⊕ W), inferInstance, myc H, cliqueFree_three H hH, not_colorable_succ H hk⟩

end Mycielski
