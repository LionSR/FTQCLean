/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# The partner function of a matching

`Mathlib.Combinatorics.SimpleGraph.Matching` lists as TODO an `other` function for matchings. For
a matching `M` and a vertex `v` of `M`, `MatchingOther.other h hv` is the unique `M`-neighbour of
`v`. We prove that it is a fixed-point-free involution of `M.verts`, relate it to
`IsMatching.toEdge`, and show that perfect matchings of `G` correspond exactly to
fixed-point-free involutions `σ` of `V` with `G.Adj v (σ v)` for all `v`.

## Main results

* `MatchingOther.adj_other`, `other_eq_iff`, `other_other`, `other_ne`.
* `MatchingOther.toEdge_eq`: `h.toEdge v = s(v, other v)`.
* `MatchingOther.otherPerm`: the partner involution as a permutation of `M.verts`.
* `MatchingOther.perfectPartner`, `perfectPartner_involutive`, `adj_perfectPartner`.
* `MatchingOther.ofInvolution`, `isPerfectMatching_ofInvolution`: the converse construction, and
  `perfectPartner_ofInvolution`, `ofInvolution_perfectPartner`: the two are mutually inverse.
-/

namespace MatchingOther

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {M : G.Subgraph} {u v w : V}

/-- The partner of a vertex `v` of a matching `M`: its unique `M`-neighbour. -/
noncomputable def other (h : M.IsMatching) (hv : v ∈ M.verts) : V := (h hv).choose

theorem adj_other (h : M.IsMatching) (hv : v ∈ M.verts) : M.Adj v (other h hv) :=
  (h hv).choose_spec.1

theorem other_eq_iff (h : M.IsMatching) (hv : v ∈ M.verts) : other h hv = w ↔ M.Adj v w :=
  ⟨fun e => e ▸ adj_other h hv, fun hw => ((h hv).choose_spec.2 w hw).symm⟩

theorem other_eq_of_adj (h : M.IsMatching) (hvw : M.Adj v w) : other h hvw.fst_mem = w :=
  (other_eq_iff h _).2 hvw

theorem other_mem (h : M.IsMatching) (hv : v ∈ M.verts) : other h hv ∈ M.verts :=
  (adj_other h hv).snd_mem

theorem other_ne (h : M.IsMatching) (hv : v ∈ M.verts) : other h hv ≠ v :=
  (adj_other h hv).ne.symm

theorem adj_other_graph (h : M.IsMatching) (hv : v ∈ M.verts) : G.Adj v (other h hv) :=
  (adj_other h hv).adj_sub

/-- The partner of the partner is the vertex itself. -/
@[simp]
theorem other_other (h : M.IsMatching) (hv : v ∈ M.verts) :
    other h (other_mem h hv) = v :=
  (other_eq_iff h _).2 (adj_other h hv).symm

theorem other_injective (h : M.IsMatching) (hv : v ∈ M.verts) (hw : w ∈ M.verts)
    (e : other h hv = other h hw) : v = w := by
  have hv' := adj_other h hv
  have hw' := adj_other h hw
  rw [e] at hv'
  exact h.eq_of_adj_right hv' hw'

theorem toEdge_eq (h : M.IsMatching) (hv : v ∈ M.verts) :
    (h.toEdge ⟨v, hv⟩ : Sym2 V) = s(v, other h hv) := by
  rw [h.toEdge_eq_of_adj (adj_other h hv)]

/-- The partner involution as a permutation of the vertices of the matching. -/
noncomputable def otherPerm (h : M.IsMatching) : Equiv.Perm M.verts where
  toFun x := ⟨other h x.property, other_mem h x.property⟩
  invFun x := ⟨other h x.property, other_mem h x.property⟩
  left_inv x := Subtype.ext (other_other h x.property)
  right_inv x := Subtype.ext (other_other h x.property)

@[simp]
theorem otherPerm_apply (h : M.IsMatching) (x : M.verts) :
    (otherPerm h x : V) = other h x.property := rfl

theorem otherPerm_involutive (h : M.IsMatching) : Function.Involutive (otherPerm h) :=
  fun x => Subtype.ext (other_other h x.property)

theorem otherPerm_ne (h : M.IsMatching) (x : M.verts) : otherPerm h x ≠ x :=
  fun e => other_ne h x.property (congrArg Subtype.val e)

/-! ### Perfect matchings and fixed-point-free involutions -/

/-- The partner function of a perfect matching, as a function on all of `V`. -/
noncomputable def perfectPartner (h : M.IsPerfectMatching) (v : V) : V :=
  other h.1 (h.2 v)

theorem adj_perfectPartner (h : M.IsPerfectMatching) (v : V) : M.Adj v (perfectPartner h v) :=
  adj_other _ _

theorem perfectPartner_involutive (h : M.IsPerfectMatching) :
    Function.Involutive (perfectPartner h) :=
  fun v => (other_eq_iff h.1 _).2 (adj_perfectPartner h v).symm

theorem perfectPartner_ne (h : M.IsPerfectMatching) (v : V) : perfectPartner h v ≠ v :=
  other_ne _ _

theorem perfectPartner_eq_iff (h : M.IsPerfectMatching) : perfectPartner h v = w ↔ M.Adj v w :=
  other_eq_iff _ _

/-- The subgraph of `G` given by a fixed-point-free involution `σ` adjacent along `G`. -/
def ofInvolution (σ : V → V) (hG : ∀ v, G.Adj v (σ v)) (hσ : Function.Involutive σ) :
    G.Subgraph where
  verts := Set.univ
  Adj v w := σ v = w
  adj_sub := by rintro v _ rfl; exact hG v
  edge_vert _ := Set.mem_univ _
  symm := ⟨by rintro v _ rfl; exact hσ v⟩

@[simp]
theorem ofInvolution_adj (σ : V → V) (hG : ∀ v, G.Adj v (σ v)) (hσ : Function.Involutive σ) :
    (ofInvolution σ hG hσ).Adj v w ↔ σ v = w := Iff.rfl

theorem isPerfectMatching_ofInvolution (σ : V → V) (hG : ∀ v, G.Adj v (σ v))
    (hσ : Function.Involutive σ) : (ofInvolution σ hG hσ).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro v
  exact ⟨σ v, rfl, fun w (hw : σ v = w) => hw.symm⟩

theorem perfectPartner_ofInvolution (σ : V → V) (hG : ∀ v, G.Adj v (σ v))
    (hσ : Function.Involutive σ) :
    perfectPartner (isPerfectMatching_ofInvolution σ hG hσ) = σ := by
  funext v
  exact (perfectPartner_eq_iff _).2 rfl

theorem ofInvolution_perfectPartner (h : M.IsPerfectMatching) :
    ofInvolution (perfectPartner h) (fun v => (adj_perfectPartner h v).adj_sub)
      (perfectPartner_involutive h) = M := by
  ext v w
  · simp only [ofInvolution, Set.mem_univ, true_iff]
    exact h.2 v
  · exact perfectPartner_eq_iff h

/-- A graph has a perfect matching iff it admits a fixed-point-free involution moving every
vertex to a neighbour. -/
theorem exists_isPerfectMatching_iff :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔
      ∃ σ : V → V, Function.Involutive σ ∧ ∀ v, G.Adj v (σ v) := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨perfectPartner hM, perfectPartner_involutive hM,
      fun v => (adj_perfectPartner hM v).adj_sub⟩
  · rintro ⟨σ, hσ, hG⟩
    exact ⟨_, isPerfectMatching_ofInvolution σ hG hσ⟩

end MatchingOther
