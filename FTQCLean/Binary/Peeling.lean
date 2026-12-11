/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.EndpointPairing
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Relation

/-!
# The peeling decoder

Delfosse and Zémor decode a surface code over the erasure channel by *peeling* a spanning forest
of the erased edges (arXiv:1703.01517v1, Algorithms 1 and 2, Lemma 2, Theorems 1 and 2). This
file proves their correctness statements on an arbitrary finite graph with *open* vertices.

## The model

The graph has edges `E` and vertices `V`; edge `e` joins `(ends e).1` and `(ends e).2`. A set of
*open* vertices `O` (the open boundary vertices of a surface with boundaries, which carry no
check) is fixed. A `Z` error is a vector `z : E → F2`; its syndrome is its *relative boundary*
`relBd ends O z`: the vertices outside `O` at which `z` has odd degree. A *relative cycle* is a
vector with relative boundary `0`. With `O = ∅` this is the closed-surface case of Algorithm 1.

An erasure is a finite set of edges `ε`; `supp ε` is the subspace of vectors supported in `ε`.
A *relative forest* is a set of edges supporting no nonzero relative cycle (`IsForest`); it
*spans* `ε` if it lies in `ε` and every syndrome of an error in `ε` is the syndrome of an error
in the forest (`Spans`). A spanning relative forest of every erasure exists (`exists_spans`): a
largest relative forest inside `ε`. This replaces the construction of step 1 of Algorithms 1
and 2, which is one way to build one; any spanning relative forest serves (see the docstring of
`exists_spans`).

## Main results

* `relBd_eq_of_isLeaf`: **Lemma 2** (the leaf alternative). For a leaf `e` of a forest `F` with
  pendant vertex `u ∉ O` and any `A` supported in `F`, the syndrome of `A` at `u` is the
  coefficient of `e` in `A`: either (R1) `u ∈ ∂A` and `e ∈ A`, or (R2) `u ∉ ∂A` and `e ∉ A`.
* `existsUnique_of_spans`: the existence and uniqueness step of **Theorems 1 and 2**: for a
  spanning relative forest `F` of `ε` and an error `e` in `ε`, exactly one `A` supported in `F`
  has the syndrome of `e`.
* `Step`, `Run`: the peeling loop (step 3 of Algorithms 1 and 2): remove a leaf edge `e` with
  pendant vertex `u ∉ O`; if `u` is in the current syndrome, add `e` to the correction and
  flip both ends of `e` in the syndrome (rule R1), otherwise do nothing (rule R2). Any order of
  the leaves is allowed.
* `Run.correct`: every complete run of the peeling loop from a syndrome realisable in `F` ends
  with the empty syndrome and returns a correction supported in `F` with the given syndrome.
  `Run.eq_of_isForest`: on a relative forest the result is that unique correction, so it does
  not depend on the order of the leaves.
* `exists_isLeaf`: a nonempty relative forest has a leaf with a pendant vertex outside `O`, so
  the loop only stops when the forest is empty; `exists_run`: a complete run exists.
* `peeling_decoder`: **Theorems 1 and 2**, correctness part. For any erasure `ε` and any error
  `e` supported in `ε`, peeling a spanning relative forest of `ε` from the syndrome of `e`
  terminates and returns a correction supported in `ε` with the syndrome of `e`.

That such a correction is a most likely coset (Lemma 1 of the source) is in
`FTQCLean.Stabilizer.ErasureML`. The linear running time of Theorems 1 and 2 is not formalized.

Source: N. Delfosse and G. Zémor, *Linear-time maximum likelihood decoding of surface codes over
the quantum erasure channel*, arXiv:1703.01517v1 (Phys. Rev. Research 2, 033042 (2020)).
-/

open Finset

namespace Peeling

variable {V E : Type*} [DecidableEq V]
variable (ends : E → V × V) (O : V → Prop) [DecidablePred O]

/-! ### Relative boundary and supports -/

section Boundary

variable [Fintype E]

/-- The **relative boundary** (the syndrome of a `Z` error): the vertices outside `O` at which
`z` has odd degree. A loop edge contributes nothing.

Source: Delfosse–Zémor, arXiv:1703.01517v1, "Kitaev's surface codes" (`σ = ∂(A)`) and
"Surfaces with boundaries" (restricted to non-open vertices). -/
def relBd : (E → F2) →ₗ[F2] (V → F2) where
  toFun z v := if O v then 0 else ∑ e, z e * EndpointPairing.mark (ends e).1 (ends e).2 v
  map_add' z w := by
    funext v
    by_cases hv : O v
    · simp [hv]
    · simp [hv, add_mul, Finset.sum_add_distrib]
  map_smul' a z := by
    funext v
    by_cases hv : O v
    · simp [hv]
    · simp [hv, Finset.mul_sum, mul_assoc]

theorem relBd_apply (z : E → F2) (v : V) :
    relBd ends O z v =
      if O v then 0 else ∑ e, z e * EndpointPairing.mark (ends e).1 (ends e).2 v :=
  rfl

theorem relBd_apply_of_open (z : E → F2) {v : V} (hv : O v) : relBd ends O z v = 0 := by
  simp [relBd_apply, hv]

end Boundary

/-- The vectors supported in a set of edges. -/
def supp (ε : Finset E) : Submodule F2 (E → F2) where
  carrier := {z | ∀ e ∉ ε, z e = 0}
  add_mem' {z w} hz hw e he := by simp [hz e he, hw e he]
  zero_mem' e _ := rfl
  smul_mem' a z hz e he := by simp [hz e he]

theorem mem_supp {ε : Finset E} {z : E → F2} : z ∈ supp ε ↔ ∀ e ∉ ε, z e = 0 := Iff.rfl

theorem supp_mono {ε ε' : Finset E} (h : ε ⊆ ε') : supp ε ≤ supp ε' :=
  fun _ hz e he => hz e fun h' => he (h h')

theorem supp_empty : supp (∅ : Finset E) = ⊥ := by
  ext z
  simp only [mem_supp, Finset.notMem_empty, not_false_eq_true, forall_const,
    Submodule.mem_bot]
  exact ⟨fun h => funext h, fun h e => h ▸ rfl⟩

theorem single_mem_supp [DecidableEq E] {ε : Finset E} {e : E} (he : e ∈ ε) (a : F2) :
    Pi.single e a ∈ supp ε := by
  intro f hf
  have : f ≠ e := fun h => hf (h ▸ he)
  simp [this]

/-- `supp s` is the space of functions on `s`. -/
def suppEquiv (s : Finset E) [DecidablePred (· ∈ s)] : supp s ≃ₗ[F2] (s → F2) where
  toFun z i := (z : E → F2) i
  invFun g := ⟨fun e => if h : e ∈ s then g ⟨e, h⟩ else 0, fun e he => by simp [he]⟩
  left_inv z := by
    ext e
    by_cases he : e ∈ s
    · simp [he]
    · simp [he, z.property e he]
  right_inv g := by
    funext i
    simp [i.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_supp (s : Finset E) : Module.finrank F2 (supp s) = s.card := by
  classical
  rw [(suppEquiv s).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-! ### Relative forests and spanning forests -/

section Forest

variable [Fintype E]

/-- A **relative forest**: a set of edges supporting no nonzero relative cycle. (No cycle, no
loop edge, and no path between two open vertices.) -/
def IsForest (F : Finset E) : Prop :=
  ∀ z ∈ supp F, relBd ends O z = 0 → z = 0

/-- `F` **spans** the erasure `ε`: it lies in `ε`, and every syndrome of an error supported in
`ε` is the syndrome of an error supported in `F`. -/
def Spans (ε F : Finset E) : Prop :=
  F ⊆ ε ∧ ∀ z ∈ supp ε, ∃ a ∈ supp F, relBd ends O a = relBd ends O z

variable {ends O}

theorem IsForest.mono {F F' : Finset E} (h : IsForest ends O F) (hF : F' ⊆ F) :
    IsForest ends O F' :=
  fun z hz => h z (supp_mono hF hz)

/-- On a relative forest the relative boundary is injective. -/
theorem IsForest.eq_of_relBd_eq {F : Finset E} (h : IsForest ends O F) {a b : E → F2}
    (ha : a ∈ supp F) (hb : b ∈ supp F) (hab : relBd ends O a = relBd ends O b) : a = b := by
  have := h (a - b) (Submodule.sub_mem _ ha hb) (by rw [map_sub, hab, sub_self])
  exact sub_eq_zero.1 this

/-- **Existence and uniqueness** (proof of Theorems 1 and 2 of Delfosse–Zémor): for a spanning
relative forest `F` of `ε` and an error `z` supported in `ε`, exactly one vector supported in
`F` has the syndrome of `z`. -/
theorem existsUnique_of_spans {ε F : Finset E} (hF : IsForest ends O F) (hs : Spans ends O ε F)
    {z : E → F2} (hz : z ∈ supp ε) :
    ∃! a, a ∈ supp F ∧ relBd ends O a = relBd ends O z := by
  obtain ⟨a, ha, h⟩ := hs.2 z hz
  exact ⟨a, ⟨ha, h⟩, fun b ⟨hb, hb'⟩ => hF.eq_of_relBd_eq hb ha (hb'.trans h.symm)⟩

/-- **A maximal relative forest spans.** If `F ⊆ ε` is a relative forest and no edge of `ε`
can be added to it without closing a relative cycle, every syndrome of an error supported in `ε`
is the syndrome of a vector supported in `F`. -/
theorem spans_of_maximal [DecidableEq E] {ε F : Finset E} (hF : IsForest ends O F)
    (hFε : F ⊆ ε) (hmax : ∀ x ∈ ε, x ∉ F → ¬ IsForest ends O (insert x F)) :
    Spans ends O ε F := by
  refine ⟨hFε, ?_⟩
  -- every edge of `ε` has its syndrome realised in `F`
  have key : ∀ x ∈ ε, ∃ a ∈ supp F, relBd ends O a = relBd ends O (Pi.single x 1) := by
    intro x hx
    by_cases hxF : x ∈ F
    · exact ⟨_, single_mem_supp hxF 1, rfl⟩
    · have hnot : ¬ IsForest ends O (insert x F) := hmax x hx hxF
      simp only [IsForest, not_forall] at hnot
      obtain ⟨w, hw, hw0, hwne⟩ := hnot
      have hwx : w x ≠ 0 := by
        intro hwx
        refine hwne (hF w (fun e he => ?_) hw0)
        by_cases hex : e = x
        · exact hex ▸ hwx
        · exact hw e (by simp [hex, he])
      have hwx1 : w x = 1 := F2.eq_one_of_ne_zero hwx
      refine ⟨w + Pi.single x 1, fun e he => ?_, ?_⟩
      · by_cases hex : e = x
        · subst hex; simp [hwx1, F2.add_self]
        · simp [hex, hw e (by simp [hex, he])]
      · rw [map_add, hw0, zero_add]
  intro z hz
  have hz' : z = ∑ x ∈ ε, z x • Pi.single x (1 : F2) := by
    funext e
    by_cases he : e ∈ ε
    · rw [Finset.sum_apply, Finset.sum_eq_single e]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd he h
    · rw [hz e he, Finset.sum_apply]
      refine (Finset.sum_eq_zero fun b hb => ?_).symm
      have : e ≠ b := fun h => he (h ▸ hb)
      simp [this]
  choose! a ha hra using key
  refine ⟨∑ x ∈ ε, z x • a x, Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (ha x hx),
    ?_⟩
  conv_rhs => rw [hz']
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun x hx => by rw [hra x hx]

/-- **A spanning relative forest exists** for every erasure: a relative forest inside `ε` of
largest cardinality. Every edge `x` of `ε` outside it closes a relative cycle with it, so the
syndrome of `x` is that of a vector in the forest (`spans_of_maximal`).

Algorithms 1 and 2 of Delfosse–Zémor build such a forest by growing trees (from the open
vertices first, in Algorithm 2); their correctness proofs use only that the forest is maximal.
A greedy construction is `Peeling.greedyForest` (`FTQCLean/Binary/SpanningForest.lean`). -/
theorem exists_spans (ε : Finset E) :
    ∃ F, IsForest ends O F ∧ Spans ends O ε F := by
  classical
  have hne : (ε.powerset.filter (IsForest ends O)).Nonempty :=
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset ε, fun z hz _ => by
      rw [supp_empty] at hz; exact (Submodule.mem_bot _).1 hz⟩⟩
  obtain ⟨F, hFmem, hFmax⟩ := exists_max_image _ Finset.card hne
  obtain ⟨hFε, hF⟩ := mem_filter.1 hFmem
  rw [mem_powerset] at hFε
  refine ⟨F, hF, spans_of_maximal hF hFε fun x hx hxF h => ?_⟩
  have := hFmax (insert x F) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hx hFε), h⟩)
  rw [card_insert_of_notMem hxF] at this
  omega

end Forest

/-! ### Leaves: Lemma 2 -/

section Leaf

variable [Fintype E]

/-- `e` is a **leaf** of `F` with **pendant vertex** `u`: `e ∈ F` joins `u` to a different
vertex, `u` is not open, and no other edge of `F` meets `u`. -/
structure IsLeaf (F : Finset E) (e : E) (u : V) : Prop where
  mem : e ∈ F
  notOpen : ¬ O u
  isEnd : (ends e).1 = u ∨ (ends e).2 = u
  ne : (ends e).1 ≠ (ends e).2
  only : ∀ f ∈ F, f ≠ e → (ends f).1 ≠ u ∧ (ends f).2 ≠ u

variable {ends O}

theorem mark_eq_one {a b u : V} (hab : a ≠ b) (hu : a = u ∨ b = u) :
    EndpointPairing.mark a b u = 1 := by
  rcases hu with rfl | rfl
  · simp [EndpointPairing.mark, Ne.symm hab]
  · simp [EndpointPairing.mark, hab]

theorem mark_eq_zero {a b u : V} (ha : a ≠ u) (hb : b ≠ u) :
    EndpointPairing.mark a b u = 0 := by
  simp [EndpointPairing.mark, Ne.symm ha, Ne.symm hb]

/-- **Lemma 2 of Delfosse–Zémor (the leaf alternative).** If `e` is a leaf of `F` with pendant
vertex `u`, the syndrome at `u` of any `A` supported in `F` is the coefficient of `e` in `A`. -/
theorem relBd_eq_of_isLeaf {F : Finset E} {e : E} {u : V} (h : IsLeaf ends O F e u)
    {a : E → F2} (ha : a ∈ supp F) : relBd ends O a u = a e := by
  simp only [relBd_apply, h.notOpen, ↓reduceIte]
  rw [Finset.sum_eq_single e]
  · rw [mark_eq_one h.ne h.isEnd, mul_one]
  · intro f _ hfe
    by_cases hfF : f ∈ F
    · obtain ⟨h1, h2⟩ := h.only f hfF hfe
      rw [mark_eq_zero h1 h2, mul_zero]
    · rw [ha f hfF, zero_mul]
  · intro h'; exact absurd (Finset.mem_univ e) h'

end Leaf

/-! ### The peeling loop -/

section Loop

variable [Fintype E] [DecidableEq E]

/-- The state of the peeling loop: the remaining forest, the remaining syndrome and the
correction built so far. -/
abbrev State (V E : Type*) := Finset E × (V → F2) × (E → F2)

/-- **One step of the peeling loop** (step 3 of Algorithms 1 and 2 of Delfosse–Zémor): remove a
leaf `e` with pendant vertex `u`. If `σ u = 1` add `e` to the correction and replace `σ` by
`σ + ∂{e}`, which removes `u` and flips the other end of `e` (rule R1); if `σ u = 0` do nothing
(rule R2). -/
inductive Step : State V E → State V E → Prop
  | peel {F : Finset E} {σ : V → F2} {A : E → F2} {e : E} {u : V} (h : IsLeaf ends O F e u) :
      Step (F, σ, A)
        (F.erase e, σ + σ u • relBd ends O (Pi.single e 1), A + σ u • Pi.single e 1)

/-- A run of the peeling loop: finitely many steps, in any order of the leaves. -/
abbrev Run : State V E → State V E → Prop := Relation.ReflTransGen (Step ends O)

variable {ends O}

/-- The invariant of the loop: if the syndrome is realised by `B` in the forest, after any run
it is realised by some `B'` in the remaining forest, with `A' + B' = A + B`. -/
theorem Run.invariant {s t : State V E} (hrun : Run ends O s t) {B : E → F2}
    (hB : B ∈ supp s.1) (hσ : relBd ends O B = s.2.1) :
    ∃ B' ∈ supp t.1, relBd ends O B' = t.2.1 ∧ t.2.2 + B' = s.2.2 + B := by
  induction hrun with
  | refl => exact ⟨B, hB, hσ, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨B', hB', hσ', hsum⟩ := ih
    cases hstep with
    | @peel F σ A e u hleaf =>
      have hBe : B' e = σ u := by
        rw [← relBd_eq_of_isLeaf hleaf hB']; exact congrFun hσ' u
      refine ⟨B' + σ u • Pi.single e 1, fun f hf => ?_, ?_, ?_⟩
      · by_cases hfe : f = e
        · subst hfe; simp [hBe, F2.add_self]
        · exact by simp [hfe, hB' f (fun h => hf (mem_erase.2 ⟨hfe, h⟩))]
      · simp [map_add, hσ']
      · rw [← hsum]
        have h2 : (σ u • Pi.single e 1 : E → F2) + σ u • Pi.single e 1 = 0 :=
          F2.vec_add_self _
        calc A + σ u • Pi.single e 1 + (B' + σ u • Pi.single e 1)
            = A + B' + ((σ u • Pi.single e 1 : E → F2) + σ u • Pi.single e 1) := by abel
          _ = A + B' := by rw [h2, add_zero]

/-- **Correctness of the peeling loop.** A complete run (one that empties the forest) from the
syndrome of a vector `B` supported in `F` ends with the empty syndrome and returns a correction
supported in `F` with the syndrome of `B`. -/
theorem Run.correct {F : Finset E} {σ σ' : V → F2} {A : E → F2}
    (hrun : Run ends O (F, σ, 0) (∅, σ', A)) {B : E → F2} (hB : B ∈ supp F)
    (hσ : relBd ends O B = σ) :
    σ' = 0 ∧ A ∈ supp F ∧ relBd ends O A = σ := by
  obtain ⟨B', hB', hσ', hsum⟩ := hrun.invariant hB hσ
  rw [supp_empty, Submodule.mem_bot] at hB'
  subst hB'
  simp only [add_zero, zero_add] at hsum
  subst hsum
  exact ⟨by simpa using hσ'.symm, hB, hσ⟩

/-- **The result of peeling a relative forest does not depend on the order of the leaves**: it
is the unique vector supported in the forest with the given syndrome. -/
theorem Run.eq_of_isForest {F : Finset E} {σ σ' : V → F2} {A B : E → F2}
    (hF : IsForest ends O F) (hrun : Run ends O (F, σ, 0) (∅, σ', A)) (hB : B ∈ supp F)
    (hσ : relBd ends O B = σ) : A = B := by
  obtain ⟨-, hA, hAσ⟩ := hrun.correct hB hσ
  exact hF.eq_of_relBd_eq hA hB (hAσ.trans hσ.symm)

end Loop

/-! ### Progress: a nonempty relative forest has a leaf outside `O` -/

section Progress

/-- The degree of `u` in `F`, a loop edge counted twice. -/
def deg (F : Finset E) (u : V) : ℕ :=
  ∑ g ∈ F, ((if (ends g).1 = u then 1 else 0) + (if (ends g).2 = u then 1 else 0))

/-- The handshake lemma. -/
theorem sum_deg [Fintype V] (F : Finset E) : ∑ u, deg ends F u = 2 * F.card := by
  unfold deg
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib, mul_comm]

variable {ends O}

/-- A relative forest has no loop edge. -/
theorem IsForest.ne_of_mem [Fintype E] {F : Finset E} (hF : IsForest ends O F) {e : E}
    (he : e ∈ F) : (ends e).1 ≠ (ends e).2 := by
  classical
  intro h
  have h0 : relBd ends O (Pi.single e 1) = 0 := by
    funext v
    rw [relBd_apply]
    split_ifs
    · rfl
    · rw [Finset.sum_eq_single e]
      · simp [EndpointPairing.mark, h, F2.add_self]
      · intro b _ hb; simp [hb]
      · intro h'; exact absurd (Finset.mem_univ e) h'
  have := congrFun (hF _ (single_mem_supp he 1) h0) e
  simp at this

variable [Fintype E]

/-- **Progress** (the peeling loop stops only on the empty forest): a nonempty relative forest
has a leaf whose pendant vertex is not open.

The proof counts. If no vertex outside `O` is a pendant vertex, every vertex outside `O` met by
`F` has degree at least two. The syndrome map is injective on `F`, with values in the functions
on these vertices, and with values of even total weight if `F` meets no open vertex; the
handshake lemma then gives too many edges. -/
theorem exists_isLeaf [Finite V] {F : Finset E} (hF : IsForest ends O F) (hne : F.Nonempty) :
    ∃ e u, IsLeaf ends O F e u := by
  classical
  have := Fintype.ofFinite V
  by_contra hno
  push Not at hno
  -- the vertices outside `O` met by `F`
  set T : Finset V := univ.filter fun u => ¬ O u ∧ 0 < deg ends F u with hT
  -- every vertex of `T` has degree at least two
  have hdeg2 : ∀ u ∈ T, 2 ≤ deg ends F u := by
    intro u hu
    obtain ⟨hOu, hpos⟩ := (mem_filter.1 hu).2
    obtain ⟨e, heF, he⟩ : ∃ e ∈ F, (ends e).1 = u ∨ (ends e).2 = u := by
      by_contra hc
      push Not at hc
      refine absurd hpos (Nat.not_lt.2 (le_of_eq ?_))
      exact Finset.sum_eq_zero fun g hg => by simp [(hc g hg).1, (hc g hg).2]
    have hnl : ¬ ∀ f ∈ F, f ≠ e → (ends f).1 ≠ u ∧ (ends f).2 ≠ u := fun honly =>
      hno e u ⟨heF, hOu, he, hF.ne_of_mem heF, honly⟩
    push Not at hnl
    obtain ⟨f, hfF, hfe, hf⟩ := hnl
    have hf' : (ends f).1 = u ∨ (ends f).2 = u := by
      by_cases h1 : (ends f).1 = u
      · exact Or.inl h1
      · exact Or.inr (hf h1)
    have hsub : ({e, f} : Finset E) ⊆ F := by
      intro g hg; rcases mem_insert.1 hg with rfl | hg
      · exact heF
      · rw [mem_singleton.1 hg]; exact hfF
    have hle : ∑ g ∈ ({e, f} : Finset E),
        ((if (ends g).1 = u then 1 else 0) + (if (ends g).2 = u then 1 else 0)) ≤
        deg ends F u :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    have hone : ∀ g, ((ends g).1 = u ∨ (ends g).2 = u) →
        1 ≤ (if (ends g).1 = u then 1 else 0) + (if (ends g).2 = u then 1 else 0) := by
      intro g hg
      rcases hg with h | h <;> simp [h]
    rw [Finset.sum_pair (Ne.symm hfe)] at hle
    have := hone e he
    have := hone f hf'
    omega
  -- at a vertex of degree zero the unmasked boundary vanishes
  have hzero : ∀ z ∈ supp F, ∀ v, deg ends F v = 0 →
      ∑ g, z g * EndpointPairing.mark (ends g).1 (ends g).2 v = 0 := by
    intro z hz v hdeg0
    refine Finset.sum_eq_zero fun g _ => ?_
    by_cases hg : g ∈ F
    · have := (Finset.sum_eq_zero_iff.1 hdeg0) g hg
      have h1 : (ends g).1 ≠ v := fun h => by simp [h] at this
      have h2 : (ends g).2 ≠ v := fun h => by simp [h] at this
      rw [mark_eq_zero h1 h2, mul_zero]
    · rw [hz g hg, zero_mul]
  -- the syndrome of a vector in `F` vanishes off `T`
  have hoff : ∀ z ∈ supp F, ∀ v ∉ T, relBd ends O z v = 0 := by
    intro z hz v hv
    rw [relBd_apply]
    split_ifs with hOv
    · rfl
    · refine hzero z hz v ?_
      by_contra h0
      exact hv (mem_filter.2 ⟨mem_univ _, hOv, Nat.pos_of_ne_zero h0⟩)
  have hinj : Module.finrank F2 ((supp F).map (relBd ends O)) = F.card := by
    rw [← finrank_supp F, ← LinearMap.range_domRestrict]
    refine LinearMap.finrank_range_of_inj fun a b hab => Subtype.ext ?_
    exact hF.eq_of_relBd_eq a.property b.property hab
  have himg : (supp F).map (relBd ends O) ≤ supp T := by
    rintro _ ⟨z, hz, rfl⟩
    exact fun v hv => hoff z hz v hv
  have hle : F.card ≤ T.card := by
    rw [← hinj, ← finrank_supp T]
    exact Submodule.finrank_mono himg
  have hsumT : 2 * T.card ≤ ∑ u ∈ T, deg ends F u := by
    calc 2 * T.card = ∑ _u ∈ T, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum hdeg2
  have hdisj : Disjoint T (univ.filter O) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    exact (mem_filter.1 hu).2.1 (mem_filter.1 hu').2
  have hsplit : ∑ u ∈ T, deg ends F u + ∑ u ∈ univ.filter O, deg ends F u ≤ 2 * F.card := by
    rw [← sum_deg ends F, ← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  by_cases hopen : ∃ o, O o ∧ 0 < deg ends F o
  · obtain ⟨o, hOo, hpos⟩ := hopen
    have : deg ends F o ≤ ∑ u ∈ univ.filter O, deg ends F u :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ _, hOo⟩)
    omega
  · push Not at hopen
    obtain ⟨e, he⟩ := hne
    have hTne : (ends e).1 ∈ T := by
      have hpos : 0 < deg ends F (ends e).1 := by
        have : (if (ends e).1 = (ends e).1 then 1 else 0) + (if (ends e).2 = (ends e).1 then 1
            else 0) ≤ deg ends F (ends e).1 :=
          Finset.single_le_sum (f := fun g => (if (ends g).1 = (ends e).1 then 1 else 0) +
            (if (ends g).2 = (ends e).1 then 1 else 0)) (fun _ _ => Nat.zero_le _) he
        simp only [ite_true] at this
        omega
      refine mem_filter.2 ⟨mem_univ _, fun hO => ?_, hpos⟩
      exact absurd (hopen _ hO) (Nat.not_le.2 hpos)
    -- the total weight of a syndrome
    let φ : (V → F2) →ₗ[F2] F2 :=
      { toFun := fun f => ∑ v, f v
        map_add' := fun f g => by simp [Finset.sum_add_distrib]
        map_smul' := fun a f => by simp [Finset.mul_sum] }
    have hφ : ∀ z ∈ supp F, φ (relBd ends O z) = 0 := by
      intro z hz
      have hall : ∀ v, relBd ends O z v =
          ∑ g, z g * EndpointPairing.mark (ends g).1 (ends g).2 v := by
        intro v
        rw [relBd_apply]
        split_ifs with hOv
        · exact (hzero z hz v (Nat.le_zero.1 (hopen v hOv))).symm
        · rfl
      change ∑ v, relBd ends O z v = 0
      simp only [hall]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun g _ => ?_
      rw [← Finset.mul_sum]
      simp [EndpointPairing.mark, Finset.sum_add_distrib, F2.add_self]
    have himg' : (supp F).map (relBd ends O) ≤ supp T ⊓ LinearMap.ker φ := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨fun v hv => hoff z hz v hv, hφ z hz⟩
    have hlt : supp T ⊓ LinearMap.ker φ < supp T := by
      refine lt_of_le_of_ne inf_le_left fun h => ?_
      have hmem : (Pi.single (ends e).1 1 : V → F2) ∈ supp T := single_mem_supp hTne 1
      rw [← h] at hmem
      have := hmem.2
      simp [φ] at this
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have := Submodule.finrank_mono himg'
    rw [finrank_supp] at *
    omega

variable [DecidableEq E]

/-- **The peeling loop terminates**: from any syndrome and any partial correction, a run of the
loop empties a relative forest. -/
theorem exists_run [Finite V] {F : Finset E} (hF : IsForest ends O F) (σ : V → F2)
    (A : E → F2) : ∃ σ' A', Run ends O (F, σ, A) (∅, σ', A') := by
  induction h : F.card generalizing F σ A with
  | zero =>
    rw [Finset.card_eq_zero] at h
    subst h
    exact ⟨σ, A, Relation.ReflTransGen.refl⟩
  | succ n ih =>
    have hne : F.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨e, u, hleaf⟩ := exists_isLeaf hF hne
    obtain ⟨σ', A', hrun⟩ := ih (hF.mono (Finset.erase_subset e F))
      (σ + σ u • relBd ends O (Pi.single e 1)) (A + σ u • Pi.single e 1)
      (by rw [Finset.card_erase_of_mem hleaf.mem, h]; rfl)
    exact ⟨σ', A', Relation.ReflTransGen.head (Step.peel hleaf) hrun⟩

/-- **Theorems 1 and 2 of Delfosse–Zémor, correctness part.** Let `F` be a spanning relative
forest of the erasure `ε` and `z` an error supported in `ε`. The peeling loop started from the
syndrome of `z` has a complete run, and every complete run ends with the empty syndrome and
returns a correction supported in `ε` with the syndrome of `z`; this correction does not depend
on the order in which leaves are peeled. -/
theorem peeling_decoder [Finite V] {ε F : Finset E} (hF : IsForest ends O F)
    (hs : Spans ends O ε F) {z : E → F2} (hz : z ∈ supp ε) :
    (∃ σ' A, Run ends O (F, relBd ends O z, 0) (∅, σ', A)) ∧
    (∀ σ' A, Run ends O (F, relBd ends O z, 0) (∅, σ', A) →
      σ' = 0 ∧ A ∈ supp ε ∧ relBd ends O A = relBd ends O z) ∧
    (∀ σ₁ σ₂ A₁ A₂, Run ends O (F, relBd ends O z, 0) (∅, σ₁, A₁) →
      Run ends O (F, relBd ends O z, 0) (∅, σ₂, A₂) → A₁ = A₂) := by
  obtain ⟨B, ⟨hB, hBσ⟩, -⟩ := existsUnique_of_spans hF hs hz
  refine ⟨exists_run hF _ _, fun σ' A hrun => ?_, fun σ₁ σ₂ A₁ A₂ h₁ h₂ => ?_⟩
  · obtain ⟨h0, hA, hAσ⟩ := hrun.correct hB hBσ
    exact ⟨h0, supp_mono hs.1 hA, hAσ⟩
  · rw [h₁.eq_of_isForest hF hB hBσ, h₂.eq_of_isForest hF hB hBσ]

end Progress

end Peeling
