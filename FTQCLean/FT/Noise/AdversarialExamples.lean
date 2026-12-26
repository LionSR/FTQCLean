/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.FT.Assumptions.NoiseModels
import FTQCLean.FT.Noise.EventProb
import FTQCLean.FT.ExRec.BadRectangles
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# What adversarial stochastic noise includes, and what it does not

An adversarial (local) stochastic error model with rate `p` bounds the probability that all
locations of a set `S` fail by `p ^ |S|` (`IsLocalStochastic`). This file treats the examples
which Gottesman uses to delimit this class.

Included, although not independent:

* noise whose error type is fixed by a common register, for example `X` errors at all faulty
  locations or `Z` errors at all of them;
* pairs of neighbours that fail together: with probability `p` for each pair and at most `D`
  neighbours, the rate `√(D p)` is sufficient, while a rate below `√p` is not;
* the noise of a level-1 simulation, in which the failures of adjacent extended rectangles are
  anti-correlated.

Not included with a small rate:

* an error on all qubits at once, however unlikely it is;
* a systematic unitary error, for which only the rate `1` is possible.

## Main definitions

* `AdversarialExamples.registerWeight`: independent fault locations with a common random register.
* `AdversarialExamples.edgeSupport`: the pair of locations of an edge of a graph.
* `AdversarialExamples.globalError δ`: all locations fail with probability `δ`.

## Main statements

* `AdversarialExamples.sum_joint_type`, `AdversarialExamples.lt_joint_type`: the error types at
  two locations are positively correlated.
* `AdversarialExamples.allXOrAllZ_not_independent`: `X` errors everywhere or `Z` errors
  everywhere.
* `AdversarialExamples.isLocalStochastic_edges`, `AdversarialExamples.le_sum_edge`,
  `AdversarialExamples.sum_edge_le`, `AdversarialExamples.rate_sq_ge_of_edges`: pairs of
  neighbours.
* `AdversarialExamples.eventProb_and_eq_mul`: events of disjoint sets of locations are
  independent under independent noise.
* `AdversarialExamples.eventProb_bad_and_bad_eq`,
  `StripExRec.eventProb_mem_badBy_succ_le`: adjacent extended rectangles are both bad with at
  most the product of the probabilities.
* `AdversarialExamples.exists_card_not_isLocalStochastic_globalError`.
* `AdversarialExamples.exists_eq_smul_of_conj_eq_mixture`: a unitary error is stochastic only
  with probability one.
* `AdversarialExamples.isLocalStochastic_one`: every noise model has the rate `1`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 14.1.2 and 14.6.3, pp. 246-247 and 268; Section 15.8.5, p. 318.
-/

open Finset Matrix

namespace AdversarialExamples

/-! ### Error types fixed by a common register -/

section Register

variable {Loc S T : Type*} [Fintype Loc] [DecidableEq Loc] [Fintype S] [DecidableEq T]

/-- Independent faults with rates `p`, together with a register whose value `s` has probability
`π s`. The type of the error at every faulty location is a function of `s`. -/
def registerWeight (π : S → ℝ) (p : Loc → ℝ) (x : S × Finset Loc) : ℝ := π x.1 * faultWeight p x.2

/-- The faulty locations have the independent distribution, whatever the register does: the noise
is adversarial stochastic with rates `p`. -/
theorem sum_registerWeight {π : S → ℝ} (hπ : ∑ s, π s = 1) (p : Loc → ℝ) (Φ : Finset Loc) :
    ∑ s, registerWeight π p (s, Φ) = faultWeight p Φ := by
  simp only [registerWeight]
  rw [← sum_mul, hπ, one_mul]

/-- The probability that all locations of `A` are faulty with an error of type `a`. -/
theorem sum_type (π : S → ℝ) (p : Loc → ℝ) (f : S → T) (a : T) (A : Finset Loc) :
    ∑ x : S × Finset Loc with f x.1 = a ∧ A ⊆ x.2, registerWeight π p x =
      (∑ s with f s = a, π s) * ∏ l ∈ A, p l := by
  rw [← sum_faultWeight_superset p A, sum_mul_sum, ← sum_product']
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp

/-- **Joint distribution of the error types at two locations**: both locations are faulty with
errors of types `a` and `b` with the probability that the register fixes the type `a`, times
`p i * p j`, if `a = b`; and with probability zero if `a ≠ b`. -/
theorem sum_joint_type (π : S → ℝ) (p : Loc → ℝ) (f : S → T) (a b : T) {i j : Loc}
    (hij : i ≠ j) :
    ∑ x : S × Finset Loc with (f x.1 = a ∧ i ∈ x.2) ∧ f x.1 = b ∧ j ∈ x.2, registerWeight π p x =
      if a = b then (∑ s with f s = a, π s) * (p i * p j) else 0 := by
  split_ifs with h
  · subst h
    rw [← prod_pair hij, ← sum_type π p f a {i, j}]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp only [mem_filter, mem_univ, true_and, insert_subset_iff, singleton_subset_iff]
    tauto
  · refine sum_eq_zero fun x hx ↦ absurd ?_ h
    obtain ⟨-, ⟨h1, -⟩, h2, -⟩ := mem_filter.1 hx
    rw [← h1, ← h2]

/-- **The error types at different locations are correlated** (Gottesman, Section 14.6.3,
p. 268: the type of the error on adjacent bad rectangles depends on the same syndrome register;
Section 14.1.2, p. 246): if the register does not determine whether the type is `a`, errors of
type `a` occur at both locations with more than the product of the probabilities. The errors are
therefore not independent. -/
theorem lt_joint_type (π : S → ℝ) (p : Loc → ℝ) (f : S → T) (a : T) {i j : Loc} (hij : i ≠ j)
    (hi : 0 < p i) (hj : 0 < p j) (h0 : 0 < ∑ s with f s = a, π s)
    (h1 : ∑ s with f s = a, π s < 1) :
    (∑ x : S × Finset Loc with f x.1 = a ∧ i ∈ x.2, registerWeight π p x) *
        ∑ x : S × Finset Loc with f x.1 = a ∧ j ∈ x.2, registerWeight π p x <
      ∑ x : S × Finset Loc with (f x.1 = a ∧ i ∈ x.2) ∧ f x.1 = a ∧ j ∈ x.2,
        registerWeight π p x := by
  have hs : ∀ k : Loc, ∑ x : S × Finset Loc with f x.1 = a ∧ k ∈ x.2, registerWeight π p x =
      (∑ s with f s = a, π s) * p k := by
    intro k
    rw [← prod_singleton p k, ← sum_type π p f a {k}]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp
  rw [sum_joint_type π p f a a hij, hs, hs]
  simp only [↓reduceIte]
  have hpq : 0 < p i * p j := mul_pos hi hj
  have := mul_lt_mul_of_pos_left h1 (mul_pos h0 hpq)
  linarith

/-- **All errors are `X` or all errors are `Z`** (Gottesman, Section 14.1.2, p. 246): every
location fails independently with probability `p`, and a fair coin (`0` for `X`, `1` for `Z`)
decides the common type of all errors. The noise is adversarial stochastic with rate `p`
(`sum_registerWeight`, `isLocalStochastic_faultWeight`). It is not independent: an `X` error at
`i` and a `Z` error at `j` each have probability `p / 2`, but never occur together. -/
theorem allXOrAllZ_not_independent {p : ℝ} (hp : 0 < p) {i j : Loc} (hij : i ≠ j) :
    ∑ x : F2 × Finset Loc with (x.1 = 0 ∧ i ∈ x.2) ∧ x.1 = 1 ∧ j ∈ x.2,
        registerWeight (fun _ ↦ 1 / 2) (fun _ ↦ p) x = 0 ∧
      0 < (∑ x : F2 × Finset Loc with x.1 = 0 ∧ i ∈ x.2,
          registerWeight (fun _ ↦ 1 / 2) (fun _ ↦ p) x) *
        ∑ x : F2 × Finset Loc with x.1 = 1 ∧ j ∈ x.2,
          registerWeight (fun _ ↦ 1 / 2) (fun _ ↦ p) x := by
  have hs : ∀ (a : F2) (k : Loc), ∑ x : F2 × Finset Loc with x.1 = a ∧ k ∈ x.2,
      registerWeight (fun _ ↦ 1 / 2) (fun _ ↦ p) x = 1 / 2 * p := by
    intro a k
    have h := sum_type (fun _ : F2 ↦ (1 / 2 : ℝ)) (fun _ : Loc ↦ p) id a {k}
    have h2 : ∑ s : F2 with id s = a, (1 / 2 : ℝ) = 1 / 2 := by
      rw [sum_filter, show (Finset.univ : Finset F2) = {0, 1} by decide,
        Finset.sum_pair (by decide)]
      rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp
    rw [prod_singleton, h2] at h
    simpa only [id_eq, singleton_subset_iff] using h
  constructor
  · have h := sum_joint_type (fun _ : F2 ↦ (1 / 2 : ℝ)) (fun _ : Loc ↦ p) id 0 1 hij
    simpa only [id_eq, zero_ne_one, ↓reduceIte] using h
  · rw [hs, hs]
    positivity

end Register

/-! ### Pairs of neighbours -/

section Edges

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc] (G : SimpleGraph Loc) [DecidableRel G.Adj]

/-- The two locations of an edge. -/
def edgeSupport (e : G.edgeSet) : Finset Loc := {l | l ∈ (e : Sym2 Loc)}

omit [DecidableRel G.Adj] in
theorem mem_edgeSupport {e : G.edgeSet} {l : Loc} :
    l ∈ edgeSupport G e ↔ l ∈ (e : Sym2 Loc) := by
  simp [edgeSupport]

omit [DecidableRel G.Adj] in
theorem card_edgeSupport_le (e : G.edgeSet) : #(edgeSupport G e) ≤ 2 := by
  obtain ⟨e, he⟩ := e
  induction e with
  | mk a b =>
    refine (card_le_card (t := {a, b}) fun l hl ↦ ?_).trans card_le_two
    simpa using (mem_edgeSupport G).1 hl

theorem card_edges_at (l : Loc) : #{e : G.edgeSet | l ∈ edgeSupport G e} = G.degree l := by
  rw [← G.card_incidenceFinset_eq_degree]
  refine card_bij (fun e _ ↦ (e : Sym2 Loc)) (fun e he ↦ ?_) (fun e _ e' _ h ↦ Subtype.ext h)
    fun e he ↦ ?_
  · rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨e.property, (mem_edgeSupport G).1 (mem_filter.1 he).2⟩
  · rw [SimpleGraph.mem_incidenceFinset] at he
    exact ⟨⟨e, he.1⟩, mem_filter.2 ⟨mem_univ _, (mem_edgeSupport G).2 he.2⟩, rfl⟩

variable {G} {D : ℕ} {p : ℝ}

theorem sum_edges_at_le (hD : ∀ l, G.degree l ≤ D) (hp : 0 ≤ p) (l : Loc) :
    ∑ e : G.edgeSet with l ∈ edgeSupport G e, p ≤ D * p := by
  rw [sum_const, card_edges_at, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD l) hp

/-- **Correlated failures of neighbouring locations form an adversarial stochastic model**
(Gottesman, Section 14.1.2, pp. 246-247): if each of the pairs of neighbours of a graph of degree
at most `D`, for example of a grid, fails with probability `p`, and different pairs fail
independently, the fault paths are local stochastic with every rate `r ≤ 1` such that
`D p ≤ r ^ 2`.

The book takes the rate to be about `√(2 p)`; the union bound proves `√(D p)`, and the number of
ways to cover a set of locations by pairs enters the constant. The dependence on `p` is as
stated in the book, and `rate_sq_ge_of_edges` shows that `√p` is needed. -/
theorem isLocalStochastic_edges (hD : ∀ l, G.degree l ≤ D) (hp : 0 ≤ p) (hp1 : p ≤ 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr : D * p ≤ r ^ 2) :
    IsLocalStochastic (eventPathWeight (edgeSupport G) (faultWeight fun _ ↦ p)) fun _ ↦ r :=
  (isLocalStochastic_faultWeight (fun _ ↦ hp) fun _ ↦ hp1).pathWeight (edgeSupport G) two_pos
    (card_edgeSupport_le G) (by positivity) (sum_edges_at_le hD hp) hr0 hr1 hr

/-- **A given location fails with probability at most `D p`** (Gottesman, Section 14.1.2,
p. 246). The exact probability is `1 - (1 - p) ^ deg l` (`sum_mem_eventFaultPath_faultWeight`). -/
theorem sum_mem_edges_le (hD : ∀ l, G.degree l ≤ D) (hp : 0 ≤ p) (hp1 : p ≤ 1) (l : Loc) :
    ∑ ω with l ∈ eventFaultPath (edgeSupport G) ω, faultWeight (fun _ : G.edgeSet ↦ p) ω ≤
      D * p := by
  have h := (isLocalStochastic_faultWeight (Loc := G.edgeSet) (fun _ ↦ hp)
    fun _ ↦ hp1).sum_superset_eventFaultPath_le (edgeSupport G) (card_edgeSupport_le G)
      (by positivity) (sum_edges_at_le hD hp) {l} (j := 1) (by simp)
  simpa only [singleton_subset_iff, pow_one] using h

/-- **A set of `2 k` locations fails with probability at most `(D p) ^ k`** (Gottesman,
Section 14.1.2, p. 246). -/
theorem sum_superset_edges_le (hD : ∀ l, G.degree l ≤ D) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Finset Loc} {k : ℕ} (hS : #S = 2 * k) :
    ∑ ω with S ⊆ eventFaultPath (edgeSupport G) ω, faultWeight (fun _ : G.edgeSet ↦ p) ω ≤
      (D * p) ^ k :=
  (isLocalStochastic_faultWeight (Loc := G.edgeSet) (fun _ ↦ hp)
    fun _ ↦ hp1).sum_superset_eventFaultPath_le (edgeSupport G) (card_edgeSupport_le G)
      (by positivity) (sum_edges_at_le hD hp) S (by omega)

/-- A property of the set of independent events that follows from the event `e` has at least the
probability of `e`. -/
theorem le_sum_filter_of_event {Ev : Type*} [Fintype Ev] [DecidableEq Ev] {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (e : Ev) {P : Finset Ev → Prop} [DecidablePred P]
    (hP : ∀ ω, e ∈ ω → P ω) : p ≤ ∑ ω with P ω, faultWeight (fun _ : Ev ↦ p) ω := by
  have h := sum_faultWeight_superset (fun _ : Ev ↦ p) {e}
  rw [prod_singleton] at h
  have hw : ∀ ω, 0 ≤ faultWeight (fun _ : Ev ↦ p) ω :=
    faultWeight_nonneg (fun _ ↦ hp) fun _ ↦ hp1
  have hsub : (univ.filter fun ω : Finset Ev ↦ {e} ⊆ ω) ⊆ univ.filter P := fun ω hω ↦
    mem_filter.2 ⟨mem_univ _, hP ω (singleton_subset_iff.1 (mem_filter.1 hω).2)⟩
  exact h.symm.le.trans (sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦ hw ω)

/-- **Two neighbours fail together with probability at least `p`**, not of order `p ^ 2`
(Gottesman, Section 14.1.2, p. 246). -/
theorem le_sum_edge (hp : 0 ≤ p) (hp1 : p ≤ 1) {a b : Loc} (hab : G.Adj a b) :
    p ≤ ∑ ω with {a, b} ⊆ eventFaultPath (edgeSupport G) ω,
      faultWeight (fun _ : G.edgeSet ↦ p) ω := by
  have he : s(a, b) ∈ G.edgeSet := hab
  have hsub : ∀ ω : Finset G.edgeSet, (⟨s(a, b), he⟩ : G.edgeSet) ∈ ω →
      {a, b} ⊆ eventFaultPath (edgeSupport G) ω := by
    intro ω hω l hl
    refine mem_eventFaultPath.2 ⟨_, hω, (mem_edgeSupport G).2 (Sym2.mem_iff.2 ?_)⟩
    simpa only [mem_insert, mem_singleton] using hl
  exact le_sum_filter_of_event hp hp1 _ hsub

/-- If a property of the set of independent events forces the event `e` or two different events, one
of `A` and one of `B`, its probability is at most `p + (|A| p) (|B| p)`. -/
theorem sum_filter_le_of_event_or_pair {Ev : Type*} [Fintype Ev] [DecidableEq Ev] {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (e : Ev) (A B : Finset Ev) {P : Finset Ev → Prop}
    [DecidablePred P]
    (hP : ∀ ω, P ω → e ∈ ω ∨ ∃ f ∈ A, ∃ g ∈ B, f ≠ g ∧ f ∈ ω ∧ g ∈ ω) :
    ∑ ω with P ω, faultWeight (fun _ : Ev ↦ p) ω ≤ p + (#A * p) * (#B * p) := by
  have hw : ∀ ω, 0 ≤ faultWeight (fun _ : Ev ↦ p) ω :=
    faultWeight_nonneg (fun _ ↦ hp) fun _ ↦ hp1
  calc ∑ ω with P ω, faultWeight (fun _ : Ev ↦ p) ω
      ≤ ∑ ω with {e} ⊆ ω, faultWeight (fun _ : Ev ↦ p) ω +
        ∑ x ∈ A ×ˢ B with x.1 ≠ x.2, ∑ ω with {x.1, x.2} ⊆ ω,
          faultWeight (fun _ : Ev ↦ p) ω := by
        have hsub : (univ.filter P) ⊆ (univ.filter fun ω : Finset Ev ↦ {e} ⊆ ω) ∪
            ((A ×ˢ B).filter fun x ↦ x.1 ≠ x.2).biUnion
              fun x ↦ univ.filter fun ω : Finset Ev ↦ {x.1, x.2} ⊆ ω := by
          intro ω hω
          rcases hP ω (mem_filter.1 hω).2 with h | ⟨f, hf, g, hg, hfg, hfω, hgω⟩
          · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, singleton_subset_iff.2 h⟩)
          · refine mem_union_right _ (mem_biUnion.2 ⟨(f, g), ?_, ?_⟩)
            · exact mem_filter.2 ⟨mem_product.2 ⟨hf, hg⟩, hfg⟩
            · exact mem_filter.2 ⟨mem_univ _,
                insert_subset_iff.2 ⟨hfω, singleton_subset_iff.2 hgω⟩⟩
        refine (sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦ hw ω).trans ?_
        refine le_trans ?_ (add_le_add le_rfl (sum_biUnion_le_sum_of_nonneg _ _ _ hw))
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun ω _ ↦ hw ω)
    _ = p + ∑ x ∈ A ×ˢ B with x.1 ≠ x.2, p * p := by
        rw [sum_faultWeight_superset, prod_singleton]
        congr 1
        refine sum_congr rfl fun x hx ↦ ?_
        rw [sum_faultWeight_superset, prod_pair (mem_filter.1 hx).2]
    _ ≤ p + ∑ x ∈ A ×ˢ B, p * p := by
        refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
        exact fun _ _ _ ↦ mul_nonneg hp hp
    _ = p + (#A * p) * (#B * p) := by
        rw [sum_const, card_product, nsmul_eq_mul]
        push_cast
        ring

/-- **Two neighbours fail together with probability at most `p + (D p) ^ 2`** (Gottesman,
Section 14.1.2, p. 246). -/
theorem sum_edge_le (hD : ∀ l, G.degree l ≤ D) (hp : 0 ≤ p) (hp1 : p ≤ 1) {a b : Loc}
    (hab : G.Adj a b) :
    ∑ ω with {a, b} ⊆ eventFaultPath (edgeSupport G) ω, faultWeight (fun _ : G.edgeSet ↦ p) ω ≤
      p + (D * p) ^ 2 := by
  let e : G.edgeSet := ⟨s(a, b), hab⟩
  have hcard : ∀ l, #{f : G.edgeSet | l ∈ edgeSupport G f} ≤ D := fun l ↦ by
    rw [card_edges_at]
    exact hD l
  refine (sum_filter_le_of_event_or_pair hp hp1 e {f | a ∈ edgeSupport G f}
    {f | b ∈ edgeSupport G f} fun ω hω ↦ ?_).trans ?_
  · obtain ⟨f, hf, haf⟩ := mem_eventFaultPath.1 (hω (mem_insert_self a {b}))
    obtain ⟨g, hg, hbg⟩ := mem_eventFaultPath.1 (hω (mem_insert_of_mem (mem_singleton_self b)))
    by_cases hfg : f = g
    · subst hfg
      have : f = e := Subtype.ext <| (Sym2.mem_and_mem_iff hab.ne).1
        ⟨(mem_edgeSupport G).1 haf, (mem_edgeSupport G).1 hbg⟩
      exact Or.inl (this ▸ hf)
    · exact Or.inr ⟨f, mem_filter.2 ⟨mem_univ _, haf⟩, g, mem_filter.2 ⟨mem_univ _, hbg⟩, hfg,
        hf, hg⟩
  · refine add_le_add le_rfl ?_
    rw [pow_two]
    gcongr
    · exact hcard a
    · exact hcard b

/-- **The rate must be larger than the failure probability of a single location** (Gottesman,
Section 14.1.2, p. 246): if the graph has an edge, every rate `r` for which the model is local
stochastic satisfies `p ≤ r ^ 2`, whereas a single location fails with probability at most
`D p`. -/
theorem rate_sq_ge_of_edges (hp : 0 ≤ p) (hp1 : p ≤ 1) {a b : Loc} (hab : G.Adj a b) {r : ℝ}
    (h : IsLocalStochastic (eventPathWeight (edgeSupport G) (faultWeight fun _ ↦ p)) fun _ ↦ r) :
    p ≤ r ^ 2 := by
  have h2 := h.sum_superset_le {a, b}
  rw [sum_superset_eventPathWeight, prod_pair hab.ne, ← pow_two] at h2
  exact (le_sum_edge hp hp1 hab).trans h2

end Edges

/-! ### Adjacent extended rectangles -/

section Independence

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc]

omit [DecidableEq Loc] in
theorem eventProb_eq_sum_ite (w : Finset Loc → ℝ) (R : Finset Loc → Prop) [DecidablePred R] :
    eventProb w R = ∑ Φ, if R Φ then w Φ else 0 := by
  rw [← sum_filter_eq_eventProb, sum_filter]

/-- Under independent faults, functions of the faults inside `A` and outside `A` are
independent. -/
theorem sum_mul_faultWeight_split (p : Loc → ℝ) (A : Finset Loc) (g h : Finset Loc → ℝ) :
    ∑ Φ, g (Φ ∩ A) * h (Φ ∩ Aᶜ) * faultWeight p Φ =
      (∑ U ∈ A.powerset, g U * ((∏ l ∈ U, p l) * ∏ l ∈ A \ U, (1 - p l))) *
        ∑ V ∈ Aᶜ.powerset, h V * ((∏ l ∈ V, p l) * ∏ l ∈ Aᶜ \ V, (1 - p l)) := by
  rw [sum_mul_sum, ← sum_product']
  refine sum_nbij' (fun Φ ↦ (Φ ∩ A, Φ ∩ Aᶜ)) (fun x ↦ x.1 ∪ x.2) ?_ ?_ ?_ ?_ ?_
  · intro Φ _
    exact mem_product.2 ⟨mem_powerset.2 inter_subset_right, mem_powerset.2 inter_subset_right⟩
  · exact fun _ _ ↦ mem_univ _
  · intro Φ _
    exact (inter_union_distrib_left Φ A Aᶜ).symm.trans (by rw [union_compl, inter_univ])
  · rintro ⟨U, V⟩ hx
    have hU := mem_powerset.1 (mem_product.1 hx).1
    have hV := mem_powerset.1 (mem_product.1 hx).2
    have hVA : Disjoint V A := disjoint_of_subset_left hV disjoint_compl_left
    have hUA : Disjoint U Aᶜ := disjoint_of_subset_left hU disjoint_compl_right
    refine Prod.ext ?_ ?_
    · simp only [union_inter_distrib_right, inter_eq_left.2 hU, disjoint_iff_inter_eq_empty.1 hVA,
        union_empty]
    · simp only [union_inter_distrib_right, inter_eq_left.2 hV, disjoint_iff_inter_eq_empty.1 hUA,
        empty_union]
  · intro Φ _
    have h1 : ∏ l ∈ Φ, p l = (∏ l ∈ Φ ∩ A, p l) * ∏ l ∈ Φ ∩ Aᶜ, p l := by
      rw [← prod_union (disjoint_of_subset_left inter_subset_right
        (disjoint_of_subset_right inter_subset_right disjoint_compl_right)),
        ← inter_union_distrib_left, union_compl, inter_univ]
    have h2 : ∏ l ∈ Φᶜ, (1 - p l) =
        (∏ l ∈ A \ (Φ ∩ A), (1 - p l)) * ∏ l ∈ Aᶜ \ (Φ ∩ Aᶜ), (1 - p l) := by
      rw [← prod_union (disjoint_of_subset_left sdiff_subset
        (disjoint_of_subset_right sdiff_subset disjoint_compl_right))]
      refine prod_congr ?_ fun _ _ ↦ rfl
      ext l
      simp only [mem_compl, mem_union, mem_sdiff, mem_inter]
      tauto
    rw [faultWeight, h1, h2]
    ring

/-- **Independent noise makes events of disjoint sets of locations independent.** -/
theorem eventProb_and_eq_mul (p : Loc → ℝ) {A B : Finset Loc} (hAB : Disjoint A B)
    {P Q : Finset Loc → Prop} (hP : ∀ Φ, P Φ ↔ P (Φ ∩ A)) (hQ : ∀ Φ, Q Φ ↔ Q (Φ ∩ B)) :
    eventProb (faultWeight p) (fun Φ ↦ P Φ ∧ Q Φ) =
      eventProb (faultWeight p) P * eventProb (faultWeight p) Q := by
  classical
  have hB : B ⊆ Aᶜ := fun l hl ↦ mem_compl.2 (disjoint_right.1 hAB hl)
  have hQ' : ∀ Φ, Q Φ ↔ Q (Φ ∩ Aᶜ) := fun Φ ↦ by
    rw [hQ (Φ ∩ Aᶜ), inter_assoc, inter_eq_right.2 hB, ← hQ]
  have key := sum_mul_faultWeight_split p A
  have e1 : eventProb (faultWeight p) (fun Φ ↦ P Φ ∧ Q Φ) =
      ∑ Φ, (if P (Φ ∩ A) then 1 else 0) * (if Q (Φ ∩ Aᶜ) then 1 else 0) * faultWeight p Φ := by
    rw [eventProb_eq_sum_ite]
    refine sum_congr rfl fun Φ _ ↦ ?_
    rw [← hP, ← hQ', ite_zero_mul_ite_zero, mul_one, ite_mul, one_mul, zero_mul]
  have e2 : eventProb (faultWeight p) P =
      ∑ Φ, (if P (Φ ∩ A) then 1 else 0) * 1 * faultWeight p Φ := by
    rw [eventProb_eq_sum_ite]
    refine sum_congr rfl fun Φ _ ↦ ?_
    rw [← hP, mul_one, ite_mul, one_mul, zero_mul]
  have e3 : eventProb (faultWeight p) Q =
      ∑ Φ, 1 * (if Q (Φ ∩ Aᶜ) then 1 else 0) * faultWeight p Φ := by
    rw [eventProb_eq_sum_ite]
    refine sum_congr rfl fun Φ _ ↦ ?_
    rw [← hQ', one_mul, ite_mul, one_mul, zero_mul]
  have e4 : (1 : ℝ) = ∑ Φ, 1 * 1 * faultWeight p Φ := by
    simp only [mul_one, one_mul]
    exact (sum_faultWeight p).symm
  rw [key (fun _ ↦ 1) fun _ ↦ 1] at e4
  rw [e1, e2, e3, key (fun U ↦ if P U then 1 else 0) fun V ↦ if Q V then 1 else 0,
    key (fun U ↦ if P U then 1 else 0) fun _ ↦ 1, key (fun _ ↦ 1) fun V ↦ if Q V then 1 else 0]
  linear_combination ((∑ U ∈ A.powerset, (if P U then 1 else 0) *
    ((∏ l ∈ U, p l) * ∏ l ∈ A \ U, (1 - p l))) * ∑ V ∈ Aᶜ.powerset, (if Q V then 1 else 0) *
      ((∏ l ∈ V, p l) * ∏ l ∈ Aᶜ \ V, (1 - p l))) * e4

omit [DecidableEq Loc] in
theorem eventProb_add_not (w : Finset Loc → ℝ) (P Q : Finset Loc → Prop) :
    eventProb w (fun Φ ↦ P Φ ∧ Q Φ) + eventProb w (fun Φ ↦ P Φ ∧ ¬ Q Φ) = eventProb w P := by
  classical
  simp only [eventProb_eq_sum_ite, ← sum_add_distrib]
  refine sum_congr rfl fun Φ _ ↦ ?_
  by_cases h1 : P Φ <;> by_cases h2 : Q Φ <;> simp [h1, h2]

/-- **Adjacent extended rectangles fail with anti-correlated probabilities** (Gottesman,
Section 14.6.3, p. 268). Let `C` be the event that the second rectangle is bad, which depends
only on the locations of `R`. The first rectangle is truncated when the second is bad: it is bad
if `C` and `Bt` hold, or if `C` fails and `Bf` holds, where the event `Bt` (the truncated
rectangle is bad) depends only on locations outside `R` and implies `Bf`. Under independent noise
the covariance of the two failures is `- P(C) P(Bf ∧ ¬ Bt ∧ ¬ C) ≤ 0`. -/
theorem eventProb_bad_and_bad_eq (p : Loc → ℝ) {R A : Finset Loc} (hRA : Disjoint A R)
    {C Bt Bf : Finset Loc → Prop} (hC : ∀ Φ, C Φ ↔ C (Φ ∩ R)) (hBt : ∀ Φ, Bt Φ ↔ Bt (Φ ∩ A))
    (hle : ∀ Φ, Bt Φ → Bf Φ) :
    eventProb (faultWeight p) (fun Φ ↦ (C Φ ∧ Bt Φ ∨ ¬ C Φ ∧ Bf Φ) ∧ C Φ) =
      eventProb (faultWeight p) (fun Φ ↦ C Φ ∧ Bt Φ ∨ ¬ C Φ ∧ Bf Φ) *
          eventProb (faultWeight p) C -
        eventProb (faultWeight p) C *
          eventProb (faultWeight p) (fun Φ ↦ (Bf Φ ∧ ¬ Bt Φ) ∧ ¬ C Φ) := by
  classical
  have hcongr : ∀ {P Q : Finset Loc → Prop}, (∀ Φ, P Φ ↔ Q Φ) →
      eventProb (faultWeight p) P = eventProb (faultWeight p) Q := fun h ↦
    congrArg _ (funext fun Φ ↦ propext (h Φ))
  have h1 : eventProb (faultWeight p) (fun Φ ↦ (C Φ ∧ Bt Φ ∨ ¬ C Φ ∧ Bf Φ) ∧ C Φ) =
      eventProb (faultWeight p) Bt * eventProb (faultWeight p) C := by
    rw [← eventProb_and_eq_mul p hRA hBt hC]
    exact hcongr fun Φ ↦ by tauto
  have h2 : eventProb (faultWeight p) (fun Φ ↦ C Φ ∧ Bt Φ ∨ ¬ C Φ ∧ Bf Φ) =
      eventProb (faultWeight p) Bt +
        eventProb (faultWeight p) (fun Φ ↦ (Bf Φ ∧ ¬ Bt Φ) ∧ ¬ C Φ) := by
    rw [← eventProb_add_not (faultWeight p) (fun Φ ↦ C Φ ∧ Bt Φ ∨ ¬ C Φ ∧ Bf Φ) Bt]
    congr 1
    · exact hcongr fun Φ ↦ by have := hle Φ; tauto
    · exact hcongr fun Φ ↦ by tauto
  rw [h1, h2]
  ring

end Independence

/-! ### Models that are not adversarial stochastic with a small rate -/

section NotIncluded

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc]

/-- An error model in which all locations fail together with probability `δ` and none otherwise. -/
def globalError (Loc : Type*) [Fintype Loc] [DecidableEq Loc] (δ : ℝ) (Φ : Finset Loc) : ℝ :=
  if Φ = univ then δ else if Φ = ∅ then 1 - δ else 0

/-- A global error of probability `δ` on `N` locations requires a rate of at least `δ ^ (1 / N)`,
although each location fails only with probability `δ`. -/
theorem le_pow_of_globalError {δ r : ℝ} (h : IsLocalStochastic (globalError Loc δ) fun _ ↦ r) :
    δ ≤ r ^ Fintype.card Loc := by
  have h1 := h.sum_superset_le univ
  rw [prod_const, card_univ] at h1
  refine le_trans (le_of_eq ?_) h1
  rw [sum_eq_single univ]
  · simp [globalError]
  · intro Φ hΦ hne
    exact absurd (univ_subset_iff.1 (mem_filter.1 hΦ).2) hne
  · intro hn
    exact absurd (mem_filter.2 ⟨mem_univ _, Subset.rfl⟩) hn

/-- **A small but constant probability of an error on all qubits is not adversarial stochastic
noise** (Gottesman, Section 14.1.2, p. 247): for every `δ > 0` and every rate `r < 1` there is a
size `N₀` such that the global error on `N₀` or more locations is not local stochastic with
rate `r`. The same applies to a rare state of the environment that affects all qubits
(Section 15.8.5, p. 318). -/
theorem exists_card_not_isLocalStochastic_globalError {δ r : ℝ} (hδ : 0 < δ) (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    ∃ N₀ : ℕ, ∀ (Loc : Type) [Fintype Loc] [DecidableEq Loc], N₀ ≤ Fintype.card Loc →
      ¬ IsLocalStochastic (globalError Loc δ) fun _ ↦ r := by
  obtain ⟨N₀, hN⟩ := exists_pow_lt_of_lt_one hδ hr1
  refine ⟨N₀, fun Loc _ _ hcard h ↦ ?_⟩
  exact absurd ((le_pow_of_globalError h).trans (pow_le_pow_of_le_one hr0 hr1.le hcard))
    (not_le.2 hN)

/-- **Every error model is adversarial stochastic with the rate `1`** (Gottesman, Section 14.1.2,
p. 247). -/
theorem isLocalStochastic_one {w : Finset Loc → ℝ} (h0 : ∀ Φ, 0 ≤ w Φ) (h1 : ∑ Φ, w Φ = 1) :
    IsLocalStochastic w fun _ ↦ 1 where
  nonneg := h0
  sum_eq_one := h1
  sum_superset_le S := by
    rw [prod_const_one, ← h1]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Φ _ _ ↦ h0 Φ

open scoped ComplexOrder in
/-- **A systematic unitary error is not stochastic** (Gottesman, Section 14.1.2, p. 247): if the
erroneous unitary `V` in place of `U` acts as a mixture `(1 - p) U ρ U† + p E(ρ)` with `p < 1`
and a positive map `E`, then `V` is a multiple of `U`, so that there is no error at all. An
over-rotation by any small angle therefore has only the trivial description with `p = 1`. -/
theorem exists_eq_smul_of_conj_eq_mixture {n : Type*} [Fintype n] [DecidableEq n]
    {U V : Matrix n n ℂ} (hU : U * Uᴴ = 1) (hV : Vᴴ * V = 1) {p : ℝ}
    (hp : p < 1) {E : Matrix n n ℂ → Matrix n n ℂ}
    (hE : ∀ ψ : n → ℂ, (E (vecMulVec ψ (star ψ))).PosSemidef) (hp0 : 0 ≤ p)
    (h : ∀ ρ, V * ρ * Vᴴ = ((1 - p : ℝ) : ℂ) • (U * ρ * Uᴴ) + (p : ℂ) • E ρ) :
    ∃ c : ℂ, V = c • U := by
  -- a vector orthogonal to `V ψ` is orthogonal to `U ψ`
  have hquad : ∀ (A : Matrix n n ℂ) (ψ φ : n → ℂ),
      star φ ⬝ᵥ (A * vecMulVec ψ (star ψ) * Aᴴ) *ᵥ φ =
        (star φ ⬝ᵥ A *ᵥ ψ) * star (star φ ⬝ᵥ A *ᵥ ψ) := by
    intro A ψ φ
    rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, vecMulVec_mulVec, dotProduct_smul,
      op_smul_eq_smul, smul_eq_mul, mul_comm]
    congr 1
    rw [star_dotProduct]
  have horth : ∀ ψ φ : n → ℂ, star φ ⬝ᵥ V *ᵥ ψ = 0 → star φ ⬝ᵥ U *ᵥ ψ = 0 := by
    intro ψ φ h0
    have h1 := congrArg (fun M ↦ star φ ⬝ᵥ M *ᵥ φ) (h (vecMulVec ψ (star ψ)))
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, hquad, h0, zero_mul,
      smul_eq_mul] at h1
    have h2 : 0 ≤ star φ ⬝ᵥ E (vecMulVec ψ (star ψ)) *ᵥ φ := (hE ψ).dotProduct_mulVec_nonneg φ
    set z := star φ ⬝ᵥ U *ᵥ ψ
    have h3 : ((1 - p : ℝ) : ℂ) * (z * star z) ≤ 0 := by
      rw [eq_neg_of_add_eq_zero_left h1.symm]
      exact neg_nonpos.2 (mul_nonneg (by exact_mod_cast hp0) h2)
    rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul] at h3
    have h4 : (1 - p) * Complex.normSq z ≤ 0 := by exact_mod_cast h3
    have h5 : Complex.normSq z = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h4 (sub_pos.2 hp)) (Complex.normSq_nonneg z)
    exact Complex.normSq_eq_zero.1 h5
  -- hence every vector is an eigenvector of `V† U`
  set M := Vᴴ * U with hM
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.1 hV
  have hMorth : ∀ ψ φ : n → ℂ, star φ ⬝ᵥ ψ = 0 → star φ ⬝ᵥ M *ᵥ ψ = 0 := by
    intro ψ φ h0
    have h1 := horth ψ (V *ᵥ φ) (by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hV, one_mulVec, h0])
    rwa [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec] at h1
  have hs : ∀ (i : n) (a : ℂ), star (Pi.single i a : n → ℂ) = Pi.single i (star a) := fun i a ↦ by
    funext k
    rcases eq_or_ne k i with rfl | hk
    · simp
    · simp [Pi.single_eq_of_ne hk]
  have hoff : ∀ i j, i ≠ j → M i j = 0 := by
    intro i j hij
    have := hMorth (Pi.single j 1) (Pi.single i 1) (by simp [hs, hij])
    simpa [hs] using this
  have hdiag : ∀ i j, M i i = M j j := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · rfl
    have := hMorth (Pi.single i 1 + Pi.single j 1) (Pi.single i 1 - Pi.single j 1) (by
      simp [hs, hij, hij.symm])
    simp only [star_sub, hs, star_one, mulVec_add, mulVec_single_one, sub_dotProduct,
      dotProduct_add, single_one_dotProduct, col_apply, hoff i j hij, hoff j i hij.symm] at this
    linear_combination this
  rcases isEmpty_or_nonempty n with he | ⟨⟨i₀⟩⟩
  · exact ⟨1, Matrix.ext fun i ↦ (he.false i).elim⟩
  have hMs : M = M i₀ i₀ • 1 := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [hdiag i i₀]
    · simp [hoff i j hij, hij]
  have hUV : U = M i₀ i₀ • V := by
    calc U = V * M := by rw [hM, ← Matrix.mul_assoc, hV', Matrix.one_mul]
      _ = M i₀ i₀ • V := by
        rw [hMs]
        simp
  have hc : M i₀ i₀ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hUV
    have : (1 : Matrix n n ℂ) = 0 := by rw [← hU, hUV, Matrix.zero_mul]
    exact one_ne_zero (congrFun (congrFun this i₀) i₀ |>.symm.trans (by simp) |>.symm)
  refine ⟨(M i₀ i₀)⁻¹, ?_⟩
  conv_rhs => rw [hUV]
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

end NotIncluded

end AdversarialExamples

/-! ### The rectangles of a simulated circuit -/

namespace StripExRec

variable {n : ℕ} {Le Lp Lm : Type*} {Lg : Fin n → Type*}
  {Bad : Fin (n + 2) → Bool → Finset (Site n Le Lp Lm Lg) → Prop}
  [∀ j cut S, Decidable (Bad j cut S)]

theorem faultsIn_eq_filter (Φ : Finset (Site n Le Lp Lm Lg)) (j : Fin (n + 2)) (cut : Bool) :
    faultsIn Φ j cut = (faultsIn Φ j false).filter fun x ↦ inExRec j cut x = true := by
  unfold faultsIn
  rw [filter_filter]
  exact filter_congr fun x _ ↦ ⟨fun h ↦ ⟨inExRec_mono h, h⟩, fun h ↦ h.2⟩

/-- The flags of Procedure 14.1 from the vertex `v` on depend only on the faults in the
rectangles from `v` on. -/
theorem flagBy_congr {Φ Φ' : Finset (Site n Le Lp Lm Lg)} (v : ℕ)
    (h : ∀ j : Fin (n + 2), v ≤ j.val → faultsIn Φ j false = faultsIn Φ' j false) :
    flagBy Bad Φ v = flagBy Bad Φ' v := by
  by_cases hv : v < n + 2
  · have ih := flagBy_congr (v + 1) fun j hj ↦ h j (by omega)
    rw [flagBy_of_lt Φ hv, flagBy_of_lt Φ' hv, ih, faultsIn_eq_filter Φ,
      faultsIn_eq_filter Φ', h ⟨v, hv⟩ le_rfl]
  · rw [flagBy_of_le Φ (not_lt.1 hv), flagBy_of_le Φ' (not_lt.1 hv)]
termination_by n + 2 - v

/-- A truncated rectangle is disjoint from all later rectangles. -/
theorem not_inExRec_of_lt {j j' : Fin (n + 2)} (h : j < j') {x : Site n Le Lp Lm Lg}
    (hx : inExRec j true x = true) : ¬ inExRec j' false x = true := by
  have hlt : j.val < j'.val := h
  rcases x with ⟨k, a⟩ | a | ⟨i, a⟩ | a
  · have h1 := (inExRec_ec j true k a).1 hx
    intro h2
    have h3 := (inExRec_ec j' false k a).1 h2
    simp only [Bool.true_eq_false, and_false, or_false] at h1
    omega
  · have h1 := (inExRec_prep j true a).1 hx
    intro h2
    have h3 := (inExRec_prep j' false a).1 h2
    omega
  · have h1 := (inExRec_gate j true i a).1 hx
    intro h2
    have h3 := (inExRec_gate j' false i a).1 h2
    omega
  · have h1 := (inExRec_meas j true a).1 hx
    intro h2
    have h3 := (inExRec_meas j' false a).1 h2
    omega

variable [Fintype Le] [Fintype Lp] [Fintype Lm] [∀ i, Fintype (Lg i)] [DecidableEq Le]
  [DecidableEq Lp] [DecidableEq Lm] [∀ i, DecidableEq (Lg i)]

/-- **Failures of adjacent extended rectangles are anti-correlated** (Gottesman, Section 14.6.3,
p. 268), for the rectangles of a simulated circuit and the bad vertices of Procedure 14.1: under
independent noise two consecutive rectangles are both bad with at most the product of their
probabilities to be bad. The criterion `Bad` is only assumed to be monotone: a set of faults that
is bad for the truncated rectangle remains bad for the full rectangle and with more faults, as
is the case for the criteria of Definitions 14.4 and 14.7. The exact covariance is given by
`AdversarialExamples.eventProb_bad_and_bad_eq`. -/
theorem eventProb_mem_badBy_succ_le {p : Site n Le Lp Lm Lg → ℝ} (hp0 : ∀ l, 0 ≤ p l)
    (hp1 : ∀ l, p l ≤ 1) (j : Fin (n + 1))
    (hmono : ∀ S S', Bad j.castSucc true S → S ⊆ S' → Bad j.castSucc false S') :
    eventProb (faultWeight p) (fun Φ ↦ j.castSucc ∈ badBy Bad Φ ∧ j.succ ∈ badBy Bad Φ) ≤
      eventProb (faultWeight p) (fun Φ ↦ j.castSucc ∈ badBy Bad Φ) *
        eventProb (faultWeight p) fun Φ ↦ j.succ ∈ badBy Bad Φ := by
  set R : Finset (Site n Le Lp Lm Lg) :=
    univ.filter fun x ↦ ∃ j' : Fin (n + 2), j.castSucc < j' ∧ inExRec j' false x = true with hR
  have hRA : Disjoint (exRec (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) j.castSucc true) R := by
    refine disjoint_left.2 fun x hx hx' ↦ ?_
    obtain ⟨j', hj', hx''⟩ := (mem_filter.1 hx').2
    exact not_inExRec_of_lt hj' (mem_exRec.1 hx) hx''
  have hC : ∀ Φ, j.succ ∈ badBy Bad Φ ↔ j.succ ∈ badBy Bad (Φ ∩ R) := by
    intro Φ
    rw [mem_badBy_iff_flagBy, mem_badBy_iff_flagBy, flagBy_congr j.succ.val fun j' hj' ↦ ?_]
    ext x
    simp only [faultsIn, mem_filter, mem_inter]
    refine and_congr_left fun hx ↦ (and_iff_left ?_).symm
    exact mem_filter.2 ⟨mem_univ _, j', lt_of_lt_of_le j.castSucc_lt_succ hj', hx⟩
  have hBt : ∀ Φ : Finset (Site n Le Lp Lm Lg), Bad j.castSucc true (faultsIn Φ j.castSucc true) ↔
      Bad j.castSucc true (faultsIn (Φ ∩ exRec j.castSucc true) j.castSucc true) := by
    intro Φ
    have : faultsIn (Φ ∩ exRec j.castSucc true) j.castSucc true =
        faultsIn Φ j.castSucc true := by
      ext x
      simp only [faultsIn, mem_filter, mem_inter, mem_exRec]
      tauto
    rw [this]
  have hbad : ∀ Φ : Finset (Site n Le Lp Lm Lg), j.castSucc ∈ badBy Bad Φ ↔
      j.succ ∈ badBy Bad Φ ∧ Bad j.castSucc true (faultsIn Φ j.castSucc true) ∨
        ¬ j.succ ∈ badBy Bad Φ ∧ Bad j.castSucc false (faultsIn Φ j.castSucc false) := by
    intro Φ
    rw [mem_badBy_iff_flagBy, mem_badBy_iff_flagBy, flagBy_of_lt Φ j.castSucc.isLt,
      decide_eq_true_iff]
    change Bad j.castSucc (flagBy Bad Φ j.succ.val)
      (faultsIn Φ j.castSucc (flagBy Bad Φ j.succ.val)) ↔ _
    cases flagBy Bad Φ j.succ.val <;> simp
  have key := AdversarialExamples.eventProb_bad_and_bad_eq p hRA hC hBt
    (Bf := fun Φ ↦ Bad j.castSucc false (faultsIn Φ j.castSucc false)) fun Φ h ↦
    hmono _ _ h fun x hx ↦ mem_filter.2 ⟨(mem_filter.1 hx).1, inExRec_mono (mem_filter.1 hx).2⟩
  simp only [hbad]
  rw [key]
  exact sub_le_self _ (mul_nonneg (sum_nonneg fun Φ _ ↦ faultWeight_nonneg hp0 hp1 Φ)
    (sum_nonneg fun Φ _ ↦ faultWeight_nonneg hp0 hp1 Φ))

end StripExRec
