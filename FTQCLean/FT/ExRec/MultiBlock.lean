/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Generic
import FTQCLean.FT.ExRec.BadRectangles

/-!
# Extended rectangles of multi-block circuits

The extended rectangles of `FTQCLean.FT.ExRec.Generic` and `FTQCLean.FT.ExRec.BadRectangles` are
those of one-block circuits: a preparation, a chain of one-block gates and a measurement. This file
supplies the two ingredients of Gottesman's Chapter 14 that multi-block circuits need: the
combinatorics of overlapping exRecs on an arbitrary circuit graph, and the correctness of
two-block gate exRecs.

## The model

* **Wiring.** A circuit `C` is described by its locations `Loc` and its links `Lk`, the pieces of
  the wires of the code blocks between two consecutive locations; a link `k` leaves its producer
  `prod k` and enters its consumer `cons k`, and a rank (time step) increases along every link
  (`DagExRec.Wiring`). In `FT(C)` an EC gadget sits on every link. A physical location of `FT(C)`
  is a location of the EC gadget of a link or of the gadget of a location (`DagExRec.Site`).
* **ExRecs.** The exRec of `j` (Definition 14.2) consists of the EC gadgets of its input links
  (leading ECs), those of its output links (trailing ECs) and its gadget; it is truncated
  (Definition 14.3) at the output links where a predicate `cut` holds. For a two-block gate this
  gives the four kinds of Figure 14.2: untruncated, or with one or both trailing ECs removed.
* **Procedure 14.1.** From the end of the circuit backwards, the exRec of `j` is truncated at the
  output links whose consumer is bad, and it is bad when its faults satisfy the criterion
  (`DagExRec.Wiring.flagBy`): at least `t + 1` faults (Definition 14.4) or any other criterion,
  such as malignancy (Definition 14.7).
* **Two-block gadgets.** A two-block gate gadget (`PauliFrame.PairGadget`) maps a pair of frames
  and a branch to a pair of frames; GPP and GCP (Definitions 10.10, 10.11) bound both outputs by
  the sum of the input errors and the faults, as for a transversal `CNOT`, and the logical gate
  acts on pairs of logical frames by an additive map keeping pairs of stabilizers and of normalizer
  elements (`PauliFrame.IsPairFrameAction`).

## Main definitions

* `DagExRec.Wiring`, `DagExRec.Site`, `DagExRec.Wiring.exRec`, `DagExRec.Wiring.flagBy`,
  `DagExRec.Wiring.badBy`, `DagExRec.Wiring.cutBy`, `DagExRec.Wiring.bad`: wirings, exRecs and
  Procedure 14.1.
* `PauliFrame.PairGadget`, `PauliFrame.PairGadget.IsFTGate`, `PauliFrame.IsPairFrameAction`:
  two-block gate gadgets.
* `PauliFrame.PairGadget.exRecOut`, `PauliFrame.PairGadget.ExRecCorrect`: the two-block exRec,
  truncated or not, and its correctness (Definition 14.5, eq. (14.2); Definition 14.6,
  eqs. (14.6), (14.7)).
* `PauliFrame.cnotHom`, `PauliFrame.transversalCNOT`: the transversal `CNOT` of a CSS code.

## Main statements

* `DagExRec.Wiring.mem_badBy_iff`, `DagExRec.Wiring.cutBy_eq_true_iff`: the rule of
  Procedure 14.1.
* `DagExRec.Wiring.disjoint_faultsIn_of_mem_badBy`: the exRecs of distinct bad locations, truncated
  as Procedure 14.1 decides, are disjoint, also when they overlap in several EC gadgets
  (Section 14.4.1).
* `DagExRec.Wiring.exists_disjoint_witnessBy`, `DagExRec.Wiring.exists_disjoint_witness`: disjoint
  witnesses of bad locations, in their exRecs truncated as "known to be truncated" (proof of
  Theorem 14.6, eq. (14.43)).
* `DagExRec.Wiring.sum_superset_bad_le`, `DagExRec.Wiring.sum_superset_bad_le_choose`: the
  probability that all locations of `T` are bad (eqs. (14.28), (14.44)–(14.49)).
* `DagExRec.Wiring.card_exRec_le`, `DagExRec.Wiring.sum_card_le_card_faultsIn`: sizes and fault
  counts of exRecs.
* `PauliFrame.PairGadget.exRecCorrect_of_good` (**Theorem 14.1 for two-block gate exRecs**, for
  the untruncated exRec and the three truncated ones), and
  `PauliFrame.GateGadget.optCorrect_of_good`, `PauliFrame.PrepGadget.optCorrect_of_good` for
  one-block exRecs with an optional trailing EC.
* `PauliFrame.transversalCNOT_isFTGate`: the transversal `CNOT` satisfies GPP and GCP for every CSS
  code (`PauliFrame.isPairFrameAction_cnotHom`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.9–10.11, 14.2–14.7, Theorem 14.1, Figures 14.1, 14.2, Section 14.4.1,
Procedure 14.1 and the proof of Theorem 14.6 (eqs. (14.43)–(14.49)).
-/

open Finset

namespace DagExRec

/-- **The wiring of a circuit.** The locations `Loc` of a circuit `C` are connected by links
`Lk`, the pieces of the wires of the code blocks between two consecutive locations: the link `k`
leaves its producer `prod k` and enters its consumer `cons k`. In `FT(C)` an EC gadget sits on
every link. A rank function `rk` orders the locations in time: every link goes forward. -/
structure Wiring (Loc Lk : Type*) where
  /-- The location producing the link. -/
  prod : Lk → Loc
  /-- The location consuming the link. -/
  cons : Lk → Loc
  /-- The time step of a location. -/
  rk : Loc → ℕ
  /-- Links go forward in time. -/
  rk_lt : ∀ k, rk (prod k) < rk (cons k)
  /-- The number of time steps. -/
  depth : ℕ
  rk_lt_depth : ∀ j, rk j < depth

variable {Loc Lk Le : Type*} {Lg : Loc → Type*}

/-- The locations of `FT(C)`: the locations `a` of the EC gadget of every link `k`, and the
locations `a` of the gadget of every location `j` of `C`. -/
abbrev Site (Lk Le : Type*) (Lg : Loc → Type*) : Type _ :=
  (Lk × Le) ⊕ (Σ j, Lg j)

/-- The location `a` of the EC gadget on the link `k`. -/
def Site.ec (k : Lk) (a : Le) : Site Lk Le Lg :=
  Sum.inl (k, a)

/-- The location `a` of the gadget of the location `j`. -/
def Site.gad (j : Loc) (a : Lg j) : Site Lk Le Lg :=
  Sum.inr ⟨j, a⟩

theorem Site.ec_injective2 {k k' : Lk} {a a' : Le}
    (h : (Site.ec k a : Site Lk Le Lg) = Site.ec k' a') : k = k' ∧ a = a' := by
  simpa [Site.ec] using h

theorem Site.gad_injective (j : Loc) :
    Function.Injective (Site.gad (Lk := Lk) (Le := Le) (Lg := Lg) j) :=
  fun _ _ h => eq_of_heq (Sigma.mk.inj (Sum.inr_injective h)).2

theorem Site.ec_ne_gad (k : Lk) (a : Le) (j : Loc) (b : Lg j) :
    (Site.ec k a : Site Lk Le Lg) ≠ Site.gad j b := by
  simp [Site.ec, Site.gad]

namespace Wiring

variable (W : Wiring Loc Lk) [DecidableEq Loc]

/-- Membership in the exRec of the location `j` (Definition 14.2), with the trailing EC of every
output link `k` of `j` removed when `cut k` holds (Definition 14.3): the EC gadgets of the input
links of `j` (leading ECs), those of its output links that are not cut (trailing ECs), and the
gadget of `j`. -/
def inExRec (j : Loc) (cut : Lk → Bool) : Site Lk Le Lg → Bool
  | Sum.inl (k, _) => decide (W.cons k = j) || (decide (W.prod k = j) && !cut k)
  | Sum.inr ⟨j', _⟩ => decide (j' = j)

@[simp]
theorem inExRec_ec (j : Loc) (cut : Lk → Bool) (k : Lk) (a : Le) :
    W.inExRec (Lg := Lg) j cut (Site.ec k a) = true ↔
      W.cons k = j ∨ (W.prod k = j ∧ cut k = false) := by
  simp [inExRec, Site.ec]

@[simp]
theorem inExRec_gad (j : Loc) (cut : Lk → Bool) (j' : Loc) (a : Lg j') :
    W.inExRec (Le := Le) j cut (Site.gad j' a) = true ↔ j' = j := by
  simp [inExRec, Site.gad]

/-- Truncation only removes locations. -/
theorem inExRec_anti {j : Loc} {cut cut' : Lk → Bool} (hcut : ∀ k, cut' k = true → cut k = true)
    {x : Site Lk Le Lg} (h : W.inExRec j cut x = true) : W.inExRec j cut' x = true := by
  rcases x with ⟨k, a⟩ | ⟨j', a⟩
  · have h' := (W.inExRec_ec j cut k a).mp h
    refine (W.inExRec_ec j cut' k a).mpr (h'.imp_right fun h => ⟨h.1, ?_⟩)
    cases hc : cut' k with
    | false => rfl
    | true => exact absurd (hcut k hc) (by simp [h.2])
  · exact h

/-- A truncated exRec is part of the untruncated one. -/
theorem inExRec_mono {j : Loc} {cut : Lk → Bool} {x : Site Lk Le Lg}
    (h : W.inExRec j cut x = true) : W.inExRec j (fun _ => false) x = true :=
  W.inExRec_anti (fun _ h => absurd h (by simp)) h

/-- The faults of the fault path `Φ` inside the exRec of `j`, truncated by `cut`. -/
def faultsIn (Φ : Finset (Site Lk Le Lg)) (j : Loc) (cut : Lk → Bool) : Finset (Site Lk Le Lg) :=
  Φ.filter fun x => W.inExRec j cut x = true

theorem faultsIn_subset (Φ : Finset (Site Lk Le Lg)) (j : Loc) (cut : Lk → Bool) :
    W.faultsIn Φ j cut ⊆ Φ :=
  filter_subset _ _

/-! ### Procedure 14.1 on a wiring -/

section ByCriterion

variable (Bad : Loc → (Lk → Bool) → Finset (Site Lk Le Lg) → Prop)
  [∀ j cut S, Decidable (Bad j cut S)]

/-- **Procedure 14.1** with the criterion `Bad` (Gottesman, p. 265), flag of the location `j`:
from the end of the circuit backwards, the location is bad when the faults of its exRec satisfy
the criterion, the exRec being truncated at the output links whose consumer is bad. -/
def flagBy (Φ : Finset (Site Lk Le Lg)) (j : Loc) : Bool :=
  decide (Bad j (fun k => if _ : W.prod k = j then flagBy Φ (W.cons k) else false)
    (W.faultsIn Φ j fun k => if _ : W.prod k = j then flagBy Φ (W.cons k) else false))
termination_by W.depth - W.rk j
decreasing_by
  all_goals
    rename_i h
    have h1 := W.rk_lt k
    rw [h] at h1
    have h2 := W.rk_lt_depth (W.cons k)
    omega

/-- The truncation decided by Procedure 14.1 for the exRec of `j`: its output links whose
consumer is bad. -/
def cutBy (Φ : Finset (Site Lk Le Lg)) (j : Loc) (k : Lk) : Bool :=
  if W.prod k = j then W.flagBy Bad Φ (W.cons k) else false

/-- The bad locations of Procedure 14.1 with the criterion `Bad`. -/
def badBy [Fintype Loc] (Φ : Finset (Site Lk Le Lg)) : Finset Loc :=
  univ.filter fun j => W.flagBy Bad Φ j = true

variable {Bad}

theorem flagBy_eq (Φ : Finset (Site Lk Le Lg)) (j : Loc) :
    W.flagBy Bad Φ j = decide (Bad j (W.cutBy Bad Φ j) (W.faultsIn Φ j (W.cutBy Bad Φ j))) := by
  rw [flagBy]
  rfl

theorem cutBy_of_prod_eq {Φ : Finset (Site Lk Le Lg)} {j : Loc} {k : Lk} (h : W.prod k = j) :
    W.cutBy Bad Φ j k = W.flagBy Bad Φ (W.cons k) := by
  simp [cutBy, h]

variable [Fintype Loc] {Φ : Finset (Site Lk Le Lg)}

theorem mem_badBy_iff_flagBy {j : Loc} : j ∈ W.badBy Bad Φ ↔ W.flagBy Bad Φ j = true := by
  simp [badBy]

/-- **The rule of Procedure 14.1**: a location is bad exactly when the faults of its exRec,
truncated as Procedure 14.1 decides, satisfy the criterion. -/
theorem mem_badBy_iff {j : Loc} :
    j ∈ W.badBy Bad Φ ↔ Bad j (W.cutBy Bad Φ j) (W.faultsIn Φ j (W.cutBy Bad Φ j)) := by
  rw [mem_badBy_iff_flagBy, flagBy_eq, decide_eq_true_iff]

/-- The trailing EC of the output link `k` of `j` is removed exactly when the consumer of `k` is
bad. -/
theorem cutBy_eq_true_iff {j : Loc} {k : Lk} :
    W.cutBy Bad Φ j k = true ↔ W.prod k = j ∧ W.cons k ∈ W.badBy Bad Φ := by
  rw [cutBy, mem_badBy_iff_flagBy]
  split_ifs with h <;> simp [h]

/-- **Truncation separates bad exRecs** (Section 14.4.1): the exRecs of two distinct bad
locations, truncated as Procedure 14.1 decides, share no location. -/
theorem disjoint_faultsIn_of_mem_badBy {j j' : Loc} (hj : j ∈ W.badBy Bad Φ)
    (hj' : j' ∈ W.badBy Bad Φ) (hne : j ≠ j') :
    Disjoint (W.faultsIn Φ j (W.cutBy Bad Φ j)) (W.faultsIn Φ j' (W.cutBy Bad Φ j')) := by
  refine disjoint_left.mpr fun x hx hx' => ?_
  have hx := (mem_filter.mp hx).2
  have hx' := (mem_filter.mp hx').2
  rcases x with ⟨k, a⟩ | ⟨j'', a⟩
  · rw [show (Sum.inl (k, a) : Site Lk Le Lg) = Site.ec k a from rfl, inExRec_ec] at hx hx'
    rcases hx with h1 | ⟨h1, hc⟩ <;> rcases hx' with h2 | ⟨h2, hc'⟩
    · exact hne (h1.symm.trans h2)
    · have : W.cutBy Bad Φ j' k = true := W.cutBy_eq_true_iff.mpr ⟨h2, h1 ▸ hj⟩
      rw [this] at hc'
      exact Bool.noConfusion hc'
    · have : W.cutBy Bad Φ j k = true := W.cutBy_eq_true_iff.mpr ⟨h1, h2 ▸ hj'⟩
      rw [this] at hc
      exact Bool.noConfusion hc
    · exact hne (h1.symm.trans h2)
  · rw [show (Sum.inr ⟨j'', a⟩ : Site Lk Le Lg) = Site.gad j'' a from rfl, inExRec_gad] at hx hx'
    exact hne (hx.symm.trans hx')

/-- **Disjoint witnesses for an arbitrary criterion.** If every set of faults satisfying the
criterion for the (truncated) exRec of `j` contains a member of the family `fam j`, then the bad
locations of a fault path have witnesses in their families, inside their exRecs as truncated by
Procedure 14.1, pairwise disjoint. -/
theorem exists_disjoint_witnessBy {fam : Loc → Finset (Finset (Site Lk Le Lg))}
    (hfam : ∀ j cut S, Bad j cut S → ∃ U ∈ fam j, U ⊆ S) (Φ : Finset (Site Lk Le Lg)) :
    ∃ g : Loc → Finset (Site Lk Le Lg),
      (∀ j ∈ W.badBy Bad Φ, g j ∈ fam j ∧ g j ⊆ W.faultsIn Φ j (W.cutBy Bad Φ j)) ∧
      ∀ j ∈ W.badBy Bad Φ, ∀ j' ∈ W.badBy Bad Φ, j ≠ j' → Disjoint (g j) (g j') := by
  classical
  have hex : ∀ j ∈ W.badBy Bad Φ, ∃ U ∈ fam j, U ⊆ W.faultsIn Φ j (W.cutBy Bad Φ j) :=
    fun j hj => hfam j _ _ (W.mem_badBy_iff.mp hj)
  let g : Loc → Finset (Site Lk Le Lg) := fun j =>
    if hj : j ∈ W.badBy Bad Φ then (hex j hj).choose else ∅
  have hg : ∀ j (hj : j ∈ W.badBy Bad Φ),
      g j ∈ fam j ∧ g j ⊆ W.faultsIn Φ j (W.cutBy Bad Φ j) :=
    fun j hj => by simpa only [g, dite_eq_left hj] using (hex j hj).choose_spec
  exact ⟨g, hg, fun j hj j' hj' hne =>
    (W.disjoint_faultsIn_of_mem_badBy hj hj' hne).mono (hg j hj).2 (hg j' hj').2⟩

end ByCriterion

/-! ### Procedure 14.1 with the criterion of Definition 14.4 -/

section Count

variable [Fintype Loc]

/-- The criterion of Definition 14.4: at least `t + 1` faults in the (truncated) exRec. -/
abbrev countBad (t : ℕ) : Loc → (Lk → Bool) → Finset (Site Lk Le Lg) → Prop :=
  fun _ _ S => t + 1 ≤ S.card

/-- **Procedure 14.1**: the bad locations for the fault path `Φ`. -/
abbrev bad (t : ℕ) (Φ : Finset (Site Lk Le Lg)) : Finset Loc :=
  W.badBy (countBad t) Φ

/-- The truncation of the exRec of `j` decided by Procedure 14.1. -/
abbrev cutOf (t : ℕ) (Φ : Finset (Site Lk Le Lg)) (j : Loc) : Lk → Bool :=
  W.cutBy (countBad t) Φ j

/-- **The flag rule of Procedure 14.1**: a location is bad exactly when its exRec, truncated as
Procedure 14.1 decides, contains at least `t + 1` faults. -/
theorem mem_bad_iff {t : ℕ} {Φ : Finset (Site Lk Le Lg)} {j : Loc} :
    j ∈ W.bad t Φ ↔ t + 1 ≤ (W.faultsIn Φ j (W.cutOf t Φ j)).card :=
  W.mem_badBy_iff

/-- A good exRec, truncated as Procedure 14.1 decides, has at most `t` faults. -/
theorem card_faultsIn_le_of_notMem_bad {t : ℕ} {Φ : Finset (Site Lk Le Lg)} {j : Loc}
    (h : j ∉ W.bad t Φ) : (W.faultsIn Φ j (W.cutOf t Φ j)).card ≤ t := by
  rw [mem_bad_iff] at h
  omega

/-- If every (untruncated) exRec contains at most `t` faults, no location is bad. -/
theorem bad_eq_empty_of_faultsIn {t : ℕ} {Φ : Finset (Site Lk Le Lg)}
    (h : ∀ j, (W.faultsIn Φ j fun _ => false).card ≤ t) : W.bad t Φ = ∅ := by
  refine eq_empty_of_forall_notMem fun j hj => ?_
  have h1 := W.mem_bad_iff.mp hj
  have h2 : (W.faultsIn Φ j (W.cutOf t Φ j)).card ≤ (W.faultsIn Φ j fun _ => false).card :=
    card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
      W.inExRec_mono (mem_filter.mp hx).2⟩
  have := h j
  omega

/-- Without faults no location is bad. -/
theorem bad_empty (t : ℕ) : W.bad (Le := Le) (Lg := Lg) t ∅ = ∅ :=
  W.bad_eq_empty_of_faultsIn fun _ => by simp [faultsIn]

end Count

/-! ### Extended rectangles as sets of locations -/

section Fintype

variable [Fintype Loc] [Fintype Lk] [Fintype Le] [∀ j, Fintype (Lg j)]

/-- **The extended rectangle** of the location `j` (Definition 14.2), truncated at the output
links where `cut` holds (Definition 14.3). -/
def exRec (j : Loc) (cut : Lk → Bool) : Finset (Site Lk Le Lg) :=
  univ.filter fun x => W.inExRec j cut x = true

@[simp]
theorem mem_exRec {j : Loc} {cut : Lk → Bool} {x : Site Lk Le Lg} :
    x ∈ W.exRec j cut ↔ W.inExRec j cut x = true := by
  simp [exRec]

theorem exRec_anti {j : Loc} {cut cut' : Lk → Bool} (hcut : ∀ k, cut' k = true → cut k = true) :
    W.exRec (Le := Le) (Lg := Lg) j cut ⊆ W.exRec j cut' :=
  fun _ hx => W.mem_exRec.mpr (W.inExRec_anti hcut (W.mem_exRec.mp hx))

/-- The number of links entering or leaving the location `j`. -/
def deg (j : Loc) : ℕ :=
  (univ.filter fun k => W.cons k = j ∨ W.prod k = j).card

/-- **The size of an extended rectangle**: the EC gadgets of the links of `j` and its gadget. -/
theorem card_exRec_le (j : Loc) (cut : Lk → Bool) :
    (W.exRec (Le := Le) (Lg := Lg) j cut).card ≤
      W.deg j * Fintype.card Le + Fintype.card (Lg j) := by
  classical
  refine (card_le_card (s := W.exRec j cut) (t := (((univ.filter fun k => W.cons k = j ∨
    W.prod k = j) ×ˢ (univ : Finset Le)).map ⟨fun p => Site.ec p.1 p.2, fun p q h => by
      obtain ⟨h1, h2⟩ := Site.ec_injective2 h
      exact Prod.ext h1 h2⟩) ∪ (univ : Finset (Lg j)).map ⟨Site.gad j, Site.gad_injective j⟩)
    ?_).trans ?_
  · rintro (⟨k, a⟩ | ⟨j', a⟩) hx <;> rw [mem_exRec] at hx
    · rw [show (Sum.inl (k, a) : Site Lk Le Lg) = Site.ec k a from rfl, inExRec_ec] at hx
      refine mem_union_left _ (mem_map.mpr ⟨(k, a), mem_product.mpr ⟨mem_filter.mpr
        ⟨mem_univ _, hx.imp_right And.left⟩, mem_univ _⟩, rfl⟩)
    · rw [show (Sum.inr ⟨j', a⟩ : Site Lk Le Lg) = Site.gad j' a from rfl, inExRec_gad] at hx
      subst hx
      exact mem_union_right _ (mem_map.mpr ⟨a, mem_univ _, rfl⟩)
  · refine (card_union_le _ _).trans ?_
    rw [card_map, card_map, card_product, card_univ, card_univ, deg]

/-- **Disjoint witnesses** (proof of Theorem 14.6, eq. (14.43)). Let `T` be a set of bad
locations for `Φ`. Every location of `T` has a witness, a set of `t + 1` faults of `Φ` in its
exRec, truncated at the output links whose consumer lies in `T` ("known to be truncated"), and the
witnesses of distinct locations are disjoint. -/
theorem exists_disjoint_witness {t : ℕ} (Φ : Finset (Site Lk Le Lg)) {T : Finset Loc}
    (hT : T ⊆ W.bad t Φ) :
    ∃ g : Loc → Finset (Site Lk Le Lg),
      (∀ j ∈ T, g j ∈ (W.exRec j fun k => decide (W.prod k = j ∧ W.cons k ∈ T)).powersetCard
        (t + 1) ∧ g j ⊆ Φ) ∧
      ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → Disjoint (g j) (g j') := by
  classical
  have hex : ∀ j ∈ W.bad t Φ, ∃ S ⊆ W.faultsIn Φ j (W.cutOf t Φ j), S.card = t + 1 :=
    fun j hj => exists_subset_card_eq (W.mem_bad_iff.mp hj)
  let g : Loc → Finset (Site Lk Le Lg) := fun j =>
    if hj : j ∈ W.bad t Φ then (hex j hj).choose else ∅
  have hg : ∀ j (hj : j ∈ W.bad t Φ),
      g j ⊆ W.faultsIn Φ j (W.cutOf t Φ j) ∧ (g j).card = t + 1 :=
    fun j hj => by simpa only [g, dite_eq_left hj] using (hex j hj).choose_spec
  refine ⟨g, fun j hj => ⟨mem_powersetCard.mpr ⟨fun x hx => ?_, (hg j (hT hj)).2⟩,
    ((hg j (hT hj)).1.trans (W.faultsIn_subset _ _ _))⟩, fun j hj j' hj' hne =>
      (W.disjoint_faultsIn_of_mem_badBy (hT hj) (hT hj') hne).mono (hg j (hT hj)).1
        (hg j' (hT hj')).1⟩
  have hx' := (mem_filter.mp ((hg j (hT hj)).1 hx)).2
  refine W.mem_exRec.mpr (W.inExRec_anti (fun k hc => ?_) hx')
  obtain ⟨hp, hkT⟩ := of_decide_eq_true hc
  exact W.cutBy_eq_true_iff.mpr ⟨hp, hT hkT⟩

/-- The witnesses for all bad locations, in untruncated exRecs: the specification of the field
`LevelReduction.exists_disjoint_witness` with the malignant sets of `j` all sets of `t + 1`
locations of the exRec of `j`. -/
theorem exists_disjoint_witness_full {t : ℕ} (Φ : Finset (Site Lk Le Lg)) :
    ∃ g : Loc → Finset (Site Lk Le Lg),
      (∀ j ∈ W.bad t Φ, g j ∈ (W.exRec j fun _ => false).powersetCard (t + 1) ∧ g j ⊆ Φ) ∧
      ∀ j ∈ W.bad t Φ, ∀ j' ∈ W.bad t Φ, j ≠ j' → Disjoint (g j) (g j') := by
  obtain ⟨g, hg, hd⟩ := W.exists_disjoint_witness (t := t) Φ (T := W.bad t Φ) subset_rfl
  refine ⟨g, fun j hj => ⟨?_, (hg j hj).2⟩, hd⟩
  have h := mem_powersetCard.mp (hg j hj).1
  exact mem_powersetCard.mpr ⟨h.1.trans (W.exRec_anti fun _ h => absurd h (by simp)), h.2⟩

variable [DecidableEq Lk] [DecidableEq Le] [∀ j, DecidableEq (Lg j)]

/-- **The probability of bad exRecs** (Gottesman, eqs. (14.28) and (14.44)–(14.48)) for
multi-block circuits. Under local stochastic noise with rates `p`, the probability that all
locations of `T` are bad is at most the product over `T` of the sums, over the sets `S` of `t + 1`
locations of the exRec (truncated at the links whose consumer lies in `T`), of `∏ l ∈ S, p l`. -/
theorem sum_superset_bad_le {t : ℕ} {w : Finset (Site Lk Le Lg) → ℝ}
    {p : Site Lk Le Lg → ℝ} (h : IsLocalStochastic w p) (T : Finset Loc) :
    ∑ Φ with T ⊆ W.bad t Φ, w Φ ≤
      ∏ j ∈ T, ∑ S ∈ (W.exRec j fun k => decide (W.prod k = j ∧ W.cons k ∈ T)).powersetCard
        (t + 1), ∏ l ∈ S, p l :=
  h.sum_le_prod_of_disjoint_witness T _ _ fun Φ hΦ => W.exists_disjoint_witness Φ hΦ

/-- **Uniform rates** (Gottesman, eqs. (14.29) and (14.49)): if every location is faulty with
rate at most `q` and every exRec has at most `A` locations, all locations of `T` are bad with
probability at most `(A.choose (t + 1) * q ^ (t + 1)) ^ #T`. -/
theorem sum_superset_bad_le_choose {t A : ℕ} {w : Finset (Site Lk Le Lg) → ℝ} {q : ℝ}
    (hq : 0 ≤ q) (h : IsLocalStochastic w fun _ => q)
    (hA : ∀ j cut, (W.exRec (Le := Le) (Lg := Lg) j cut).card ≤ A) (T : Finset Loc) :
    ∑ Φ with T ⊆ W.bad t Φ, w Φ ≤ ((A.choose (t + 1) : ℝ) * q ^ (t + 1)) ^ T.card := by
  refine (W.sum_superset_bad_le h T).trans ?_
  rw [← prod_const]
  refine Finset.prod_le_prod₀ (fun j _ => sum_nonneg fun S _ => prod_nonneg fun _ _ => hq)
    fun j _ => ?_
  rw [StripExRec.sum_powersetCard_prod_const]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose _ (hA _ _))
    (pow_nonneg hq _)

end Fintype

/-! ### Counting the faults of a branch inside an exRec -/

/-- **The faults of the gadgets of an exRec fit in its faulty locations.** If the EC gadgets of
the links `Ks` and the gadget of `j` lie in the exRec of `j` (truncated by `cut`), and their faulty
locations `s k` and `A` lie in the fault path, the number of these locations is at most the number
of faults of the fault path in the exRec. -/
theorem sum_card_le_card_faultsIn {Φ : Finset (Site Lk Le Lg)} {j : Loc} {cut : Lk → Bool}
    (Ks : Finset Lk) (s : Lk → Finset Le) (A : Finset (Lg j))
    (hK : ∀ k ∈ Ks, W.cons k = j ∨ (W.prod k = j ∧ cut k = false))
    (hs : ∀ k ∈ Ks, ∀ a ∈ s k, (Site.ec k a : Site Lk Le Lg) ∈ Φ)
    (hA : ∀ a ∈ A, (Site.gad j a : Site Lk Le Lg) ∈ Φ) :
    ∑ k ∈ Ks, (s k).card + A.card ≤ (W.faultsIn Φ j cut).card := by
  classical
  have hdisj : Disjoint ((Ks.sigma fun k => s k).map ⟨fun p => (Site.ec p.1 p.2 : Site Lk Le Lg),
      fun p q h => by
        obtain ⟨h1, h2⟩ := Site.ec_injective2 h
        exact Sigma.ext h1 (heq_of_eq h2)⟩) (A.map ⟨Site.gad j, Site.gad_injective j⟩) := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨p, -, rfl⟩ := mem_map.mp hx
    obtain ⟨a, -, ha⟩ := mem_map.mp hx'
    exact Site.ec_ne_gad _ _ _ _ ha.symm
  rw [← card_sigma, ← card_map ⟨fun p => (Site.ec p.1 p.2 : Site Lk Le Lg), fun p q h => by
        obtain ⟨h1, h2⟩ := Site.ec_injective2 h
        exact Sigma.ext h1 (heq_of_eq h2)⟩, ← card_map ⟨Site.gad j, Site.gad_injective j⟩ (s := A),
    ← card_union_of_disjoint hdisj]
  refine card_le_card fun x hx => ?_
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨⟨k, a⟩, hp, rfl⟩ := mem_map.mp hx
    obtain ⟨hk, ha⟩ := mem_sigma.mp hp
    exact mem_filter.mpr ⟨hs k hk a ha, (W.inExRec_ec j cut k a).mpr (hK k hk)⟩
  · obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    exact mem_filter.mpr ⟨hA a ha, (W.inExRec_gad j cut j a).mpr rfl⟩

end Wiring

end DagExRec

/-! ### Two-block gate gadgets and their extended rectangles -/

namespace PauliFrame

section PairGadget

variable {ι : Type*} [Fintype ι] {Φ : Type*}

/-- A gate gadget on two code blocks in the Pauli-frame model (Gottesman, Definition 10.9 for a
two-block gate): the output frames as a function of the input frames and of the branch, and the
number of faults. -/
structure PairGadget (ι Φ : Type*) [Fintype ι] where
  /-- The Pauli frames of the two output blocks. -/
  out : Symp ι F2 × Symp ι F2 → Φ → Symp ι F2 × Symp ι F2
  /-- The number of faulty locations. -/
  faults : Φ → ℕ

/-- **GPP for a two-block gate gadget** (Gottesman, Definition 10.10): inputs passing the
`r₁`- and `r₂`-filters leave a gadget with `s` faults with both outputs passing the
`(r₁ + r₂ + s)`-filter, when `r₁ + r₂ + s ≤ t` (the errors of both inputs may spread to both
outputs, as through a transversal `CNOT`). -/
def PairGadget.IsGPP (G : PairGadget ι Φ) (V : Submodule F2 (Symp ι F2)) (t : ℕ) : Prop :=
  ∀ (r₁ r₂ : ℕ) (e : Symp ι F2 × Symp ι F2) (φ : Φ), PassesFilter V r₁ e.1 →
    PassesFilter V r₂ e.2 → r₁ + r₂ + G.faults φ ≤ t →
      PassesFilter V (r₁ + r₂ + G.faults φ) (G.out e φ).1 ∧
        PassesFilter V (r₁ + r₂ + G.faults φ) (G.out e φ).2

/-- **GCP for a two-block gate gadget** (Gottesman, Definition 10.11) for a logical two-block gate
acting on pairs of logical frames by `w`: inputs at most `r₁` and `r₂` errors away from the
logical frames `l.1` and `l.2` leave a gadget with `s` faults, `r₁ + r₂ + s ≤ t`, decoding to
`w l`. -/
def PairGadget.IsGCP (G : PairGadget ι Φ) (V : Submodule F2 (Symp ι F2)) (t : ℕ)
    (w : Symp ι F2 × Symp ι F2 → Symp ι F2 × Symp ι F2) : Prop :=
  ∀ (r₁ r₂ : ℕ) (e l : Symp ι F2 × Symp ι F2) (φ : Φ), l.1 ∈ Symp.dual V → l.2 ∈ Symp.dual V →
    Decodes V r₁ e.1 l.1 → Decodes V r₂ e.2 l.2 → r₁ + r₂ + G.faults φ ≤ t →
      Decodes V t (G.out e φ).1 (w l).1 ∧ Decodes V t (G.out e φ).2 (w l).2

/-- A fault-tolerant two-block gate gadget: GPP and GCP. -/
structure PairGadget.IsFTGate (G : PairGadget ι Φ) (V : Submodule F2 (Symp ι F2)) (t : ℕ)
    (w : Symp ι F2 × Symp ι F2 → Symp ι F2 × Symp ι F2) : Prop where
  gpp : G.IsGPP V t
  gcp : G.IsGCP V t w

/-- The additive map `w` on pairs of frames is the action of a logical two-block operation: it
keeps pairs of stabilizers and pairs of normalizer elements. -/
structure IsPairFrameAction (V : Submodule F2 (Symp ι F2))
    (w : Symp ι F2 × Symp ι F2 →+ Symp ι F2 × Symp ι F2) : Prop where
  map_mem : ∀ v : Symp ι F2 × Symp ι F2, v.1 ∈ V → v.2 ∈ V → (w v).1 ∈ V ∧ (w v).2 ∈ V
  map_dual : ∀ v : Symp ι F2 × Symp ι F2, v.1 ∈ Symp.dual V → v.2 ∈ Symp.dual V →
    (w v).1 ∈ Symp.dual V ∧ (w v).2 ∈ Symp.dual V

variable {V : Submodule F2 (Symp ι F2)} {t : ℕ}

/-- GPP and GCP together give an exact error count: the outputs are at most `r₁ + r₂ + s` errors
away from `w l`. -/
theorem PairGadget.IsFTGate.decodes {G : PairGadget ι Φ}
    {w : Symp ι F2 × Symp ι F2 →+ Symp ι F2 × Symp ι F2} (hG : G.IsFTGate V t w)
    (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1)) (hw : IsPairFrameAction V w)
    {r₁ r₂ : ℕ} {e l : Symp ι F2 × Symp ι F2} {φ : Φ} (hl₁ : l.1 ∈ Symp.dual V)
    (hl₂ : l.2 ∈ Symp.dual V) (h₁ : Decodes V r₁ e.1 l.1) (h₂ : Decodes V r₂ e.2 l.2)
    (hrs : r₁ + r₂ + G.faults φ ≤ t) :
    Decodes V (r₁ + r₂ + G.faults φ) (G.out e φ).1 (w l).1 ∧
      Decodes V (r₁ + r₂ + G.faults φ) (G.out e φ).2 (w l).2 := by
  obtain ⟨c₁, c₂⟩ := hG.gcp r₁ r₂ e l φ hl₁ hl₂ h₁ h₂ hrs
  obtain ⟨p₁, p₂⟩ := hG.gpp r₁ r₂ e φ (h₁.passesFilter hV hl₁) (h₂.passesFilter hV hl₂) hrs
  have hwl := hw.map_dual l hl₁ hl₂
  exact ⟨c₁.sharpen hV hd hwl.1 hrs p₁, c₂.sharpen hV hd hwl.2 hrs p₂⟩

/-- Pairs of frames congruent modulo `V` blockwise have images congruent modulo `V`. -/
theorem IsPairFrameAction.add_mem {w : Symp ι F2 × Symp ι F2 →+ Symp ι F2 × Symp ι F2}
    (hw : IsPairFrameAction V w) {a b : Symp ι F2 × Symp ι F2} (h₁ : a.1 + b.1 ∈ V)
    (h₂ : a.2 + b.2 ∈ V) : (w a).1 + (w b).1 ∈ V ∧ (w a).2 + (w b).2 ∈ V := by
  have h := hw.map_mem (a + b) h₁ h₂
  rw [map_add] at h
  exact h

/-- An EC gadget that is present unless `c` holds: the trailing EC of one output block of a
(possibly truncated) exRec. -/
def ECGadget.optOut {Φe : Type*} (E : ECGadget ι Φe) (c : Bool) (e : Symp ι F2) (φ : Φe) :
    Symp ι F2 :=
  if c then e else E.out e φ

/-- The faults of a trailing EC gadget that is present unless `c` holds. -/
def ECGadget.optFaults {Φe : Type*} (E : ECGadget ι Φe) (c : Bool) (φ : Φe) : ℕ :=
  if c then 0 else E.faults φ

variable {κ : Type*} {M : κ → Symp ι F2} {δ : (κ → F2) → Symp ι F2}

/-- **A trailing EC, present or removed, before the ideal decoder.** If the frame `e` is at most
`r` errors away from the logical frame `l` and `r` plus the faults of the trailing EC (none when
it is removed) is at most `t`, the ideal decoder after it returns `l`. -/
theorem DecoderSpec.optOut_add_mem {Φe : Type*} (hD : DecoderSpec M δ V t) {E : ECGadget ι Φe}
    (hE : E.IsFTEC V t) (c : Bool) {r : ℕ} {e l : Symp ι F2} (φ : Φe) (hl : l ∈ Symp.dual V)
    (h : Decodes V r e l) (hrs : r + E.optFaults c φ ≤ t) :
    idealDec M δ (E.optOut c e φ) + l ∈ V := by
  cases c with
  | true =>
    change r + 0 ≤ t at hrs
    exact hD.idealDec_add_mem (by omega) hl h
  | false =>
    change r + E.faults φ ≤ t at hrs
    exact hD.idealDec_add_mem (by omega) hl (hE.decodes hD.iso hD.dist hl h hrs)

variable {Φ₁ Φ₂ Φg : Type*}

/-- The branch of a two-block gate exRec: the branches of the two leading EC gadgets, of the gate
gadget and of the two trailing EC gadgets. -/
structure PairExRecBranch (Φ₁ Φg Φ₂ : Type*) where
  /-- The leading EC of the first block. -/
  lead₁ : Φ₁
  /-- The leading EC of the second block. -/
  lead₂ : Φ₁
  /-- The gate gadget. -/
  gate : Φg
  /-- The trailing EC of the first block. -/
  trail₁ : Φ₂
  /-- The trailing EC of the second block. -/
  trail₂ : Φ₂

/-- The frames entering the gate gadget of a two-block exRec: the outputs of the leading ECs. -/
def PairExRecBranch.leadOut (φ : PairExRecBranch Φ₁ Φg Φ₂) (E₁ : ECGadget ι Φ₁)
    (e : Symp ι F2 × Symp ι F2) : Symp ι F2 × Symp ι F2 :=
  (E₁.out e.1 φ.lead₁, E₁.out e.2 φ.lead₂)

/-- **The two-block gate exRec** (Gottesman, Definitions 14.2 and 14.3, Figure 14.1): two leading
EC gadgets, the two-block gate gadget and two trailing EC gadgets; the trailing EC of block `i` is
removed when `c.i` holds (a truncated exRec with one or no trailing EC). -/
def PairGadget.exRecOut (E₁ : ECGadget ι Φ₁) (G : PairGadget ι Φg) (E₂ : ECGadget ι Φ₂)
    (c : Bool × Bool) (e : Symp ι F2 × Symp ι F2) (φ : PairExRecBranch Φ₁ Φg Φ₂) :
    Symp ι F2 × Symp ι F2 :=
  (E₂.optOut c.1 (G.out (φ.leadOut E₁ e) φ.gate).1 φ.trail₁,
    E₂.optOut c.2 (G.out (φ.leadOut E₁ e) φ.gate).2 φ.trail₂)

/-- The faults of a (possibly truncated) two-block gate exRec. A branch is *good*
(Definition 14.4) when it has at most `t` faults. -/
def PairGadget.exRecFaults (E₁ : ECGadget ι Φ₁) (G : PairGadget ι Φg) (E₂ : ECGadget ι Φ₂)
    (c : Bool × Bool) (φ : PairExRecBranch Φ₁ Φg Φ₂) : ℕ :=
  E₁.faults φ.lead₁ + E₁.faults φ.lead₂ + G.faults φ.gate + E₂.optFaults c.1 φ.trail₁ +
    E₂.optFaults c.2 φ.trail₂

variable (M δ V) in
/-- **Correctness of a two-block gate exRec** (Gottesman, Definition 14.5, eq. (14.2), and
Definition 14.6, eqs. (14.6) and (14.7), for the truncated ones): for every input, the ideal
decoders after the (truncated) exRec give the ideal two-block gate `w` applied to the ideal
decoders after the leading ECs, modulo the stabilizer on each block. -/
def PairGadget.ExRecCorrect (w : Symp ι F2 × Symp ι F2 → Symp ι F2 × Symp ι F2)
    (E₁ : ECGadget ι Φ₁) (G : PairGadget ι Φg) (E₂ : ECGadget ι Φ₂) (c : Bool × Bool)
    (φ : PairExRecBranch Φ₁ Φg Φ₂) : Prop :=
  ∀ e : Symp ι F2 × Symp ι F2,
    idealDec M δ (G.exRecOut E₁ E₂ c e φ).1 +
        (w (idealDec M δ (φ.leadOut E₁ e).1, idealDec M δ (φ.leadOut E₁ e).2)).1 ∈ V ∧
      idealDec M δ (G.exRecOut E₁ E₂ c e φ).2 +
        (w (idealDec M δ (φ.leadOut E₁ e).1, idealDec M δ (φ.leadOut E₁ e).2)).2 ∈ V

/-- **Theorem 14.1 for two-block gate exRecs**, truncated or not. A good exRec (at most `t` faults
in the two leading ECs, the gate gadget and the trailing ECs that are present) is correct: ECRP of
the leading ECs, GPP and GCP of the gate gadget, and ECRP and ECCP of the trailing ECs (Gottesman,
Theorem 14.1, the multi-block case of eqs. (14.9)–(14.14), and directly for the truncated
exRecs of eqs. (14.6) and (14.7)). -/
theorem PairGadget.exRecCorrect_of_good (hD : DecoderSpec M δ V t) {E₁ : ECGadget ι Φ₁}
    {G : PairGadget ι Φg} {E₂ : ECGadget ι Φ₂}
    {w : Symp ι F2 × Symp ι F2 →+ Symp ι F2 × Symp ι F2} (hE₁ : E₁.IsFTEC V t)
    (hG : G.IsFTGate V t w) (hw : IsPairFrameAction V w) (hE₂ : E₂.IsFTEC V t) (c : Bool × Bool)
    {φ : PairExRecBranch Φ₁ Φg Φ₂} (hgood : G.exRecFaults E₁ E₂ c φ ≤ t) :
    PairGadget.ExRecCorrect V M δ w E₁ G E₂ c φ := by
  intro e
  unfold exRecFaults at hgood
  obtain ⟨l₁, hl₁, hdec₁, hlD₁⟩ := hD.exists_lead hE₁ e.1 φ.lead₁ (by omega)
  obtain ⟨l₂, hl₂, hdec₂, hlD₂⟩ := hD.exists_lead hE₁ e.2 φ.lead₂ (by omega)
  obtain ⟨hg₁, hg₂⟩ := hG.decodes hD.iso hD.dist hw (e := φ.leadOut E₁ e) (l := (l₁, l₂))
    (φ := φ.gate) hl₁ hl₂ hdec₁ hdec₂ (by omega)
  have hwl := hw.map_dual (l₁, l₂) hl₁ hl₂
  have hout₁ := hD.optOut_add_mem hE₂ c.1 φ.trail₁ hwl.1 hg₁ (by omega)
  have hout₂ := hD.optOut_add_mem hE₂ c.2 φ.trail₂ hwl.2 hg₂ (by omega)
  have hin := hw.add_mem (a := (idealDec M δ (φ.leadOut E₁ e).1,
    idealDec M δ (φ.leadOut E₁ e).2)) (b := (l₁, l₂)) hlD₁ hlD₂
  exact ⟨add_mem_of_add_mem_of_add_mem hout₁ hin.1, add_mem_of_add_mem_of_add_mem hout₂ hin.2⟩

/-- **Theorem 14.1 for one-block gate exRecs with an optional trailing EC**: the exRec of
`GateGadget.exRecCorrect_of_good` when the trailing EC is present, the truncated exRec of
`GateGadget.truncCorrect_of_good` when it is removed. -/
theorem GateGadget.optCorrect_of_good (hD : DecoderSpec M δ V t) {E₁ : ECGadget ι Φ₁}
    {G : GateGadget ι Φg} {E₂ : ECGadget ι Φ₂} {w : Symp ι F2 →+ Symp ι F2}
    (hE₁ : E₁.IsFTEC V t) (hG : G.IsFTGate V t w) (hw : IsFrameAction V w)
    (hE₂ : E₂.IsFTEC V t) (c : Bool) (e : Symp ι F2) (φ₁ : Φ₁) (φg : Φg) (φ₂ : Φ₂)
    (hgood : E₁.faults φ₁ + G.faults φg + E₂.optFaults c φ₂ ≤ t) :
    idealDec M δ (E₂.optOut c (G.out (E₁.out e φ₁) φg) φ₂) + w (idealDec M δ (E₁.out e φ₁)) ∈
      V := by
  obtain ⟨l, hl, hdec, hlD⟩ := hD.exists_lead hE₁ e φ₁ (by omega)
  have hg := hG.decodes hD.iso hD.dist hw.map_dual (φ := φg) hl hdec (by omega)
  have hout := hD.optOut_add_mem hE₂ c φ₂ (hw.map_dual l hl) hg (by omega)
  have hin : w (idealDec M δ (E₁.out e φ₁)) + w l ∈ V := by
    rw [← map_add]
    exact hw.map_mem _ hlD
  exact add_mem_of_add_mem_of_add_mem hout hin

/-- **Theorem 14.1 for preparation exRecs with an optional trailing EC.** -/
theorem PrepGadget.optCorrect_of_good {Φp : Type*} (hD : DecoderSpec M δ V t)
    {T : Submodule F2 (Symp ι F2)} (hVT : V ≤ T) (hT : T ≤ Symp.dual V) {P : PrepGadget ι Φp}
    {E₂ : ECGadget ι Φ₂} (hP : P.IsPPP V t) (hC : P.IsPCP T t) (hE₂ : E₂.IsFTEC V t) (c : Bool)
    (φp : Φp) (φ₂ : Φ₂) (hgood : P.faults φp + E₂.optFaults c φ₂ ≤ t) :
    idealDec M δ (E₂.optOut c (P.out φp) φ₂) ∈ T := by
  obtain ⟨τ, hτ, hdec⟩ := hD.exists_prep hVT hT hP hC φp (by
    have : 0 ≤ E₂.optFaults c φ₂ := Nat.zero_le _
    omega)
  have hout := hD.optOut_add_mem hE₂ c φ₂ (hT hτ) hdec hgood
  have : idealDec M δ (E₂.optOut c (P.out φp) φ₂) =
      (idealDec M δ (E₂.optOut c (P.out φp) φ₂) + τ) + τ := by f2_abel
  rw [this]
  exact T.add_mem (hVT hout) hτ

end PairGadget

/-! ### The transversal `CNOT` of a CSS code -/

section TransversalCNOT

variable {ι : Type*}

/-- The transversal `CNOT` from the first block to the second on pairs of Pauli frames, as an
additive map. -/
def cnotHom : Symp ι F2 × Symp ι F2 →+ Symp ι F2 × Symp ι F2 where
  toFun p := cnotFrame p.1 p.2
  map_zero' := Prod.ext (by simp [cnotFrame]) (by simp [cnotFrame])
  map_add' p q := cnotFrame_add _ _ _ _

theorem cnotHom_apply (p : Symp ι F2 × Symp ι F2) :
    cnotHom p = (p.1 + Symp.mk 0 (Symp.z p.2), p.2 + Symp.mk (Symp.x p.1) 0) :=
  rfl

/-- **The transversal `CNOT` is a logical two-block operation of every CSS code**: it keeps pairs
of stabilizers and pairs of normalizer elements. -/
theorem isPairFrameAction_cnotHom [Fintype ι] (C : CSSCode ι) :
    IsPairFrameAction C.toStabCode.hat (cnotHom (ι := ι)) := by
  refine ⟨fun v h₁ h₂ => ?_, fun v h₁ h₂ => ?_⟩
  · obtain ⟨h₁x, h₁z⟩ := CSSCode.mem_hat_toStabCode.1 h₁
    obtain ⟨h₂x, h₂z⟩ := CSSCode.mem_hat_toStabCode.1 h₂
    refine ⟨CSSCode.mem_hat_toStabCode.2 ⟨?_, ?_⟩, CSSCode.mem_hat_toStabCode.2 ⟨?_, ?_⟩⟩
    · simpa [cnotHom_apply] using h₁x
    · simpa [cnotHom_apply] using C.C_Z.add_mem h₁z h₂z
    · simpa [cnotHom_apply] using C.C_X.add_mem h₂x h₁x
    · simpa [cnotHom_apply] using h₂z
  · obtain ⟨h₁x, h₁z⟩ := CSSCode.mem_dual_hat_toStabCode.1 h₁
    obtain ⟨h₂x, h₂z⟩ := CSSCode.mem_dual_hat_toStabCode.1 h₂
    refine ⟨CSSCode.mem_dual_hat_toStabCode.2 ⟨?_, ?_⟩,
      CSSCode.mem_dual_hat_toStabCode.2 ⟨?_, ?_⟩⟩
    · simpa [cnotHom_apply] using h₁x
    · simpa [cnotHom_apply] using C.C_X.dual.add_mem h₁z h₂z
    · simpa [cnotHom_apply] using C.C_Z.dual.add_mem h₂x h₁x
    · simpa [cnotHom_apply] using h₂z

/-- A transversal `CNOT` spreads at most `wt f₁ + wt f₂` errors to the first block. -/
theorem weight_cnotHom_fst_le [Fintype ι] (f : Symp ι F2 × Symp ι F2) :
    Symp.weight (cnotHom f).1 ≤ Symp.weight f.1 + Symp.weight f.2 :=
  (Symp.weight_add_le _ _).trans (Nat.add_le_add_left (weight_mk_zero_z_le f.2) _)

/-- A transversal `CNOT` spreads at most `wt f₁ + wt f₂` errors to the second block. -/
theorem weight_cnotHom_snd_le [Fintype ι] (f : Symp ι F2 × Symp ι F2) :
    Symp.weight (cnotHom f).2 ≤ Symp.weight f.1 + Symp.weight f.2 :=
  (Symp.weight_add_le _ _).trans (by
    have := weight_mk_x_zero_le f.1
    omega)

variable [Fintype ι] [DecidableEq ι]

/-- **The transversal `CNOT` gadget** (Gottesman, Section 11.1.1): the transversal `CNOT` of two
blocks followed by the Pauli faults `φ` of its gates, one fault location per pair of qubits. -/
def transversalCNOT : PairGadget ι (Symp ι F2 × Symp ι F2) where
  out e φ := cnotHom e + φ
  faults φ := gateCount φ.1 φ.2

theorem weight_fst_le_gateCount (φ : Symp ι F2 × Symp ι F2) :
    Symp.weight φ.1 ≤ gateCount φ.1 φ.2 :=
  card_le_card subset_union_left

theorem weight_snd_le_gateCount (φ : Symp ι F2 × Symp ι F2) :
    Symp.weight φ.2 ≤ gateCount φ.1 φ.2 :=
  card_le_card subset_union_right

/-- The faults of the transversal `CNOT` sit on the pairs of qubits whose gate is faulty. -/
def transversalCNOTLocated : Located (transversalCNOT (ι := ι)).faults ι where
  supp φ := Symp.support φ.1 ∪ Symp.support φ.2
  faults_le _ := le_rfl

/-- **The transversal `CNOT` gadget is fault tolerant** (GPP and GCP for the logical `CNOT`) for
every CSS code: an error on one input spreads to at most one qubit of each output block. -/
theorem transversalCNOT_isFTGate (C : CSSCode ι) (t : ℕ) :
    (transversalCNOT (ι := ι)).IsFTGate C.toStabCode.hat t cnotHom := by
  have hw := isPairFrameAction_cnotHom C
  have key : ∀ (e f : Symp ι F2 × Symp ι F2) (φ : Symp ι F2 × Symp ι F2),
      transversalCNOT.out e φ + (cnotHom f + φ) = cnotHom (e + f) := by
    intro e f φ
    change cnotHom e + φ + (cnotHom f + φ) = _
    rw [map_add]
    f2_abel
  have hwt₁ : ∀ (f φ : Symp ι F2 × Symp ι F2),
      Symp.weight (cnotHom f + φ).1 ≤ Symp.weight f.1 + Symp.weight f.2 + gateCount φ.1 φ.2 :=
    fun f φ => (Symp.weight_add_le _ _).trans
      (Nat.add_le_add (weight_cnotHom_fst_le f) (weight_fst_le_gateCount φ))
  have hwt₂ : ∀ (f φ : Symp ι F2 × Symp ι F2),
      Symp.weight (cnotHom f + φ).2 ≤ Symp.weight f.1 + Symp.weight f.2 + gateCount φ.1 φ.2 :=
    fun f φ => (Symp.weight_add_le _ _).trans
      (Nat.add_le_add (weight_cnotHom_snd_le f) (weight_snd_le_gateCount φ))
  refine ⟨fun r₁ r₂ e φ h₁ h₂ _ => ?_, fun r₁ r₂ e l φ _ _ h₁ h₂ hrs => ?_⟩
  · obtain ⟨f₁, hf₁, hm₁⟩ := h₁
    obtain ⟨f₂, hf₂, hm₂⟩ := h₂
    have hN := hw.map_dual (e + (f₁, f₂)) hm₁ hm₂
    rw [← key e (f₁, f₂) φ] at hN
    have w₁ := hwt₁ (f₁, f₂) φ
    have w₂ := hwt₂ (f₁, f₂) φ
    change Symp.weight f₁ ≤ r₁ at hf₁
    exact ⟨⟨_, by change _ ≤ r₁ + r₂ + gateCount φ.1 φ.2; dsimp only at w₁; omega, hN.1⟩,
      ⟨_, by change _ ≤ r₁ + r₂ + gateCount φ.1 φ.2; dsimp only at w₂; omega, hN.2⟩⟩
  · obtain ⟨f₁, hf₁, hm₁⟩ := h₁
    obtain ⟨f₂, hf₂, hm₂⟩ := h₂
    have hV := hw.map_mem (e + (f₁, f₂) + l) hm₁ hm₂
    rw [map_add, ← key e (f₁, f₂) φ] at hV
    have w₁ := hwt₁ (f₁, f₂) φ
    have w₂ := hwt₂ (f₁, f₂) φ
    change r₁ + r₂ + gateCount φ.1 φ.2 ≤ t at hrs
    dsimp only at w₁ w₂
    exact ⟨⟨_, by omega, hV.1⟩, ⟨_, by omega, hV.2⟩⟩

end TransversalCNOT

end PauliFrame
