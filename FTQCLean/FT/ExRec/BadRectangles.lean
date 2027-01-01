/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.LocalStochastic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Bad extended rectangles, truncation and their probability, for every `t`

This file contains the combinatorial half of Gottesman's level reduction (Sections 14.2, 14.5 and
14.6.1) for the fault-tolerant simulation `FT(C)` (Definition 10.6) of a circuit `C` made of
one-block locations: a preparation, `n` gate or wait locations and a measurement, in this order.
Such a `C` is the circuit of one code block; it is the shape of every circuit built from the
one-block gadgets of `PauliFrame.FTProtocol`. The code corrects `t` errors, for an arbitrary `t`;
the `t = 1` versions for the 7-qubit code are `FTQCLean.FT.Threshold.Reduction.ExRecStrip` and
`FTQCLean.FT.Threshold.Reduction.ExRecWiring`.

## The model

The locations of `C` are the vertices `Fin (n + 2)`: `0` is the preparation, `i + 1` is the gate
`i < n`, and `n + 1` is the measurement. In `FT(C)` every vertex is replaced by its gadget and an EC
gadget is placed on each of the `n + 1` links `k` between the vertices `k` and `k + 1`. A physical
location of `FT(C)` (`StripExRec.Site`) is a location of the EC gadget of a link (of type `Le`), of
the preparation gadget (`Lp`), of the gadget of gate `i` (`Lg i`) or of the measurement gadget
(`Lm`).

The **exRec** of the vertex `j` (Definition 14.2) consists of its leading EC (link `j - 1`), its
gadget and its trailing EC (link `j`); it is **truncated** (Definition 14.3) when the trailing EC
is removed: `StripExRec.exRec j cut`. **Procedure 14.1** decides truncation and badness together,
from the measurement backwards: the exRec of `j` is truncated exactly when the exRec of `j + 1` is
bad, and it is bad when it contains at least `t + 1` faults of the fault path (Definition 14.4):
`StripExRec.bad t Φ`.

## Main definitions

* `StripExRec.Site`: the locations of `FT(C)`.
* `StripExRec.exRec`: the (truncated) extended rectangle of a vertex.
* `StripExRec.badBy`, `StripExRec.cutBy`: the bad vertices and the truncations of Procedure 14.1
  for an arbitrary criterion of badness (number of faults, or malignancy).
* `StripExRec.bad`, `StripExRec.cutOf`: the same for the criterion of Definition 14.4.

## Main statements

* `StripExRec.mem_badBy_iff`, `StripExRec.mem_bad_iff`: the flag rule of Procedure 14.1.
* `StripExRec.exists_disjoint_witnessBy`: disjoint witnesses for an arbitrary criterion.
* `StripExRec.cutOf_eq_true_iff`: an exRec is truncated exactly when the next one is bad.
* `StripExRec.disjoint_exRec_of_mem_bad`: the (truncated) exRecs of distinct bad vertices are
  disjoint, which is what truncation is for (Section 14.4.1).
* `StripExRec.exists_disjoint_witness`: every family `T` of bad vertices has pairwise disjoint
  witnesses of `t + 1` faults, each in the exRec of its vertex, truncated when its successor is in
  `T` ("known to be truncated", proof of Theorem 14.6, eq. (14.43)).
* `StripExRec.sum_superset_bad_le`, `StripExRec.sum_superset_bad_le_choose`: under local
  stochastic noise the probability that all vertices of `T` are bad is at most the product of the
  bounds (14.28) on single exRecs, and `∏ (A.choose (t + 1) * q ^ (t + 1))` for exRecs of at most
  `A` locations (eqs. (14.29), (14.44)–(14.49)).
* `StripExRec.card_exRec_le`: the size of an exRec from the sizes of the gadgets.
* `StripExRec.bad_eq_empty`: if every exRec has at most `t` faults, no vertex is bad.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.6, 14.2–14.4, Sections 14.4.1, 14.5.1, Procedure 14.1 and the
proof of Theorem 14.6 (eqs. (14.43)–(14.49)).
-/

open Finset

namespace StripExRec

variable {n : ℕ} {Le Lp Lm : Type*} {Lg : Fin n → Type*}

/-- The locations of the fault-tolerant simulation of a one-block circuit with `n` gate locations:
locations of the EC gadget on each of the `n + 1` links, of the preparation gadget, of the gadget
of each gate, and of the measurement gadget. -/
abbrev Site (n : ℕ) (Le Lp Lm : Type*) (Lg : Fin n → Type*) : Type _ :=
  (Fin (n + 1) × Le) ⊕ (Lp ⊕ ((Σ i, Lg i) ⊕ Lm))

/-- The location `a` of the EC gadget on the link `k`. -/
def Site.ec (k : Fin (n + 1)) (a : Le) : Site n Le Lp Lm Lg :=
  Sum.inl (k, a)

/-- The location `a` of the preparation gadget. -/
def Site.prep (a : Lp) : Site n Le Lp Lm Lg :=
  Sum.inr (Sum.inl a)

/-- The location `a` of the gadget of gate `i`. -/
def Site.gate (i : Fin n) (a : Lg i) : Site n Le Lp Lm Lg :=
  Sum.inr (Sum.inr (Sum.inl ⟨i, a⟩))

/-- The location `a` of the measurement gadget. -/
def Site.meas (a : Lm) : Site n Le Lp Lm Lg :=
  Sum.inr (Sum.inr (Sum.inr a))

theorem Site.ec_injective (k : Fin (n + 1)) :
    Function.Injective (Site.ec (Lp := Lp) (Lm := Lm) (Lg := Lg) k : Le → _) :=
  fun _ _ h => (Prod.ext_iff.mp (Sum.inl_injective h)).2

theorem Site.prep_injective : Function.Injective (Site.prep (n := n) (Le := Le) (Lm := Lm)
    (Lg := Lg) : Lp → _) :=
  fun _ _ h => Sum.inl_injective (Sum.inr_injective h)

theorem Site.gate_injective (i : Fin n) :
    Function.Injective (Site.gate (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) i) :=
  fun _ _ h => eq_of_heq (Sigma.mk.inj (Sum.inl_injective (Sum.inr_injective
    (Sum.inr_injective h)))).2

theorem Site.meas_injective : Function.Injective (Site.meas (n := n) (Le := Le) (Lp := Lp)
    (Lg := Lg) : Lm → _) :=
  fun _ _ h => Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h))

/-- The EC locations of the link `k`, as an embedding. -/
def ecEmb (k : Fin (n + 1)) : Le ↪ Site n Le Lp Lm Lg :=
  ⟨Site.ec k, Site.ec_injective k⟩

/-- The locations of the preparation gadget, as an embedding. -/
def prepEmb : Lp ↪ Site n Le Lp Lm Lg :=
  ⟨Site.prep, Site.prep_injective⟩

/-- The locations of the gadget of gate `i`, as an embedding. -/
def gateEmb (i : Fin n) : Lg i ↪ Site n Le Lp Lm Lg :=
  ⟨Site.gate i, Site.gate_injective i⟩

/-- The locations of the measurement gadget, as an embedding. -/
def measEmb : Lm ↪ Site n Le Lp Lm Lg :=
  ⟨Site.meas, Site.meas_injective⟩

/-- Membership in the exRec of the vertex `j`, truncated when `cut` holds: the leading EC on the
link `j - 1`, the trailing EC on the link `j` unless `cut`, and the gadget of `j` (the preparation
for `j = 0`, the gate `j - 1` for `0 < j ≤ n`, the measurement for `j = n + 1`). -/
def inExRec (j : Fin (n + 2)) (cut : Bool) : Site n Le Lp Lm Lg → Bool
  | Sum.inl (k, _) => decide (j.val = k.val + 1) || (decide (j.val = k.val) && !cut)
  | Sum.inr (Sum.inl _) => decide (j.val = 0)
  | Sum.inr (Sum.inr (Sum.inl ⟨i, _⟩)) => decide (j.val = i.val + 1)
  | Sum.inr (Sum.inr (Sum.inr _)) => decide (j.val = n + 1)

@[simp]
theorem inExRec_ec (j : Fin (n + 2)) (cut : Bool) (k : Fin (n + 1)) (a : Le) :
    inExRec (Lp := Lp) (Lm := Lm) (Lg := Lg) j cut (Site.ec k a) = true ↔
      j.val = k.val + 1 ∨ (j.val = k.val ∧ cut = false) := by
  simp [inExRec, Site.ec]

@[simp]
theorem inExRec_prep (j : Fin (n + 2)) (cut : Bool) (a : Lp) :
    inExRec (Le := Le) (Lm := Lm) (Lg := Lg) j cut (Site.prep a) = true ↔ j.val = 0 := by
  simp [inExRec, Site.prep]

@[simp]
theorem inExRec_gate (j : Fin (n + 2)) (cut : Bool) (i : Fin n) (a : Lg i) :
    inExRec (Le := Le) (Lp := Lp) (Lm := Lm) j cut (Site.gate i a) = true ↔
      j.val = i.val + 1 := by
  simp [inExRec, Site.gate]

@[simp]
theorem inExRec_meas (j : Fin (n + 2)) (cut : Bool) (a : Lm) :
    inExRec (Le := Le) (Lp := Lp) (Lg := Lg) j cut (Site.meas a) = true ↔ j.val = n + 1 := by
  simp [inExRec, Site.meas]

/-- A truncated exRec is part of the untruncated one. -/
theorem inExRec_mono {j : Fin (n + 2)} {cut : Bool} {x : Site n Le Lp Lm Lg}
    (h : inExRec j cut x = true) : inExRec j false x = true := by
  rcases x with ⟨k, a⟩ | a | ⟨i, a⟩ | a
  · have h' := (inExRec_ec j cut k a).mp h
    exact (inExRec_ec j false k a).mpr (h'.imp_right fun h => ⟨h.1, rfl⟩)
  · exact h
  · exact h
  · exact h

/-- Truncation only removes locations: an exRec truncated by `cut` is contained in the exRec
truncated by any `cut' ≤ cut`. -/
theorem inExRec_anti {j : Fin (n + 2)} {cut cut' : Bool} (hcut : cut' = true → cut = true)
    {x : Site n Le Lp Lm Lg} (h : inExRec j cut x = true) : inExRec j cut' x = true := by
  rcases x with ⟨k, a⟩ | a | ⟨i, a⟩ | a
  · have h' := (inExRec_ec j cut k a).mp h
    refine (inExRec_ec j cut' k a).mpr (h'.imp_right fun h => ⟨h.1, ?_⟩)
    cases cut' with
    | false => rfl
    | true => exact absurd (hcut rfl) (by simp [h.2])
  · exact h
  · exact h
  · exact h

/-- The faults of the fault path `Φ` inside the exRec of `j` (truncated when `cut`). -/
def faultsIn (Φ : Finset (Site n Le Lp Lm Lg)) (j : Fin (n + 2)) (cut : Bool) :
    Finset (Site n Le Lp Lm Lg) :=
  Φ.filter fun x => inExRec j cut x = true

theorem faultsIn_subset (Φ : Finset (Site n Le Lp Lm Lg)) (j : Fin (n + 2)) (cut : Bool) :
    faultsIn Φ j cut ⊆ Φ :=
  filter_subset _ _

/-! ### Procedure 14.1 for an arbitrary badness criterion

Procedure 14.1 decides truncation and badness from the measurement backwards. Its criterion for
a (truncated) exRec is either "at least `t + 1` faults" (Definition 14.4) or "the faults form a
malignant set" (Definition 14.7). Both are instances of a predicate `Bad j cut S` on the faults
`S` of the fault path inside the exRec of `j`, truncated when `cut` holds. -/

section ByCriterion

variable (Bad : Fin (n + 2) → Bool → Finset (Site n Le Lp Lm Lg) → Prop)
  [∀ j cut S, Decidable (Bad j cut S)]

/-- **Procedure 14.1** with the criterion `Bad`, flag of the vertex `v` (as a natural number):
computed from the measurement backwards, the vertex is bad when the faults of its exRec,
truncated if the next vertex is bad, satisfy the criterion. -/
def flagBy (Φ : Finset (Site n Le Lp Lm Lg)) (v : ℕ) : Bool :=
  if h : v < n + 2 then
    decide (Bad ⟨v, h⟩ (flagBy Φ (v + 1)) (faultsIn Φ ⟨v, h⟩ (flagBy Φ (v + 1))))
  else false
termination_by n + 2 - v

/-- The bad vertices of Procedure 14.1 with the criterion `Bad`. -/
def badBy (Φ : Finset (Site n Le Lp Lm Lg)) : Finset (Fin (n + 2)) :=
  univ.filter fun j => flagBy Bad Φ j.val = true

/-- The truncation of Procedure 14.1 with the criterion `Bad`: the exRec of `j` is truncated when
its successor is bad. -/
def cutBy (Φ : Finset (Site n Le Lp Lm Lg)) (j : Fin (n + 2)) : Bool :=
  flagBy Bad Φ (j.val + 1)

variable {Bad}

theorem flagBy_of_lt (Φ : Finset (Site n Le Lp Lm Lg)) {v : ℕ} (h : v < n + 2) :
    flagBy Bad Φ v =
      decide (Bad ⟨v, h⟩ (flagBy Bad Φ (v + 1)) (faultsIn Φ ⟨v, h⟩ (flagBy Bad Φ (v + 1)))) := by
  rw [flagBy, dite_eq_left h]

theorem flagBy_of_le (Φ : Finset (Site n Le Lp Lm Lg)) {v : ℕ} (h : n + 2 ≤ v) :
    flagBy Bad Φ v = false := by
  rw [flagBy, dite_eq_right (by omega)]

theorem mem_badBy_iff_flagBy {Φ : Finset (Site n Le Lp Lm Lg)} {j : Fin (n + 2)} :
    j ∈ badBy Bad Φ ↔ flagBy Bad Φ j.val = true := by
  simp [badBy]

/-- **The rule of Procedure 14.1**: a vertex is bad exactly when the faults of its exRec,
truncated as Procedure 14.1 decides, satisfy the criterion. -/
theorem mem_badBy_iff {Φ : Finset (Site n Le Lp Lm Lg)} {j : Fin (n + 2)} :
    j ∈ badBy Bad Φ ↔ Bad j (cutBy Bad Φ j) (faultsIn Φ j (cutBy Bad Φ j)) := by
  rw [mem_badBy_iff_flagBy, flagBy_of_lt Φ j.isLt, decide_eq_true_iff]
  rfl

/-- An exRec is truncated exactly when the next exRec is bad. -/
theorem cutBy_eq_true_iff {Φ : Finset (Site n Le Lp Lm Lg)} {j : Fin (n + 2)}
    (hj : j.val + 1 < n + 2) :
    cutBy Bad Φ j = true ↔ (⟨j.val + 1, hj⟩ : Fin (n + 2)) ∈ badBy Bad Φ := by
  rw [mem_badBy_iff_flagBy]
  rfl

/-- The measurement exRec is never truncated. -/
theorem cutBy_last (Φ : Finset (Site n Le Lp Lm Lg)) : cutBy Bad Φ (Fin.last (n + 1)) = false :=
  flagBy_of_le Φ (by simp)

/-- **Truncation separates bad exRecs** (Section 14.4.1): the exRecs of two distinct bad vertices,
truncated as Procedure 14.1 decides, share no location. -/
theorem disjoint_faultsIn_of_mem_badBy {Φ : Finset (Site n Le Lp Lm Lg)} {j j' : Fin (n + 2)}
    (hj : j ∈ badBy Bad Φ) (hj' : j' ∈ badBy Bad Φ) (hne : j ≠ j') :
    Disjoint (faultsIn Φ j (cutBy Bad Φ j)) (faultsIn Φ j' (cutBy Bad Φ j')) := by
  rw [mem_badBy_iff_flagBy] at hj hj'
  have hv : j.val ≠ j'.val := fun h => hne (Fin.ext h)
  refine disjoint_left.mpr fun x hx hx' => ?_
  have hx := (mem_filter.mp hx).2
  have hx' := (mem_filter.mp hx').2
  rcases x with ⟨k, a⟩ | a | ⟨i, a⟩ | a
  · rw [show (Sum.inl (k, a) : Site n Le Lp Lm Lg) = Site.ec k a from rfl, inExRec_ec] at hx hx'
    rcases hx with h1 | ⟨h1, hc⟩ <;> rcases hx' with h2 | ⟨h2, hc'⟩
    · omega
    · -- `j'` is the producer and `j = j' + 1` is bad, so `j'` is truncated
      have : cutBy Bad Φ j' = true := by
        rw [cutBy, show j'.val + 1 = j.val by omega]
        exact hj
      rw [this] at hc'
      exact Bool.noConfusion hc'
    · have : cutBy Bad Φ j = true := by
        rw [cutBy, show j.val + 1 = j'.val by omega]
        exact hj'
      rw [this] at hc
      exact Bool.noConfusion hc
    · omega
  · rw [show (Sum.inr (Sum.inl a) : Site n Le Lp Lm Lg) = Site.prep a from rfl,
      inExRec_prep] at hx hx'
    omega
  · rw [show (Sum.inr (Sum.inr (Sum.inl ⟨i, a⟩)) : Site n Le Lp Lm Lg) = Site.gate i a from rfl,
      inExRec_gate] at hx hx'
    omega
  · rw [show (Sum.inr (Sum.inr (Sum.inr a)) : Site n Le Lp Lm Lg) = Site.meas a from rfl,
      inExRec_meas] at hx hx'
    omega

/-- **Disjoint witnesses for an arbitrary criterion.** If every set of faults satisfying the
criterion for the (truncated) exRec of `j` contains a member of the family `fam j`, then the bad
vertices of a fault path have witnesses in their families, inside their exRecs as truncated by
Procedure 14.1, pairwise disjoint. -/
theorem exists_disjoint_witnessBy {fam : Fin (n + 2) → Finset (Finset (Site n Le Lp Lm Lg))}
    (hfam : ∀ j cut S, Bad j cut S → ∃ W ∈ fam j, W ⊆ S) (Φ : Finset (Site n Le Lp Lm Lg)) :
    ∃ g : Fin (n + 2) → Finset (Site n Le Lp Lm Lg),
      (∀ j ∈ badBy Bad Φ, g j ∈ fam j ∧ g j ⊆ faultsIn Φ j (cutBy Bad Φ j)) ∧
      ∀ j ∈ badBy Bad Φ, ∀ j' ∈ badBy Bad Φ, j ≠ j' → Disjoint (g j) (g j') := by
  classical
  have hex : ∀ j ∈ badBy Bad Φ, ∃ W ∈ fam j, W ⊆ faultsIn Φ j (cutBy Bad Φ j) :=
    fun j hj => hfam j _ _ (mem_badBy_iff.mp hj)
  let g : Fin (n + 2) → Finset (Site n Le Lp Lm Lg) := fun j =>
    if hj : j ∈ badBy Bad Φ then (hex j hj).choose else ∅
  have hg : ∀ j (hj : j ∈ badBy Bad Φ), g j ∈ fam j ∧ g j ⊆ faultsIn Φ j (cutBy Bad Φ j) :=
    fun j hj => by simpa only [g, dite_eq_left hj] using (hex j hj).choose_spec
  exact ⟨g, hg, fun j hj j' hj' hne =>
    (disjoint_faultsIn_of_mem_badBy hj hj' hne).mono (hg j hj).2 (hg j' hj').2⟩

end ByCriterion

/-! ### Procedure 14.1 with the criterion of Definition 14.4 -/

/-- The criterion of Definition 14.4: at least `t + 1` faults in the (truncated) exRec. -/
abbrev countBad (t : ℕ) : Fin (n + 2) → Bool → Finset (Site n Le Lp Lm Lg) → Prop :=
  fun _ _ S => t + 1 ≤ S.card

/-- **Procedure 14.1**, flag of the vertex `v` (as a natural number): computed from the
measurement backwards, the vertex is bad when its exRec, truncated if the next vertex is bad, has
at least `t + 1` faults. -/
abbrev flag (t : ℕ) (Φ : Finset (Site n Le Lp Lm Lg)) (v : ℕ) : Bool :=
  flagBy (countBad t) Φ v

/-- **Procedure 14.1**: the bad vertices for the fault path `Φ`. -/
abbrev bad (t : ℕ) (Φ : Finset (Site n Le Lp Lm Lg)) : Finset (Fin (n + 2)) :=
  badBy (countBad t) Φ

/-- Whether the exRec of `j` is truncated by Procedure 14.1: its successor is bad. -/
abbrev cutOf (t : ℕ) (Φ : Finset (Site n Le Lp Lm Lg)) (j : Fin (n + 2)) : Bool :=
  cutBy (countBad t) Φ j

theorem mem_bad_iff_flag {t : ℕ} {Φ : Finset (Site n Le Lp Lm Lg)} {j : Fin (n + 2)} :
    j ∈ bad t Φ ↔ flag t Φ j.val = true :=
  mem_badBy_iff_flagBy

/-- **The flag rule of Procedure 14.1**: a vertex is bad exactly when its exRec, truncated as
Procedure 14.1 decides, contains at least `t + 1` faults. -/
theorem mem_bad_iff {t : ℕ} {Φ : Finset (Site n Le Lp Lm Lg)} {j : Fin (n + 2)} :
    j ∈ bad t Φ ↔ t + 1 ≤ (faultsIn Φ j (cutOf t Φ j)).card :=
  mem_badBy_iff

/-- An exRec is truncated exactly when the next exRec is bad. -/
theorem cutOf_eq_true_iff {t : ℕ} {Φ : Finset (Site n Le Lp Lm Lg)} {j : Fin (n + 2)}
    (hj : j.val + 1 < n + 2) : cutOf t Φ j = true ↔ (⟨j.val + 1, hj⟩ : Fin (n + 2)) ∈ bad t Φ :=
  cutBy_eq_true_iff hj

/-- The measurement exRec is never truncated. -/
theorem cutOf_last (t : ℕ) (Φ : Finset (Site n Le Lp Lm Lg)) :
    cutOf t Φ (Fin.last (n + 1)) = false :=
  cutBy_last Φ

/-- **Truncation separates bad exRecs** (Section 14.4.1). -/
theorem disjoint_faultsIn_of_mem_bad {t : ℕ} {Φ : Finset (Site n Le Lp Lm Lg)} {j j' : Fin (n + 2)}
    (hj : j ∈ bad t Φ) (hj' : j' ∈ bad t Φ) (hne : j ≠ j') :
    Disjoint (faultsIn Φ j (cutOf t Φ j)) (faultsIn Φ j' (cutOf t Φ j')) :=
  disjoint_faultsIn_of_mem_badBy hj hj' hne

/-- If every (untruncated) exRec contains at most `t` faults, no vertex is bad. -/
theorem bad_eq_empty_of_faultsIn {t : ℕ} {Φ : Finset (Site n Le Lp Lm Lg)}
    (h : ∀ j, (faultsIn Φ j false).card ≤ t) : bad t Φ = ∅ := by
  refine eq_empty_of_forall_notMem fun j hj => ?_
  have h1 := mem_bad_iff.mp hj
  have h2 : (faultsIn Φ j (cutOf t Φ j)).card ≤ (faultsIn Φ j false).card :=
    card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
      inExRec_mono (mem_filter.mp hx).2⟩
  have := h j
  omega

/-- Without faults no vertex is bad. -/
theorem bad_empty (t : ℕ) : bad (n := n) (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) t ∅ = ∅ :=
  eq_empty_of_forall_notMem fun _ hj => by
    have h := mem_bad_iff.mp hj
    simp [faultsIn] at h

variable [Fintype Le] [Fintype Lp] [Fintype Lm] [∀ i, Fintype (Lg i)]

/-- **The extended rectangle** of the vertex `j` (Definition 14.2), truncated when `cut` holds
(Definition 14.3). -/
def exRec (j : Fin (n + 2)) (cut : Bool) : Finset (Site n Le Lp Lm Lg) :=
  univ.filter fun x => inExRec j cut x = true

@[simp]
theorem mem_exRec {j : Fin (n + 2)} {cut : Bool} {x : Site n Le Lp Lm Lg} :
    x ∈ exRec j cut ↔ inExRec j cut x = true := by
  simp [exRec]

/-- A truncated exRec is part of the untruncated one. -/
theorem exRec_subset (j : Fin (n + 2)) (cut : Bool) :
    exRec (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) j cut ⊆ exRec j false :=
  fun _ hx => mem_exRec.mpr (inExRec_mono (mem_exRec.mp hx))

/-- The size of an extended rectangle from the sizes of the gadgets: if the preparation exRec,
every gate exRec and the measurement exRec have at most `A` locations, every (truncated) exRec has
at most `A` locations. -/
theorem card_exRec_le (j : Fin (n + 2)) (cut : Bool) {A : ℕ}
    (hp : Fintype.card Le + Fintype.card Lp ≤ A)
    (hg : ∀ i, 2 * Fintype.card Le + Fintype.card (Lg i) ≤ A)
    (hm : Fintype.card Le + Fintype.card Lm ≤ A) :
    (exRec (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) j cut).card ≤ A := by
  classical
  have hcard : ∀ (U : Finset (Site n Le Lp Lm Lg)), exRec j cut ⊆ U → (exRec j cut).card ≤ U.card :=
    fun U h => card_le_card h
  by_cases h0 : j.val = 0
  · refine (hcard ((univ.map (ecEmb ⟨0, by omega⟩)) ∪ univ.map prepEmb) ?_).trans ?_
    · rintro (⟨k, a⟩ | a | ⟨i, a⟩ | a) hx <;> rw [mem_exRec] at hx
      · rw [show (Sum.inl (k, a) : Site n Le Lp Lm Lg) = Site.ec k a from rfl, inExRec_ec] at hx
        have hk : k = ⟨0, by omega⟩ := Fin.ext (show k.val = 0 by
          rcases hx with hx | ⟨hx, -⟩ <;> omega)
        subst hk
        exact mem_union_left _ (mem_map.mpr ⟨a, mem_univ _, rfl⟩)
      · exact mem_union_right _ (mem_map.mpr ⟨a, mem_univ _, rfl⟩)
      · rw [show (Sum.inr (Sum.inr (Sum.inl ⟨i, a⟩)) : Site n Le Lp Lm Lg) = Site.gate i a
          from rfl, inExRec_gate] at hx
        omega
      · rw [show (Sum.inr (Sum.inr (Sum.inr a)) : Site n Le Lp Lm Lg) = Site.meas a from rfl,
          inExRec_meas] at hx
        omega
    · refine (card_union_le _ _).trans ?_
      simpa only [card_map, card_univ] using hp
  by_cases hl : j.val = n + 1
  · refine (hcard ((univ.map (ecEmb (Fin.last n))) ∪ univ.map measEmb) ?_).trans ?_
    · rintro (⟨k, a⟩ | a | ⟨i, a⟩ | a) hx <;> rw [mem_exRec] at hx
      · rw [show (Sum.inl (k, a) : Site n Le Lp Lm Lg) = Site.ec k a from rfl, inExRec_ec] at hx
        have hk : k = Fin.last n := Fin.ext (by
          have := k.isLt
          rcases hx with hx | ⟨hx, -⟩ <;> simp <;> omega)
        subst hk
        exact mem_union_left _ (mem_map.mpr ⟨a, mem_univ _, rfl⟩)
      · rw [show (Sum.inr (Sum.inl a) : Site n Le Lp Lm Lg) = Site.prep a from rfl,
          inExRec_prep] at hx
        omega
      · rw [show (Sum.inr (Sum.inr (Sum.inl ⟨i, a⟩)) : Site n Le Lp Lm Lg) = Site.gate i a
          from rfl, inExRec_gate] at hx
        have := i.isLt
        omega
      · exact mem_union_right _ (mem_map.mpr ⟨a, mem_univ _, rfl⟩)
    · refine (card_union_le _ _).trans ?_
      simpa only [card_map, card_univ] using hm
  · have hjn : j.val - 1 < n := by have := j.isLt; omega
    set i : Fin n := ⟨j.val - 1, hjn⟩
    refine (hcard ((univ.map (ecEmb i.castSucc) ∪ univ.map (ecEmb i.succ)) ∪
      univ.map (gateEmb i)) ?_).trans ?_
    · rintro (⟨k, a⟩ | a | ⟨i', a⟩ | a) hx <;> rw [mem_exRec] at hx
      · rw [show (Sum.inl (k, a) : Site n Le Lp Lm Lg) = Site.ec k a from rfl, inExRec_ec] at hx
        rcases hx with hx | ⟨hx, -⟩
        · have hk : k = i.castSucc := Fin.ext (by simp [i]; omega)
          subst hk
          exact mem_union_left _ (mem_union_left _ (mem_map.mpr ⟨a, mem_univ _, rfl⟩))
        · have hk : k = i.succ := Fin.ext (by simp [i]; omega)
          subst hk
          exact mem_union_left _ (mem_union_right _ (mem_map.mpr ⟨a, mem_univ _, rfl⟩))
      · rw [show (Sum.inr (Sum.inl a) : Site n Le Lp Lm Lg) = Site.prep a from rfl,
          inExRec_prep] at hx
        omega
      · rw [show (Sum.inr (Sum.inr (Sum.inl ⟨i', a⟩)) : Site n Le Lp Lm Lg) = Site.gate i' a
          from rfl, inExRec_gate] at hx
        have hi : i' = i := Fin.ext (by simp [i]; omega)
        subst hi
        exact mem_union_right _ (mem_map.mpr ⟨a, mem_univ _, rfl⟩)
      · rw [show (Sum.inr (Sum.inr (Sum.inr a)) : Site n Le Lp Lm Lg) = Site.meas a from rfl,
          inExRec_meas] at hx
        omega
    · refine (card_union_le _ _).trans ?_
      refine (Nat.add_le_add_right (card_union_le _ _) _).trans ?_
      simp only [card_map, card_univ]
      have := hg i
      omega

/-- **Disjoint witnesses** (proof of Theorem 14.6, eq. (14.43)). Let `T` be a set of bad vertices
for `Φ`. Every vertex of `T` has a witness, a set of `t + 1` faults of `Φ` in its exRec, truncated
when its successor lies in `T` ("known to be truncated"), and the witnesses of distinct vertices
are disjoint. -/
theorem exists_disjoint_witness {t : ℕ} (Φ : Finset (Site n Le Lp Lm Lg))
    {T : Finset (Fin (n + 2))} (hT : T ⊆ bad t Φ) :
    ∃ g : Fin (n + 2) → Finset (Site n Le Lp Lm Lg),
      (∀ j ∈ T, g j ∈ (exRec j (decide (∃ j' ∈ T, j'.val = j.val + 1))).powersetCard (t + 1) ∧
        g j ⊆ Φ) ∧
      ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → Disjoint (g j) (g j') := by
  classical
  have hex : ∀ j ∈ bad t Φ, ∃ S ⊆ faultsIn Φ j (cutOf t Φ j), S.card = t + 1 :=
    fun j hj => exists_subset_card_eq (mem_bad_iff.mp hj)
  let g : Fin (n + 2) → Finset (Site n Le Lp Lm Lg) := fun j =>
    if hj : j ∈ bad t Φ then (hex j hj).choose else ∅
  have hg : ∀ j (hj : j ∈ bad t Φ), g j ⊆ faultsIn Φ j (cutOf t Φ j) ∧ (g j).card = t + 1 :=
    fun j hj => by simpa only [g, dite_eq_left hj] using (hex j hj).choose_spec
  refine ⟨g, fun j hj => ⟨mem_powersetCard.mpr ⟨fun x hx => ?_, (hg j (hT hj)).2⟩,
    ((hg j (hT hj)).1.trans (faultsIn_subset _ _ _))⟩, fun j hj j' hj' hne =>
      (disjoint_faultsIn_of_mem_bad (hT hj) (hT hj') hne).mono (hg j (hT hj)).1
        (hg j' (hT hj')).1⟩
  have hx' := (mem_filter.mp ((hg j (hT hj)).1 hx)).2
  refine mem_exRec.mpr (inExRec_anti (fun hc => ?_) hx')
  obtain ⟨j', hj'T, hj'v⟩ := of_decide_eq_true hc
  change flagBy (countBad t) Φ (j.val + 1) = true
  rw [← hj'v]
  exact mem_bad_iff_flag.mp (hT hj'T)

/-- The witnesses for all bad vertices, in untruncated exRecs: the specification of the field
`LevelReduction.exists_disjoint_witness` with the malignant sets of `j` all sets of `t + 1`
locations of the exRec of `j`. -/
theorem exists_disjoint_witness_full {t : ℕ} (Φ : Finset (Site n Le Lp Lm Lg)) :
    ∃ g : Fin (n + 2) → Finset (Site n Le Lp Lm Lg),
      (∀ j ∈ bad t Φ, g j ∈ (exRec j false).powersetCard (t + 1) ∧ g j ⊆ Φ) ∧
      ∀ j ∈ bad t Φ, ∀ j' ∈ bad t Φ, j ≠ j' → Disjoint (g j) (g j') := by
  obtain ⟨g, hg, hd⟩ := exists_disjoint_witness (t := t) Φ (T := bad t Φ) subset_rfl
  refine ⟨g, fun j hj => ⟨?_, (hg j hj).2⟩, hd⟩
  have h := mem_powersetCard.mp (hg j hj).1
  exact mem_powersetCard.mpr ⟨h.1.trans (exRec_subset _ _), h.2⟩

variable [∀ i, DecidableEq (Lg i)] [DecidableEq Le] [DecidableEq Lp] [DecidableEq Lm]

theorem faultsIn_eq (Φ : Finset (Site n Le Lp Lm Lg)) (j : Fin (n + 2)) (cut : Bool) :
    faultsIn Φ j cut = Φ ∩ exRec j cut := by
  ext x
  simp [faultsIn]

/-- If every (untruncated) exRec contains at most `t` faults, no vertex is bad. -/
theorem bad_eq_empty {t : ℕ} {Φ : Finset (Site n Le Lp Lm Lg)}
    (h : ∀ j, (Φ ∩ exRec j false).card ≤ t) : bad t Φ = ∅ := by
  refine eq_empty_of_forall_notMem fun j hj => ?_
  have h1 := mem_bad_iff.mp hj
  rw [faultsIn_eq] at h1
  have h2 := card_le_card (inter_subset_inter_left (exRec_subset (Le := Le) (Lp := Lp)
    (Lm := Lm) (Lg := Lg) j (cutOf t Φ j)) : Φ ∩ exRec j (cutOf t Φ j) ⊆ Φ ∩ exRec j false)
  have := h j
  omega

/-- **The probability of bad exRecs** (Gottesman, eqs. (14.28) and (14.44)–(14.48)). Under local
stochastic noise with rates `p`, the probability that all vertices of `T` are bad is at most the
product over `T` of the sums, over the sets `S` of `t + 1` locations of the exRec (truncated when
the successor lies in `T`), of `∏ l ∈ S, p l`. The correlations between overlapping exRecs are
arbitrary: only the disjointness of the witnesses is used. -/
theorem sum_superset_bad_le {t : ℕ} {w : Finset (Site n Le Lp Lm Lg) → ℝ}
    {p : Site n Le Lp Lm Lg → ℝ} (h : IsLocalStochastic w p) (T : Finset (Fin (n + 2))) :
    ∑ Φ with T ⊆ bad t Φ, w Φ ≤
      ∏ j ∈ T, ∑ S ∈ (exRec j (decide (∃ j' ∈ T, j'.val = j.val + 1))).powersetCard (t + 1),
        ∏ l ∈ S, p l :=
  h.sum_le_prod_of_disjoint_witness T _ _ fun Φ hΦ => exists_disjoint_witness Φ hΦ

/-- The sum over the sets of `t + 1` locations of a set `R` of the uniform rate `q`. -/
theorem sum_powersetCard_prod_const {α : Type*} (R : Finset α) (t : ℕ) (q : ℝ) :
    ∑ S ∈ R.powersetCard (t + 1), ∏ _l ∈ S, q = (R.card.choose (t + 1) : ℝ) * q ^ (t + 1) := by
  rw [sum_congr rfl fun S hS => by rw [prod_const, (mem_powersetCard.mp hS).2], sum_const,
    card_powersetCard, nsmul_eq_mul]

/-- **Uniform rates** (Gottesman, eqs. (14.29) and (14.49)): if every location is faulty with rate
at most `q` and every exRec has at most `A` locations, all vertices of `T` are bad with probability
at most `(A.choose (t + 1) * q ^ (t + 1)) ^ #T`. -/
theorem sum_superset_bad_le_choose {t A : ℕ} {w : Finset (Site n Le Lp Lm Lg) → ℝ} {q : ℝ}
    (hq : 0 ≤ q) (h : IsLocalStochastic w fun _ => q)
    (hA : ∀ j cut, (exRec (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := Lg) j cut).card ≤ A)
    (T : Finset (Fin (n + 2))) :
    ∑ Φ with T ⊆ bad t Φ, w Φ ≤ ((A.choose (t + 1) : ℝ) * q ^ (t + 1)) ^ T.card := by
  refine (sum_superset_bad_le h T).trans ?_
  rw [← prod_const]
  refine Finset.prod_le_prod₀ (fun j _ => sum_nonneg fun S _ => prod_nonneg fun _ _ => hq)
    fun j _ => ?_
  rw [sum_powersetCard_prod_const]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose _ (hA _ _))
    (pow_nonneg hq _)

end StripExRec
