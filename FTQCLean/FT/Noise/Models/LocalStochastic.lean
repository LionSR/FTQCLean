/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.FiniteWeight
import FTQCLean.ForMathlib.Probability.UnionBound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic

/-!
# Stochastic noise as a weight on fault paths

A *fault path* is a finite set of locations of a circuit: the locations at which something goes
wrong. A stochastic noise model assigns to every fault path a probability. Nothing here refers
to what happens at a faulty location; that is the business of the realizations of a noisy
circuit (`FTQCLean.FT.Threshold.Noise.NoisyCircuit`).

* In the *independent* model every location `l` is faulty with probability `p l`, independently
  of the others; the weight of a fault path is `faultWeight p`.
* A weight `w` is *local stochastic* with rates `p` if it is a probability distribution on fault
  paths and, for every set `S` of locations, the probability that all locations of `S` are
  faulty is at most `∏ l ∈ S, p l`. Faults may be correlated in any way compatible with this.

The independent model is local stochastic, with equality in the defining bound; the local
stochastic weights with given rates form a convex set, which the independent ones do not. All
probabilities are finite sums over `Finset Loc`; there is no measure theory.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.2
(independent stochastic noise), Definition 14.1 (local stochastic noise), eqs. (14.28)-(14.30).

## Main definitions

* `faultWeight p`: the probability of a fault path under independent noise with rates `p`.
* `IsLocalStochastic w p`: the weight `w` on fault paths is local stochastic with rates `p`.

## Main statements

* `sum_faultWeight_superset`, `isLocalStochastic_faultWeight`: independent noise is local
  stochastic.
* `IsLocalStochastic.mixture`: convexity.
* `IsLocalStochastic.sum_le_sum_of_exists_subset`: the union bound over a family of sets.
* `IsLocalStochastic.sum_exists_mem_le`: the union bound over the singletons of a set.
* `IsLocalStochastic.sum_le_prod_of_disjoint_witness`: the product bound for events witnessed by
  pairwise disjoint sets, which is what overlapping extended rectangles need.
* `IsLocalStochastic.sum_card_inter_le`: more than `t` faults among `A` locations have
  probability at most `A.choose (t + 1) * q ^ (t + 1)`.
-/

open Finset

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc]

/-- The probability of the fault path `Φ` when every location `l` is faulty with probability
`p l` independently of the others (Gottesman, Definition 10.2, p. 161). -/
def faultWeight (p : Loc → ℝ) (Φ : Finset Loc) : ℝ :=
  (∏ l ∈ Φ, p l) * ∏ l ∈ Φᶜ, (1 - p l)

/-- The weight of a fault set as a product over all locations. -/
theorem faultWeight_eq_prod (q : Loc → ℝ) (Φ : Finset Loc) :
    faultWeight q Φ = ∏ a, if a ∈ Φ then q a else 1 - q a := by
  rw [prod_ite, faultWeight]
  congr 1 <;> refine prod_congr ?_ fun _ _ => rfl <;> ext l <;> simp

theorem faultWeight_nonneg {p : Loc → ℝ} (hp0 : ∀ l, 0 ≤ p l) (hp1 : ∀ l, p l ≤ 1)
    (Φ : Finset Loc) : 0 ≤ faultWeight p Φ :=
  mul_nonneg (prod_nonneg fun l _ => hp0 l) (prod_nonneg fun l _ => sub_nonneg.mpr (hp1 l))

/-- The probability of a fault path under independent faults with one rate `η`. -/
theorem faultWeight_eq_pow (η : ℝ) (Φ : Finset Loc) :
    faultWeight (fun _ => η) Φ = η ^ Φ.card * (1 - η) ^ (Fintype.card Loc - Φ.card) := by
  rw [faultWeight, prod_const, prod_const, card_compl]

/-- The expectation of `f` over the fault paths of independent noise with one rate `p`. -/
noncomputable def iidExpect (p : ℝ) (f : Finset Loc → ℝ) : ℝ :=
  ∑ Φ, faultWeight (fun _ => p) Φ * f Φ

/-- Under independent noise the probability that all locations of `S` are faulty is the product
of their rates. No condition on `p` is needed. -/
theorem sum_faultWeight_superset (p : Loc → ℝ) (S : Finset Loc) :
    ∑ Φ with S ⊆ Φ, faultWeight p Φ = ∏ l ∈ S, p l := by
  have hd : ∀ V ∈ Sᶜ.powerset, Disjoint S V := fun V hV =>
    disjoint_left.mpr fun x hx hxV => (mem_compl.mp (mem_powerset.mp hV hxV)) hx
  have himg : (univ.filter fun Φ : Finset Loc => S ⊆ Φ) = (Sᶜ).powerset.image (S ∪ ·) := by
    ext Φ
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
    constructor
    · intro h
      exact ⟨Φ \ S, fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2, union_sdiff_of_subset h⟩
    · rintro ⟨V, _, rfl⟩
      exact subset_union_left
  rw [himg, sum_image]
  · calc ∑ V ∈ Sᶜ.powerset, faultWeight p (S ∪ V)
        = ∑ V ∈ Sᶜ.powerset, (∏ l ∈ S, p l) * ((∏ l ∈ V, p l) * ∏ l ∈ Sᶜ \ V, (1 - p l)) := by
          refine sum_congr rfl fun V hV => ?_
          have hc : (S ∪ V)ᶜ = Sᶜ \ V := by
            ext x
            simp
          rw [faultWeight, prod_union (hd V hV), mul_assoc, hc]
      _ = (∏ l ∈ S, p l) * ∏ l ∈ Sᶜ, (p l + (1 - p l)) := by
          rw [← mul_sum, prod_add]
      _ = ∏ l ∈ S, p l := by simp
  · intro V hV V' hV' h
    have h' := congrArg (· \ S) h
    simpa [union_sdiff_cancel_left (hd V (mem_coe.mp hV)),
      union_sdiff_cancel_left (hd V' (mem_coe.mp hV'))] using h'

/-- The weights of independent noise sum to one. -/
theorem sum_faultWeight (p : Loc → ℝ) : ∑ Φ, faultWeight p Φ = 1 := by
  simpa using sum_faultWeight_superset p ∅

/-- A weight `w` on fault paths is *local stochastic* with rates `p`: it is a probability
distribution, and for every set `S` of locations the probability that all of `S` is faulty is at
most the product of the rates of `S` (Gottesman, Definition 14.1, p. 246, the condition on the
distribution of fault paths). -/
structure IsLocalStochastic (w : Finset Loc → ℝ) (p : Loc → ℝ) : Prop where
  /-- Probabilities are nonnegative. -/
  nonneg : ∀ Φ, 0 ≤ w Φ
  /-- The probabilities of the fault paths sum to one. -/
  sum_eq_one : ∑ Φ, w Φ = 1
  /-- The probability that every location of `S` is faulty is at most `∏ l ∈ S, p l`. -/
  sum_superset_le : ∀ S : Finset Loc, ∑ Φ with S ⊆ Φ, w Φ ≤ ∏ l ∈ S, p l

/-- Independent noise with rates in `[0, 1]` is local stochastic with the same rates
(Gottesman, Section 14.1, p. 246). -/
theorem isLocalStochastic_faultWeight {p : Loc → ℝ} (hp0 : ∀ l, 0 ≤ p l) (hp1 : ∀ l, p l ≤ 1) :
    IsLocalStochastic (faultWeight p) p where
  nonneg := faultWeight_nonneg hp0 hp1
  sum_eq_one := sum_faultWeight p
  sum_superset_le S := (sum_faultWeight_superset p S).le

namespace IsLocalStochastic

variable {w : Finset Loc → ℝ} {p : Loc → ℝ}

/-- The rates of a local stochastic weight are nonnegative. -/
theorem rate_nonneg (h : IsLocalStochastic w p) (l : Loc) : 0 ≤ p l := by
  have h1 := h.sum_superset_le {l}
  rw [prod_singleton] at h1
  exact (sum_nonneg fun Φ _ => h.nonneg Φ).trans h1

/-- The probability of a set of faulty locations is at most `1`. -/
theorem sum_superset_le_one (h : IsLocalStochastic w p) (S : Finset Loc) :
    ∑ Φ with S ⊆ Φ, w Φ ≤ 1 := by
  rw [← h.sum_eq_one]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Φ _ _ => h.nonneg Φ

/-- Rates may be increased. -/
theorem mono (h : IsLocalStochastic w p) {q : Loc → ℝ} (hpq : ∀ l, p l ≤ q l) :
    IsLocalStochastic w q where
  nonneg := h.nonneg
  sum_eq_one := h.sum_eq_one
  sum_superset_le S := (h.sum_superset_le S).trans
    (prod_le_prod₀ (fun l _ => h.rate_nonneg l) fun l _ => hpq l)

/-- Local stochastic weights with given rates form a convex set: an adversary may choose among
several of them at random. -/
theorem mixture {ι : Type*} [Fintype ι] {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (hc1 : ∑ i, c i = 1)
    {v : ι → Finset Loc → ℝ} (h : ∀ i, IsLocalStochastic (v i) p) :
    IsLocalStochastic (fun Φ => ∑ i, c i * v i Φ) p where
  nonneg Φ := sum_nonneg fun i _ => mul_nonneg (hc i) ((h i).nonneg Φ)
  sum_eq_one := by
    rw [sum_comm]
    simp_rw [← mul_sum, (h _).sum_eq_one, mul_one, hc1]
  sum_superset_le S := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    calc ∑ i, c i * ∑ Φ with S ⊆ Φ, v i Φ ≤ ∑ i, c i * ∏ l ∈ S, p l :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((h i).sum_superset_le S) (hc i)
      _ = ∏ l ∈ S, p l := by rw [← sum_mul, hc1, one_mul]

/-- Union bound over a family of sets: if every fault path of an event contains a member of the
family `𝒮`, then the probability of the event is at most the sum over `𝒮` of the products of the
rates (Gottesman, eqs. (14.28) and (14.30), pp. 258-259). -/
theorem sum_le_sum_of_exists_subset (h : IsLocalStochastic w p) (E : Finset Loc → Prop)
    [DecidablePred E] (𝒮 : Finset (Finset Loc)) (hE : ∀ Φ, E Φ → ∃ S ∈ 𝒮, S ⊆ Φ) :
    ∑ Φ with E Φ, w Φ ≤ ∑ S ∈ 𝒮, ∏ l ∈ S, p l :=
  calc ∑ Φ with E Φ, w Φ
      ≤ ∑ Φ ∈ 𝒮.biUnion (fun S => univ.filter (S ⊆ ·)), w Φ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ
        obtain ⟨S, hS, hSΦ⟩ := hE Φ (mem_filter.mp hΦ).2
        exact mem_biUnion.mpr ⟨S, hS, mem_filter.mpr ⟨mem_univ _, hSΦ⟩⟩
    _ ≤ ∑ S ∈ 𝒮, ∑ Φ with S ⊆ Φ, w Φ := sum_biUnion_le_sum_of_nonneg 𝒮 _ _ h.nonneg
    _ ≤ ∑ S ∈ 𝒮, ∏ l ∈ S, p l := sum_le_sum fun S _ => h.sum_superset_le S

/-- Union bound over the singletons of `R`: the probability that some location of `R` is faulty
is at most the sum of the rates of `R`. -/
theorem sum_exists_mem_le (h : IsLocalStochastic w p) (R : Finset Loc) :
    ∑ Φ with ∃ l ∈ R, l ∈ Φ, w Φ ≤ ∑ l ∈ R, p l := by
  have h1 := h.sum_le_sum_of_exists_subset (fun Φ => ∃ l ∈ R, l ∈ Φ) (R.image fun l => {l})
    (fun Φ ⟨l, hl, hlΦ⟩ => ⟨{l}, mem_image_of_mem _ hl, singleton_subset_iff.mpr hlΦ⟩)
  rw [sum_image (fun _ _ _ _ hxy => singleton_injective hxy)] at h1
  simpa using h1

/-- The probability that some location is faulty is at most the sum of the rates. -/
theorem sum_nonempty_le (h : IsLocalStochastic w p) :
    ∑ Φ with Φ.Nonempty, w Φ ≤ ∑ l, p l := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ)
    (h.sum_exists_mem_le univ)
  obtain ⟨l, hl⟩ := (mem_filter.mp hΦ).2
  exact mem_filter.mpr ⟨mem_univ _, l, mem_univ l, hl⟩

/-- Product bound with pairwise disjoint witnesses. Let `Mal L` be a family of sets of locations
for every `L` in an index set `T`. If every fault path of an event contains, for each `L ∈ T`, a
member `g L` of `Mal L`, with the `g L` pairwise disjoint, then the probability of the event is
at most `∏ L ∈ T, ∑ S ∈ Mal L, ∏ l ∈ S, p l`. The members of different families are not assumed
disjoint; only the chosen witnesses are. This is the probabilistic step of level reduction
(Gottesman, Theorem 14.6, p. 267), in the form needed when the extended rectangles of
consecutive gates share an error-correction gadget. -/
theorem sum_le_prod_of_disjoint_witness {ι : Type*} (h : IsLocalStochastic w p)
    (T : Finset ι) (Mal : ι → Finset (Finset Loc)) (E : Finset Loc → Prop) [DecidablePred E]
    (hE : ∀ Φ, E Φ → ∃ g : ι → Finset Loc, (∀ L ∈ T, g L ∈ Mal L ∧ g L ⊆ Φ) ∧
      ∀ L ∈ T, ∀ L' ∈ T, L ≠ L' → Disjoint (g L) (g L')) :
    ∑ Φ with E Φ, w Φ ≤ ∏ L ∈ T, ∑ S ∈ Mal L, ∏ l ∈ S, p l := by
  classical
  rw [prod_sum]
  let good : Finset ((a : ι) → a ∈ T → Finset Loc) := (T.pi Mal).filter fun f =>
    ∀ L (hL : L ∈ T) L' (hL' : L' ∈ T), L ≠ L' → Disjoint (f L hL) (f L' hL')
  have key := h.sum_le_sum_of_exists_subset E
    (good.image fun f => T.attach.biUnion fun L => f L.val L.property) (by
      intro Φ hΦ
      obtain ⟨g, hg, hd⟩ := hE Φ hΦ
      refine ⟨T.attach.biUnion fun L => g L.val, ?_, ?_⟩
      · refine mem_image.mpr ⟨fun L _ => g L, ?_, rfl⟩
        exact mem_filter.mpr ⟨mem_pi.mpr fun L hL => (hg L hL).1,
          fun L hL L' hL' hne => hd L hL L' hL' hne⟩
      · intro l hl
        obtain ⟨L, _, hlL⟩ := mem_biUnion.mp hl
        exact (hg L.val L.property).2 hlL)
  refine key.trans ?_
  refine (sum_image_le_sum_of_nonneg _ _ (fun S => ∏ l ∈ S, p l)
    (fun S => prod_nonneg fun l _ => h.rate_nonneg l)).trans ?_
  calc ∑ f ∈ good, ∏ l ∈ T.attach.biUnion (fun L => f L.val L.property), p l
      = ∑ f ∈ good, ∏ L ∈ T.attach, ∏ l ∈ f L.val L.property, p l := by
        refine sum_congr rfl fun f hf => ?_
        rw [prod_biUnion]
        intro L _ L' _ hne
        exact (mem_filter.mp hf).2 L.val L.property L'.val L'.property fun h => hne (Subtype.ext h)
    _ ≤ ∑ f ∈ T.pi Mal, ∏ L ∈ T.attach, ∏ l ∈ f L.val L.property, p l :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun f _ _ =>
          prod_nonneg fun L _ => prod_nonneg fun l _ => h.rate_nonneg l

/-- If the rates of the locations of a set `R` are at most `q`, the probability that more than
`t` locations of `R` are faulty is at most `(#R).choose (t + 1) * q ^ (t + 1)`
(Gottesman, eq. (14.29), p. 258). -/
theorem sum_card_inter_le (h : IsLocalStochastic w p) (R : Finset Loc) (t : ℕ) {q : ℝ}
    (hq : ∀ l ∈ R, p l ≤ q) :
    ∑ Φ with t < #(Φ ∩ R), w Φ ≤ (#R).choose (t + 1) * q ^ (t + 1) := by
  have h1 := h.sum_le_sum_of_exists_subset (fun Φ => t < #(Φ ∩ R)) (R.powersetCard (t + 1))
    (fun Φ hΦ => by
      obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hΦ)
      exact ⟨S, mem_powersetCard.mpr ⟨hS.trans inter_subset_right, hcard⟩,
        hS.trans inter_subset_left⟩)
  refine h1.trans ?_
  calc ∑ S ∈ R.powersetCard (t + 1), ∏ l ∈ S, p l
      ≤ ∑ _S ∈ R.powersetCard (t + 1), q ^ (t + 1) := by
        refine sum_le_sum fun S hS => ?_
        obtain ⟨hSR, hcard⟩ := mem_powersetCard.mp hS
        calc ∏ l ∈ S, p l ≤ ∏ _l ∈ S, q :=
              prod_le_prod₀ (fun l _ => h.rate_nonneg l) fun l hl => hq l (hSR hl)
          _ = q ^ (t + 1) := by rw [prod_const, hcard]
    _ = (#R).choose (t + 1) * q ^ (t + 1) := by
        rw [sum_const, card_powersetCard, nsmul_eq_mul]

end IsLocalStochastic
