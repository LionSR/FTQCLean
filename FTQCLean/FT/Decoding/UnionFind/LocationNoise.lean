/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.TailBounds.EventProb
import FTQCLean.FT.Noise.Models.Pushforward
import Mathlib.Data.Fintype.BigOperators

/-!
# Local stochastic noise on the locations of a circuit

In the circuit-level local stochastic error model of Yoshida, Lake and Yamasaki
(arXiv:2602.20238, "Setting") a random set `F` of faulty locations suffers Pauli errors, and every
set `S` of locations lies in `F` with probability at most `p ^ |S|`. The errors at the faulty
locations are arbitrary: they may depend on each other and on `F`.

Here a fault `μ : ι` is a location `loc μ` together with an error at this location. The noise is a
distribution `w` of fault sets with at most one error at every location, whose set of locations
satisfies the bound of the source (`IsLocationStochastic`).

If the fault `μ` has the label `f μ` (for a detector graph, its link), the set of labels that occur
is local stochastic, and the rate of a label is `p` times the number of locations at which a fault
with this label is possible (`IsLocationStochastic.pushWeight`).

## Main definitions

* `IsLocationStochastic loc w p`: local stochastic noise of rate `p` on locations.

## Main statements

* `IsLocationStochastic.pushWeight`: the labels that occur are local stochastic.
* `IsLocalStochastic.isLocationStochastic`: local stochastic faults that exclude each other at
  every location are an example. This includes depolarizing noise.
-/

open Finset

variable {ι Loc E : Type*} [Fintype ι] [DecidableEq E]

/-- **Local stochastic noise of rate `p` on locations** (Yoshida–Lake–Yamasaki, arXiv:2602.20238,
"Setting"): `w` is a distribution of fault sets with at most one fault at every location, and all
locations of a set `S` are faulty with probability at most `p ^ |S|`. -/
structure IsLocationStochastic (loc : ι → Loc) (w : Finset ι → ℝ) (p : ℝ) : Prop where
  /-- Probabilities are nonnegative. -/
  nonneg : ∀ Φ, 0 ≤ w Φ
  /-- The probabilities of the fault sets sum to one. -/
  sum_eq_one : ∑ Φ, w Φ = 1
  /-- There is at most one fault at every location. -/
  exclusive : ∀ Φ, w Φ ≠ 0 → Set.InjOn loc Φ
  /-- The locations of `S` are all faulty with probability at most `p ^ |S|`. -/
  prob_le : ∀ S : Finset Loc, eventProb w (fun Φ => ∀ l ∈ S, ∃ μ ∈ Φ, loc μ = l) ≤ p ^ #S

namespace IsLocationStochastic

variable {loc : ι → Loc} {w : Finset ι → ℝ} {p : ℝ}

omit [DecidableEq E] in
/-- All labels of `A` occur with probability at most `(N p) ^ |A|`, if every label of `A` is
possible at `N` locations at most. -/
theorem eventProb_forall_mem_label_le (h : IsLocationStochastic loc w p) (hp : 0 ≤ p)
    (f : ι → Option E) (L : E → Finset Loc) (hL : ∀ μ e, f μ = some e → loc μ ∈ L e) {N : ℕ}
    (hN : ∀ e, #(L e) ≤ N) (A : Finset E) :
    eventProb w (fun Φ => ∀ e ∈ A, ∃ μ ∈ Φ, f μ = some e) ≤ (N * p) ^ #A := by
  classical
  have h1 : eventProb w (fun Φ => ∀ e ∈ A, ∃ μ ∈ Φ, f μ = some e) ≤
      eventProb w (fun Φ => w Φ ≠ 0 ∧ ∀ e ∈ A, ∃ μ ∈ Φ, f μ = some e) := by
    unfold eventProb
    rw [← sum_filter_ne_zero, filter_filter]
    refine le_of_eq (sum_congr ?_ fun _ _ => rfl)
    ext Φ
    simp only [mem_filter, mem_univ, true_and, and_comm]
  refine h1.trans ((eventProb_le_sum h.nonneg
    ((Fintype.piFinset fun a : A => L a).filter Function.Injective)
    (fun g Φ => ∀ l ∈ univ.image g, ∃ μ ∈ Φ, loc μ = l) ?_
    (b := fun _ => p ^ #A) fun g hg => ?_).trans ?_)
  · intro Φ ⟨hΦ, hA⟩
    choose μ hμ hf using fun a : A => hA a a.property
    refine ⟨fun a => loc (μ a), mem_filter.2 ⟨Fintype.mem_piFinset.2 fun a => hL _ _ (hf a),
      fun a a' haa => ?_⟩, fun l hl => ?_⟩
    · have h2 := h.exclusive Φ hΦ (hμ a) (hμ a') haa
      have h3 := hf a
      rw [h2, hf a', Option.some.injEq] at h3
      exact Subtype.ext h3.symm
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hl
      exact ⟨μ a, hμ a, rfl⟩
  · refine (h.prob_le _).trans_eq ?_
    rw [card_image_of_injective _ (mem_filter.1 hg).2, card_univ, Fintype.card_coe]
  · rw [sum_const, nsmul_eq_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)
    refine (Nat.cast_le.2 (card_filter_le _ _)).trans ?_
    rw [Fintype.card_piFinset]
    refine (Nat.cast_le.2 (prod_le_prod fun (a : A) _ => hN a)).trans_eq ?_
    simp

/-- **The labels that occur are local stochastic**, with rate `N p` if every label is possible at
`N` locations at most. -/
theorem pushWeight [Fintype E] (h : IsLocationStochastic loc w p) (hp : 0 ≤ p)
    (f : ι → Option E) (L : E → Finset Loc) (hL : ∀ μ e, f μ = some e → loc μ ∈ L e) {N : ℕ}
    (hN : ∀ e, #(L e) ≤ N) : IsLocalStochastic (pushWeight f w) (fun _ => N * p) where
  nonneg Ψ := sum_nonneg fun Φ _ => h.nonneg Φ
  sum_eq_one := by
    have := sum_pushWeight f w fun _ => True
    simpa [h.sum_eq_one] using this
  sum_superset_le A := by
    classical
    rw [sum_pushWeight, prod_const, sum_filter_eq_eventProb]
    refine (eventProb_mono h.nonneg fun Φ hΦ => ?_).trans
      (h.eventProb_forall_mem_label_le hp f L hL hN A)
    simpa only [subset_iff, mem_labelSet] using hΦ

end IsLocationStochastic

/-- **Local stochastic faults that exclude each other at every location** are local stochastic noise
on the locations, if the rates of the faults at every location sum to at most `p`. -/
theorem IsLocalStochastic.isLocationStochastic [DecidableEq ι] [DecidableEq Loc] {loc : ι → Loc}
    {w : Finset ι → ℝ} {q : ι → ℝ} {p : ℝ} (h : IsLocalStochastic w q)
    (hex : ∀ Φ, w Φ ≠ 0 → Set.InjOn loc Φ) (hq : ∀ l, ∑ μ with loc μ = l, q μ ≤ p) :
    IsLocationStochastic loc w p where
  nonneg := h.nonneg
  sum_eq_one := h.sum_eq_one
  exclusive := hex
  prob_le S := by
    have h1 := h.sum_forall_mem_label_le (fun μ => some (loc μ)) S
    rw [sum_filter_eq_eventProb] at h1
    simp only [Option.some.injEq] at h1
    rw [← prod_const]
    refine h1.trans (prod_le_prod₀ (fun l _ => linkRate_nonneg h.rate_nonneg l) fun l _ => ?_)
    simpa only [linkRate, Option.some.injEq] using hq l
