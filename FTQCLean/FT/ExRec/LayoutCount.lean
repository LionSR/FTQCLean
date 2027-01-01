/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.MultiBlock

/-!
# Counting the faults of an extended rectangle, block by block

The proofs of Theorem 14.1 for simulations with several blocks give every block `b` of a location
`j` the number of faults of the leading EC gadgets on `b`. A block has at most one link entering
`j`, so this is the number of faults of one gadget, and the numbers of the blocks add up to the
faults of the leading EC gadgets.

## Main statements

* `HilbertMB.Layout.sum_cons_lblk_eq`: the sum over the links entering `j` on the block of `k` has
  the single term `k`.
* `HilbertMB.Layout.sum_blk_sum_cons`: the sum over the blocks of `j` is the sum over the links
  entering `j`.
* `HilbertMB.Layout.sum_card_faults_le_card_faultsIn`: the faults of the parts of an exRec number at
  most the faults of the exRec.
* `HilbertMB.Layout.sum_card_faults_le`: a good exRec has at most `t` faults in its leading EC
  gadgets, its gadget and its trailing EC gadgets together.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 14.4 and Theorem 14.1.
-/

open Finset

namespace HilbertMB

namespace Layout

variable {n : ℕ} {B Lk : Type} [DecidableEq B] [Fintype Lk] (Λ : Layout n B Lk)

/-- A block has at most one link entering the location `j`. -/
theorem sum_cons_lblk_eq (f : Lk → ℕ) {j : Fin (n + 2)} {k : Lk} (hk : Λ.W.cons k = j) :
    ∑ k' ∈ univ.filter (fun k' => Λ.W.cons k' = j) with Λ.lblk k' = Λ.lblk k, f k' = f k := by
  refine sum_eq_single_of_mem k (by simp [hk]) fun k' hk' hne => ?_
  simp only [mem_filter, mem_univ, true_and] at hk'
  exact absurd hk'.2 (Λ.lblk_ne_of_live (Λ.live_of_cons_eq hk'.1) (Λ.live_of_cons_eq hk) hne)

/-- The links entering the location `j`, block by block. -/
theorem sum_blk_sum_cons (f : Lk → ℕ) (j : Fin (n + 2)) :
    ∑ b ∈ Λ.blk j, ∑ k ∈ univ.filter (fun k => Λ.W.cons k = j) with Λ.lblk k = b, f k =
      ∑ k ∈ univ.filter (fun k => Λ.W.cons k = j), f k :=
  sum_fiberwise_of_maps_to (fun k hk => (mem_filter.1 hk).2 ▸ Λ.lblk_cons k) f

variable [DecidableEq Lk] {Le Lg : Type} [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg]

omit [DecidableEq B] in
/-- The faults of the leading EC gadgets, of the gadget and of the trailing EC gadgets of an exRec
are different faults of the exRec. -/
theorem sum_card_faults_le_card_faultsIn {Φ : Finset (Site n Lk Le Lg)} {j : Fin (n + 2)}
    {cut : Lk → Bool} :
    ∑ k ∈ univ.filter (fun k => Λ.W.cons k = j), (ecFaults Φ k).card + (gadFaults Φ j).card +
      ∑ k ∈ univ.filter (fun k => Λ.W.prod k = j ∧ cut k = false), (ecFaults Φ k).card ≤
        (Λ.W.faultsIn Φ j cut).card := by
  have hdisj : Disjoint (univ.filter fun k => Λ.W.cons k = j)
      (univ.filter fun k => Λ.W.prod k = j ∧ cut k = false) := by
    refine disjoint_filter.2 fun k _ h1 h2 => ?_
    have := Λ.prod_lt_cons k
    rw [h1, h2.1] at this
    exact lt_irrefl _ this
  have h' := Λ.W.sum_card_le_card_faultsIn (Φ := Φ) (cut := cut) (univ.filter (fun k =>
      Λ.W.cons k = j) ∪ univ.filter fun k => Λ.W.prod k = j ∧ cut k = false)
    (fun k => ecFaults Φ k) (gadFaults Φ j)
    (fun k hk => by simpa using hk)
    (fun k _ a ha => (mem_filter.1 ha).2) fun a ha => (mem_filter.1 ha).2
  rw [sum_union hdisj] at h'
  omega

omit [DecidableEq B] in
/-- **The faults of a good exRec**, for the criterion of Definition 14.4. -/
theorem sum_card_faults_le {t : ℕ} {Φ : Finset (Site n Lk Le Lg)} {j : Fin (n + 2)}
    {cut : Lk → Bool}
    (h : ¬DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t j cut (Λ.W.faultsIn Φ j cut)) :
    ∑ k ∈ univ.filter (fun k => Λ.W.cons k = j), (ecFaults Φ k).card + (gadFaults Φ j).card +
      ∑ k ∈ univ.filter (fun k => Λ.W.prod k = j ∧ cut k = false), (ecFaults Φ k).card ≤ t := by
  simp only [DagExRec.Wiring.countBad, not_le] at h
  have := Λ.sum_card_faults_le_card_faultsIn (Φ := Φ) (j := j) (cut := cut)
  omega

end Layout

end HilbertMB
