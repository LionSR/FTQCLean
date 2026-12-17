/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Vickrey–Clarke–Groves mechanism is truthful

Agents `N` (finitely many) choose among finitely many outcomes `O`. Agent `i` has a private
valuation `v i : O → ℝ` and reports a bid `b i : O → ℝ`. The **VCG mechanism** picks a
welfare-maximising outcome `VCG.opt b ∈ argmax_o ∑ⱼ b j o` and charges agent `i` the
**Clarke pivot payment**
`VCG.pay i b = max_o ∑_{j ≠ i} b j o - ∑_{j ≠ i} b j (opt b)`,
the externality it imposes on the others.

* `VCG.truthful` (**dominant-strategy incentive compatibility**; Vickrey 1961, Clarke 1971,
  Groves 1973): whatever the others report, agent `i` maximises its utility
  `v i (opt b) - pay i b` by reporting `b i = v i`.
* `VCG.pay_nonneg`: no agent is paid (no positive transfers).
* `VCG.utility_nonneg` (**individual rationality**): with nonnegative valuations, truthful
  agents get nonnegative utility.
* `VCG.vickrey_truthful`: in particular the **second-price (Vickrey) auction** for one item,
  the VCG mechanism with outcomes "agent `k` wins", is truthful.

## References

* W. Vickrey, *Counterspeculation, auctions, and competitive sealed tenders*, J. Finance 16
  (1961).
* E. H. Clarke, *Multipart pricing of public goods*, Public Choice 11 (1971).
* T. Groves, *Incentives in teams*, Econometrica 41 (1973).
* N. Nisan et al., *Algorithmic Game Theory*, CUP 2007, §9.3.
-/

open Finset Function

namespace VCG

variable {N O : Type*} [Fintype N] [DecidableEq N] [Fintype O] [Nonempty O]

/-- A welfare-maximising outcome for the bids `b`. -/
noncomputable def opt (b : N → O → ℝ) : O :=
  (exists_max_image univ (fun o => ∑ j, b j o) univ_nonempty).choose

omit [DecidableEq N] in
theorem opt_max (b : N → O → ℝ) (o : O) : ∑ j, b j o ≤ ∑ j, b j (opt b) :=
  (exists_max_image univ (fun o => ∑ j, b j o) univ_nonempty).choose_spec.2 o (mem_univ o)

/-- The best welfare of the others, `max_o ∑_{j ≠ i} b j o`. -/
noncomputable def others (i : N) (b : N → O → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun o => ∑ j ∈ univ.erase i, b j o

/-- The Clarke pivot payment. -/
noncomputable def pay (i : N) (b : N → O → ℝ) : ℝ :=
  others i b - ∑ j ∈ univ.erase i, b j (opt b)

/-- Utility of agent `i` with true valuation `v i` when bids are `b`. -/
noncomputable def utility (v : N → O → ℝ) (i : N) (b : N → O → ℝ) : ℝ :=
  v i (opt b) - pay i b

omit [Fintype O] [Nonempty O] in
theorem sum_erase_update (b : N → O → ℝ) (i : N) (x : O → ℝ) (o : O) :
    ∑ j ∈ univ.erase i, update b i x j o = ∑ j ∈ univ.erase i, b j o :=
  sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]

theorem others_update (b : N → O → ℝ) (i : N) (x : O → ℝ) :
    others i (update b i x) = others i b := by
  simp only [others, sum_erase_update]

omit [Fintype O] [Nonempty O] in
theorem sum_update (b : N → O → ℝ) (i : N) (x : O → ℝ) (o : O) :
    ∑ j, update b i x j o = x o + ∑ j ∈ univ.erase i, b j o := by
  rw [← add_sum_erase univ (fun j => update b i x j o) (mem_univ i), update_self,
    sum_erase_update]

/-- Utility is the reporter's true welfare at the chosen outcome, minus a term it cannot
affect. -/
theorem utility_update (v : N → O → ℝ) (i : N) (b : N → O → ℝ) (x : O → ℝ) :
    utility v i (update b i x) =
      v i (opt (update b i x)) + ∑ j ∈ univ.erase i, b j (opt (update b i x)) - others i b := by
  simp only [utility, pay, others_update, sum_erase_update]
  ring

/-- **VCG is truthful**: reporting the true valuation is a dominant strategy. -/
theorem truthful (v : N → O → ℝ) (i : N) (b : N → O → ℝ) (x : O → ℝ) :
    utility v i (update b i x) ≤ utility v i (update b i (v i)) := by
  rw [utility_update, utility_update]
  have h := opt_max (update b i (v i)) (opt (update b i x))
  rw [sum_update, sum_update] at h
  linarith

/-- **No positive transfers**: VCG payments are nonnegative. -/
theorem pay_nonneg (i : N) (b : N → O → ℝ) : 0 ≤ pay i b := by
  rw [pay, sub_nonneg]
  exact le_sup' (fun o => ∑ j ∈ univ.erase i, b j o) (mem_univ (opt b))

/-- **Individual rationality**: with nonnegative valuations, a truthful agent's utility is
nonnegative. -/
theorem utility_nonneg (v : N → O → ℝ) (hv : ∀ i o, 0 ≤ v i o) (i : N) (b : N → O → ℝ) :
    0 ≤ utility v i (update b i (v i)) := by
  rw [utility_update]
  obtain ⟨o, -, ho⟩ := exists_max_image univ (fun o => ∑ j ∈ univ.erase i, b j o) univ_nonempty
  have hothers : others i b = ∑ j ∈ univ.erase i, b j o :=
    le_antisymm (sup'_le _ _ fun o' _ => ho o' (mem_univ o'))
      (le_sup' (fun o => ∑ j ∈ univ.erase i, b j o) (mem_univ o))
  have h := opt_max (update b i (v i)) o
  rw [sum_update, sum_update] at h
  rw [hothers]
  linarith [hv i o]

section Vickrey

/-- The single-item auction as a VCG instance: outcome `k` means "agent `k` gets the item",
and agent `i` with value `t i` values outcome `k` at `t i` if `k = i` and `0` otherwise. -/
def itemVal (t : N → ℝ) (i k : N) : ℝ := if k = i then t i else 0

/-- **The second-price auction is truthful.** Bidding one's true value `t i` is a dominant
strategy, whatever single-item bids `s` the others submit. -/
theorem vickrey_truthful [Nonempty N] (t : N → ℝ) (i : N) (s : N → ℝ) (x : ℝ) :
    utility (itemVal t) i (update (itemVal s) i (itemVal (update s i x) i)) ≤
      utility (itemVal t) i (update (itemVal s) i (itemVal t i)) :=
  truthful (itemVal t) i (itemVal s) _

end Vickrey

end VCG
