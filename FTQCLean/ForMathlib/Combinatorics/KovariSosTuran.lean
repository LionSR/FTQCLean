/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Group.Nat.Defs

/-!
# The Kővári–Sós–Turán theorem

Let `N : X → Finset Y` describe a bipartite graph (the neighbourhoods of the left vertices). It is
**`K_{s,t}`-free** if no `t` right vertices have `s` common neighbours.

**Theorem** (`KovariSosTuran.sum_choose_le`). If no `t`-set of right vertices has `s` common
neighbours, then `∑ₓ C(|N(x)|, t) ≤ (s - 1) C(|Y|, t)`: double count the pairs `(x, T)` with
`T ⊆ N(x)` a `t`-set.

**Corollary** (`KovariSosTuran.card_mul_choose_le`). If every left vertex has degree at least `d`,
then `|X| C(d, t) ≤ (s - 1) C(|Y|, t)`. For `s = t = 2` this is the `C₄`-free bound
`|X| d (d - 1) ≤ |Y| (|Y| - 1)`.

## References

* T. Kővári, V. T. Sós and P. Turán, *On a problem of K. Zarankiewicz*, Colloq. Math. 3 (1954).
-/

open Finset

namespace KovariSosTuran

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- The common neighbours of a set `T` of right vertices. -/
def common (N : X → Finset Y) (T : Finset Y) : Finset X := univ.filter fun x => T ⊆ N x

/-- **Double counting.** `∑ₓ C(|N(x)|, t) = ∑_{|T| = t} #{x : T ⊆ N(x)}`. -/
theorem sum_choose_eq (N : X → Finset Y) (t : ℕ) :
    ∑ x, (#(N x)).choose t = ∑ T ∈ powersetCard t univ, #(common N T) := by
  classical
  simp_rw [← card_powersetCard]
  rw [← card_sigma, ← card_sigma]
  refine card_bij' (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ (fun _ _ => rfl)
    (fun _ _ => rfl)
  · intro p hp
    simp only [mem_sigma, mem_univ, true_and, mem_powersetCard, common, mem_filter] at hp ⊢
    exact ⟨⟨subset_univ _, hp.2⟩, hp.1⟩
  · intro p hp
    simp only [mem_sigma, mem_univ, true_and, mem_powersetCard, common, mem_filter] at hp ⊢
    exact ⟨hp.2, hp.1.2⟩

/-- **Kővári–Sós–Turán.** -/
theorem sum_choose_le (N : X → Finset Y) {s t : ℕ}
    (hfree : ∀ T : Finset Y, #T = t → #(common N T) < s) :
    ∑ x, (#(N x)).choose t ≤ (s - 1) * (Fintype.card Y).choose t := by
  rw [sum_choose_eq, mul_comm, ← card_univ, ← card_powersetCard]
  refine (sum_le_sum fun T hT => ?_).trans_eq (sum_const_nat fun _ _ => rfl)
  have := hfree T (mem_powersetCard.mp hT).2
  change _ ≤ s - 1
  omega

/-- **Minimum-degree form.** -/
theorem card_mul_choose_le (N : X → Finset Y) {s t d : ℕ}
    (hfree : ∀ T : Finset Y, #T = t → #(common N T) < s) (hd : ∀ x, d ≤ #(N x)) :
    Fintype.card X * d.choose t ≤ (s - 1) * (Fintype.card Y).choose t := by
  refine le_trans ?_ (sum_choose_le N hfree)
  rw [← card_univ]
  exact (sum_const_nat fun _ _ => rfl).symm.trans_le
    (sum_le_sum fun x _ => Nat.choose_le_choose t (hd x))

end KovariSosTuran
