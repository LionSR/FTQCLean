/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Sum

/-!
# Powers of the zeta function

Closed formulas for higher powers of `ζ`, a TODO in
`Mathlib.Combinatorics.Enumerative.IncidenceAlgebra`. `ζ^k(a, b)` counts multichains
`a = x₀ ≤ x₁ ≤ ⋯ ≤ x_k = b`.

* `ZetaPow.zeta_pow_succ_apply` : `ζ^(k+1)(a, b) = ∑_{a ≤ x ≤ b} ζ^k(a, x)`.
* `ZetaPow.zeta_pow_nat` : on `ℕ`, `ζ^(k+1)(a, b) = C(b - a + k, k)` (hockey stick).
* `ZetaPow.zeta_pow_finset` : on `Finset α`, `ζ^(k+1)(s, t) = (k + 1)^|t \ s|` for `s ⊆ t`
  (binomial theorem). For `k = 1` this recovers `card_Icc_finset`.
-/

open Finset IncidenceAlgebra

namespace ZetaPow

variable {𝕜 α : Type*}

/-- `ζ^(k+1)(a, b) = ∑_{a ≤ x ≤ b} ζ^k(a, x)`: the number of multichains grows by one step. -/
lemma zeta_pow_succ_apply [Semiring 𝕜] [Preorder α] [LocallyFiniteOrder α] [DecidableEq α]
    [DecidableLE α] (k : ℕ) (a b : α) :
    (zeta 𝕜 ^ (k + 1) : IncidenceAlgebra 𝕜 α) a b = ∑ x ∈ Icc a b, (zeta 𝕜 ^ k) a x := by
  rw [pow_succ, IncidenceAlgebra.mul_apply]
  refine sum_congr rfl fun x hx => ?_
  rw [zeta_of_le (mem_Icc.1 hx).2, mul_one]

/-- On the chain `ℕ`, `ζ^(k+1)(a, b) = C(b - a + k, k)`: the number of multichains
`a = x₀ ≤ x₁ ≤ ⋯ ≤ x_{k+1} = b`. -/
theorem zeta_pow_nat [Semiring 𝕜] (k : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (zeta 𝕜 ^ (k + 1) : IncidenceAlgebra 𝕜 ℕ) a b = ((b - a + k).choose k : 𝕜) := by
  induction k generalizing b with
  | zero => simp [zeta_of_le hab]
  | succ k ih =>
    rw [zeta_pow_succ_apply]
    have h1 : ∑ x ∈ Icc a b, (zeta 𝕜 ^ (k + 1) : IncidenceAlgebra 𝕜 ℕ) a x =
        ∑ x ∈ Icc a b, (((x - a + k).choose k : ℕ) : 𝕜) :=
      sum_congr rfl fun x hx => ih (mem_Icc.1 hx).1
    rw [h1, ← Nat.cast_sum]
    congr 1
    have h2 : ∑ x ∈ Icc a b, (x - a + k).choose k = ∑ m ∈ Icc k (b - a + k), m.choose k := by
      refine sum_nbij' (fun x => x - a + k) (fun m => m - k + a) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        simp only [mem_Icc] at hx ⊢
        omega
      · intro m hm
        simp only [mem_Icc] at hm ⊢
        omega
      · intro x hx
        simp only [mem_Icc] at hx
        omega
      · intro m hm
        simp only [mem_Icc] at hm
        omega
      · intro x _
        rfl
    rw [h2, Nat.sum_Icc_choose, add_assoc]

/-- On the Boolean lattice `Finset α`, `ζ^(k+1)(s, t) = (k + 1)^|t \ s|` for `s ⊆ t`: a
multichain `s = u₀ ⊆ ⋯ ⊆ u_{k+1} = t` assigns each element of `t \ s` the first step at which
it appears. -/
theorem zeta_pow_finset [CommSemiring 𝕜] [DecidableEq α] (k : ℕ) {s t : Finset α}
    (hst : s ⊆ t) :
    (zeta 𝕜 ^ (k + 1) : IncidenceAlgebra 𝕜 (Finset α)) s t = ((k + 1 : ℕ) : 𝕜) ^ #(t \ s) := by
  induction k generalizing t with
  | zero => simp [zeta_of_le hst]
  | succ k ih =>
    rw [zeta_pow_succ_apply]
    have h1 : ∑ u ∈ Icc s t, (zeta 𝕜 ^ (k + 1) : IncidenceAlgebra 𝕜 (Finset α)) s u =
        ∑ u ∈ Icc s t, ((k + 1 : ℕ) : 𝕜) ^ #(u \ s) :=
      sum_congr rfl fun u hu => ih (mem_Icc.1 hu).1
    rw [h1, Icc_eq_image_powerset hst, sum_image]
    · have h2 : ∑ v ∈ (t \ s).powerset, ((k + 1 : ℕ) : 𝕜) ^ #((s ∪ v) \ s) =
          ∑ v ∈ (t \ s).powerset, ((k + 1 : ℕ) : 𝕜) ^ #v * 1 ^ (#(t \ s) - #v) := by
        refine sum_congr rfl fun v hv => ?_
        rw [one_pow, mul_one]
        congr 2
        rw [union_sdiff_left]
        exact sdiff_eq_self_of_disjoint (disjoint_of_subset_left (mem_powerset.1 hv)
          disjoint_sdiff_self_left)
      rw [h2, sum_pow_mul_eq_add_pow]
      push_cast
      ring
    · intro v hv w hw h
      have hv' := disjoint_of_subset_left (mem_powerset.1 hv) (disjoint_sdiff_self_left)
      have hw' := disjoint_of_subset_left (mem_powerset.1 hw) (disjoint_sdiff_self_left)
      have := congrArg (· \ s) h
      simp only [union_sdiff_left] at this
      rwa [sdiff_eq_self_of_disjoint hv', sdiff_eq_self_of_disjoint hw'] at this

end ZetaPow
