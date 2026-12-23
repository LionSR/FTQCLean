/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Small dominating sets

A set `D` *dominates* `G` if every vertex is in `D` or adjacent to a vertex of `D`.

**Theorem** (`DominatingSet.exists_dominating_log`; Lovász 1975, Alon 1990). A graph on `n`
vertices with minimum degree `δ` has a dominating set of at most `n (1 + ln (δ + 1)) / (δ + 1)`
vertices.

**Proof** (Alon and Spencer, *The Probabilistic Method*, Theorem 1.2.2). Pick each vertex into `X`
independently with probability `p`, and add the set `Y` of vertices with no vertex of their closed
neighbourhood in `X`. Then `X ∪ Y` dominates, and `E |X ∪ Y| ≤ n p + n (1 - p)^(δ + 1)`
(`DominatingSet.exists_dominating`). Take `p = ln (δ + 1) / (δ + 1)` and `1 - p ≤ e^(-p)`.

The expectation is a finite weighted average over all subsets `X`, with weight
`p^|X| (1 - p)^(n - |X|)`; the weight of the subsets avoiding `A` is `(1 - p)^|A|`
(`DominatingSet.sum_weight_disjoint`).

## References

* L. Lovász, *On the ratio of optimal integral and fractional covers*, Discrete Math. 13 (1975).
* N. Alon, *Transversal numbers of uniform hypergraphs*, Graphs Combin. 6 (1990).
* N. Alon and J. H. Spencer, *The Probabilistic Method*, §1.2.
-/

open Finset

namespace DominatingSet

variable {V : Type*} [Fintype V]

/-- The weight of `X` when each vertex is chosen with probability `p`. -/
noncomputable def weight (p : ℝ) (X : Finset V) : ℝ := p ^ #X * (1 - p) ^ (Fintype.card V - #X)

theorem weight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (X : Finset V) : 0 ≤ weight p X :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

/-- The subsets avoiding `A` have total weight `(1 - p)^|A|`. -/
theorem sum_weight_disjoint [DecidableEq V] (p : ℝ) (A : Finset V) :
    ∑ X : Finset V, (if Disjoint X A then weight p X else 0) = (1 - p) ^ #A := by
  rw [← sum_filter]
  have hf : univ.filter (fun X : Finset V => Disjoint X A) = Aᶜ.powerset := by
    ext X
    simp [subset_compl_iff_disjoint_right]
  rw [hf]
  have hc : #Aᶜ + #A = Fintype.card V := by rw [card_compl]; have := card_le_univ A; omega
  have : ∀ X ∈ Aᶜ.powerset, weight p X = (1 - p) ^ #A * (p ^ #X * (1 - p) ^ (#Aᶜ - #X)) := by
    intro X hX
    have hle := card_le_card (mem_powerset.1 hX)
    unfold weight
    rw [show Fintype.card V - #X = #A + (#Aᶜ - #X) by omega, pow_add]
    ring
  rw [sum_congr rfl this, ← mul_sum, sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow, mul_one]

theorem sum_weight (p : ℝ) : ∑ X : Finset V, weight p X = 1 := by
  classical
  simpa using sum_weight_disjoint (V := V) p ∅

/-- Each vertex lies in `X` with probability `p`. -/
theorem sum_weight_mem [DecidableEq V] (p : ℝ) (v : V) :
    ∑ X : Finset V, (if v ∈ X then weight p X else 0) = p := by
  have h1 := sum_weight_disjoint (V := V) p {v}
  have h2 : ∀ X : Finset V, (if v ∈ X then weight p X else 0) =
      weight p X - (if Disjoint X {v} then weight p X else 0) := fun X => by
    by_cases hv : v ∈ X <;> simp [hv]
  rw [sum_congr rfl fun X _ => h2 X, sum_sub_distrib, sum_weight, h1, card_singleton, pow_one]
  ring

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `D` dominates `G`. -/
def Dominates (D : Finset V) : Prop := ∀ v, v ∈ D ∨ ∃ u ∈ D, G.Adj v u

/-- The closed neighbourhood of `v`. -/
def nbhd (v : V) : Finset V := insert v (G.neighborFinset v)

/-- The vertices not dominated by `X`. -/
def undominated (X : Finset V) : Finset V := {v | Disjoint (nbhd G v) X}

theorem dominates_union (X : Finset V) : Dominates G (X ∪ undominated G X) := by
  intro v
  by_cases h : Disjoint (nbhd G v) X
  · exact Or.inl (mem_union_right _ (mem_filter.2 ⟨mem_univ v, h⟩))
  · obtain ⟨u, hu1, hu2⟩ := not_disjoint_iff.1 h
    rcases mem_insert.1 hu1 with rfl | hu
    · exact Or.inl (mem_union_left _ hu2)
    · exact Or.inr ⟨u, mem_union_left _ hu2, (G.mem_neighborFinset v u).1 hu⟩

theorem card_nbhd (v : V) : #(nbhd G v) = G.degree v + 1 := by
  rw [nbhd, card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree]

variable {G}

omit [DecidableEq V] in
/-- **Alon–Spencer.** For `0 ≤ p ≤ 1` and minimum degree `δ` there is a dominating set of at most
`n p + n (1 - p)^(δ + 1)` vertices. -/
theorem exists_dominating {δ : ℕ} (hδ : ∀ v, δ ≤ G.degree v) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : ∃ D, Dominates G D ∧
      (#D : ℝ) ≤ Fintype.card V * p + Fintype.card V * (1 - p) ^ (δ + 1) := by
  classical
  set E : ℝ := Fintype.card V * p + Fintype.card V * (1 - p) ^ (δ + 1)
  let f : Finset V → ℝ := fun X => #X + #(undominated G X)
  have hsum : ∑ X : Finset V, weight p X * f X ≤ E := by
    have hf : ∀ X : Finset V, weight p X * f X = ∑ v, ((if v ∈ X then weight p X else 0) +
        (if Disjoint X (nbhd G v) then weight p X else 0)) := fun X => by
      have h1 : (#X : ℝ) = ∑ v, if v ∈ X then (1 : ℝ) else 0 := by simp
      have h2 : (#(undominated G X) : ℝ) = ∑ v, if Disjoint X (nbhd G v) then (1 : ℝ) else 0 := by
        simp [undominated, disjoint_comm]
      simp only [f]
      rw [h1, h2, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    rw [sum_congr rfl fun X _ => hf X, sum_comm, sum_congr rfl fun v _ => sum_add_distrib]
    simp_rw [sum_weight_mem, sum_weight_disjoint, card_nbhd]
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    have : ∑ v, (1 - p) ^ (G.degree v + 1) ≤ ∑ _v : V, (1 - p) ^ (δ + 1) :=
      sum_le_sum fun v _ =>
        pow_le_pow_of_le_one (by linarith) (by linarith) (by have := hδ v; omega)
    rw [sum_const, card_univ, nsmul_eq_mul] at this
    linarith
  by_contra hcon
  push Not at hcon
  have hlt : ∀ X : Finset V, E < f X := fun X => by
    have := hcon _ (dominates_union G X)
    exact this.trans_le (by simp only [f]; exact_mod_cast card_union_le _ _)
  obtain ⟨X₀, -, hX₀⟩ : ∃ X ∈ (univ : Finset (Finset V)), 0 < weight p X := by
    by_contra h
    push Not at h
    have := sum_weight (V := V) p
    have h0 : ∑ X : Finset V, weight p X ≤ 0 := sum_nonpos h
    linarith
  have : ∑ X : Finset V, weight p X * E < ∑ X : Finset V, weight p X * f X :=
    sum_lt_sum (fun X _ => mul_le_mul_of_nonneg_left (hlt X).le (weight_nonneg hp0 hp1 X))
      ⟨X₀, mem_univ _, mul_lt_mul_of_pos_left (hlt X₀) hX₀⟩
  rw [← sum_mul, sum_weight, one_mul] at this
  linarith

omit [DecidableEq V] in
/-- **Lovász, Alon.** A graph of minimum degree `δ` on `n` vertices has a dominating set of at most
`n (1 + ln (δ + 1)) / (δ + 1)` vertices. -/
theorem exists_dominating_log {δ : ℕ} (hδ : ∀ v, δ ≤ G.degree v) : ∃ D, Dominates G D ∧
    (#D : ℝ) ≤ Fintype.card V * (1 + Real.log (δ + 1)) / (δ + 1) := by
  set d : ℝ := δ + 1
  have hd : 1 ≤ d := by simp [d]
  have hd0 : 0 < d := by linarith
  set p := Real.log d / d
  have hp0 : 0 ≤ p := div_nonneg (Real.log_nonneg hd) hd0.le
  have hp1 : p ≤ 1 := by
    rw [div_le_one hd0]
    linarith [Real.log_le_sub_one_of_pos hd0]
  obtain ⟨D, hD, hcard⟩ := exists_dominating hδ hp0 hp1
  refine ⟨D, hD, hcard.trans ?_⟩
  have hexp : (1 - p) ^ (δ + 1) ≤ 1 / d := by
    calc (1 - p) ^ (δ + 1) ≤ Real.exp (-p) ^ (δ + 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) _
      _ = Real.exp (-(p * d)) := by
          rw [← Real.exp_natCast_mul]
          congr 1
          simp [d]
          ring
      _ = 1 / d := by
          rw [show p * d = Real.log d by simp [p, hd0.ne'], Real.exp_neg, Real.exp_log hd0,
            one_div]
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  calc (Fintype.card V : ℝ) * p + Fintype.card V * (1 - p) ^ (δ + 1)
      ≤ Fintype.card V * p + Fintype.card V * (1 / d) :=
        by gcongr
    _ = Fintype.card V * (1 + Real.log d) / d := by
        simp only [p]
        field_simp
        ring

end DominatingSet
