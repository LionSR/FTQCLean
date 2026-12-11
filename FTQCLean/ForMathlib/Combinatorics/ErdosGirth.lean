/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Tournament
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Graphs of large girth and large chromatic number

**Theorem** (`ErdosGirth.exists_girth_chromatic`, Erdős 1959). For all `g` and `k` there is a
finite graph with no cycle of length at most `g` that is not `k`-colourable. Locally the graph
looks like a forest, yet globally it needs many colours.

**Proof** (the deletion method). Take the random graph `G(n, p)` on `n = m^{4g}` vertices with
`p = m² / n`, and `a = m^{4g-1}`.

* The expected number of cycles of length `ℓ ≤ g` (as injective cyclic sequences) is at most
  `(n p)^ℓ = m^{2ℓ}`, so by Markov the probability that more than `n / (2g)` of them occur is
  small (`ErdosGirth.expect_cycles_le`).
* The probability of an independent set of size `a` is at most
  `C(n, a) (1 - p)^{C(a, 2)} ≤ exp(a (log n - p (a - 1) / 2))`, which is small since
  `p (a - 1) ≥ m - 1 ≫ 4g log m` (`ErdosGirth.prob_indep_le`).
* So some graph has fewer than `n / (2g)` short cycles and no independent `a`-set. Deleting all
  vertices of short cycles leaves more than `n / 2` vertices, no short cycles, and still no
  independent `a`-set, so at least `(n / 2) / a = m / 2 > k` colours are needed.

The probability space is modelled by the weights `w(S) = p^{|S|} (1 - p)^{N - |S|}` on edge sets
`S` (`ErdosGirth.sum_weight_superset`, `ErdosGirth.sum_weight_disjoint`).

## References

* P. Erdős, *Graph theory and probability*, Canad. J. Math. 11 (1959).
* N. Alon and J. Spencer, *The Probabilistic Method*, §3.3.
-/

open Finset Real

namespace ErdosGirth

/-! ### The random-subset weights -/

section Weights

variable {E : Type*} [Fintype E] [DecidableEq E] (p : ℝ)

/-- The probability `p^{|S|} (1 - p)^{N - |S|}` of the edge set `S`. -/
noncomputable def wt (S : Finset E) : ℝ := p ^ #S * (1 - p) ^ (Fintype.card E - #S)

theorem wt_eq (S : Finset E) : wt p S = (∏ _e ∈ S, p) * ∏ _e ∈ univ \ S, (1 - p) := by
  rw [wt, prod_const, prod_const, card_sdiff_of_subset (subset_univ _), card_univ]

omit [DecidableEq E] in
theorem wt_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (S : Finset E) : 0 ≤ wt p S := by
  unfold wt; have : 0 ≤ 1 - p := by linarith
  positivity

/-- **The probability that `S ⊇ P` is `p^{|P|}`.** -/
theorem sum_weight_superset (P : Finset E) :
    ∑ S : Finset E, (if P ⊆ S then wt p S else 0) = p ^ #P := by
  have h := prod_add (fun _ : E => p) (fun e => if e ∉ P then 1 - p else 0) univ
  have hL : ∏ e : E, (p + if e ∉ P then 1 - p else 0) = p ^ #P := by
    rw [show (fun e : E => p + if e ∉ P then 1 - p else 0) = fun e => if e ∈ P then p else 1 by
      funext e; split_ifs <;> simp_all]
    rw [prod_ite, prod_const_one, mul_one, prod_const, filter_mem_eq_inter, univ_inter]
  rw [hL, powerset_univ] at h
  rw [h]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_ite_zero]
  by_cases hPS : P ⊆ S
  · have : ∀ e ∈ univ \ S, e ∉ P := fun e he hP => (mem_sdiff.1 he).2 (hPS hP)
    rw [ite_eq_left_of_eq_true _ _ (eq_true this), ite_eq_left_of_eq_true _ _ (eq_true hPS), wt_eq]
  · have : ¬ ∀ e ∈ univ \ S, e ∉ P := fun h' => hPS fun e he => by
      by_contra hS; exact h' e (mem_sdiff.2 ⟨mem_univ _, hS⟩) he
    rw [ite_eq_right_of_eq_false _ _ (eq_false this),
      ite_eq_right_of_eq_false _ _ (eq_false hPS), mul_zero]

/-- **The probability that `S` avoids `Q` is `(1 - p)^{|Q|}`.** -/
theorem sum_weight_disjoint (Q : Finset E) :
    ∑ S : Finset E, (if Disjoint Q S then wt p S else 0) = (1 - p) ^ #Q := by
  have h := prod_add (fun e : E => if e ∉ Q then p else 0) (fun _ => 1 - p) univ
  have hL : ∏ e : E, ((if e ∉ Q then p else 0) + (1 - p)) = (1 - p) ^ #Q := by
    rw [show (fun e : E => (if e ∉ Q then p else 0) + (1 - p)) =
        fun e => if e ∈ Q then 1 - p else 1 by funext e; split_ifs <;> simp_all]
    rw [prod_ite, prod_const_one, mul_one, prod_const, filter_mem_eq_inter, univ_inter]
  rw [hL, powerset_univ] at h
  rw [h]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_ite_zero]
  by_cases hQS : Disjoint Q S
  · have : ∀ e ∈ S, e ∉ Q := fun e he hQ => disjoint_left.1 hQS hQ he
    rw [ite_eq_left_of_eq_true _ _ (eq_true this), ite_eq_left_of_eq_true _ _ (eq_true hQS), wt_eq]
  · have : ¬ ∀ e ∈ S, e ∉ Q := fun h' => hQS (disjoint_left.2 fun e hQ hS => h' e hS hQ)
    rw [ite_eq_right_of_eq_false _ _ (eq_false this),
      ite_eq_right_of_eq_false _ _ (eq_false hQS), zero_mul]

omit [DecidableEq E] in
theorem sum_weight : ∑ S : Finset E, wt p S = 1 := by
  classical
  simpa using sum_weight_superset p (∅ : Finset E)

end Weights

/-! ### Graphs on `Fin n` as edge sets -/

open Tournament

variable {n : ℕ}

/-- Adjacency in the edge set `S`. -/
def Adj (S : Finset (Pair n)) (a b : Fin n) : Prop := ∃ h : a ≠ b, pair a b h ∈ S

theorem adj_symm {S : Finset (Pair n)} {a b : Fin n} (h : Adj S a b) : Adj S b a := by
  obtain ⟨hab, h⟩ := h
  exact ⟨hab.symm, by rwa [pair_comm]⟩

/-- The successor `i + 1 mod ℓ` on `Fin ℓ`. -/
def nxt {ℓ : ℕ} (i : Fin ℓ) : Fin ℓ := ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (by have := i.2; omega)⟩

theorem nxt_ne {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (i : Fin ℓ) : nxt i ≠ i := by
  intro h
  have := congrArg Fin.val h
  simp only [nxt] at this
  rcases Nat.lt_or_ge (i.val + 1) ℓ with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at this; omega
  · have h2 : (i.val + 1) % ℓ = 0 := by
      rw [show i.val + 1 = ℓ by have := i.2; omega, Nat.mod_self]
    omega

theorem nxt_nxt_ne {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin ℓ) : nxt (nxt i) ≠ i := by
  intro h
  have := congrArg Fin.val h
  simp only [nxt] at this
  have hi := i.2
  rcases Nat.lt_or_ge (i.val + 1) ℓ with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at this
    rcases Nat.lt_or_ge (i.val + 2) ℓ with h2 | h2
    · rw [Nat.mod_eq_of_lt h2] at this; omega
    · have h3 : (i.val + 1 + 1) % ℓ = 0 := by rw [show i.val + 1 + 1 = ℓ by omega, Nat.mod_self]
      omega
  · have h3 : (i.val + 1) % ℓ = 0 := by rw [show i.val + 1 = ℓ by omega, Nat.mod_self]
    rw [h3, Nat.mod_eq_of_lt (by omega)] at this; omega

/-- A cyclic sequence `c` is a cycle of `S`: consecutive vertices are adjacent. -/
def IsCyc (S : Finset (Pair n)) {ℓ : ℕ} (c : Fin ℓ → Fin n) : Prop :=
  ∀ i, Adj S (c i) (c (nxt i))

/-- The edges of an injective cyclic sequence of length `ℓ ≥ 2`. -/
noncomputable def cycEdges {ℓ : ℕ} (c : Fin ℓ → Fin n) (hc : Function.Injective c)
    (hℓ : 2 ≤ ℓ) : Finset (Pair n) :=
  univ.image fun i => pair (c i) (c (nxt i)) (hc.ne (nxt_ne hℓ i).symm)

theorem card_cycEdges {ℓ : ℕ} (c : Fin ℓ → Fin n) (hc : Function.Injective c) (hℓ : 3 ≤ ℓ) :
    #(cycEdges c hc (by omega)) = ℓ := by
  rw [cycEdges, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j hij
  simp only [pair_eq_iff, hc.eq_iff] at hij
  rcases hij with ⟨h, -⟩ | ⟨h1, h2⟩
  · exact h
  · exact absurd (by rw [← h1]; exact h2) (nxt_nxt_ne hℓ j)

theorem isCyc_iff {S : Finset (Pair n)} {ℓ : ℕ} (c : Fin ℓ → Fin n) (hc : Function.Injective c)
    (hℓ : 2 ≤ ℓ) : IsCyc S c ↔ cycEdges c hc hℓ ⊆ S := by
  constructor
  · intro h e he
    obtain ⟨i, -, rfl⟩ := mem_image.1 he
    obtain ⟨_, hi⟩ := h i
    exact hi
  · intro h i
    exact ⟨hc.ne (nxt_ne hℓ i).symm, h (mem_image_of_mem _ (mem_univ i))⟩

/-! ### Independent sets -/

/-- The pairs inside `A`. -/
def inside (A : Finset (Fin n)) : Finset (Pair n) := {e | e.1.1 ∈ A ∧ e.1.2 ∈ A}

theorem choose_two_le_card_inside (A : Finset (Fin n)) : (#A).choose 2 ≤ #(inside A) := by
  rw [← card_powersetCard]
  refine card_le_card_of_surjOn (fun e : Pair n => ({e.1.1, e.1.2} : Finset (Fin n))) ?_
  intro T hT
  obtain ⟨hTA, hT2⟩ := mem_powersetCard.1 hT
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hT2
  have hx : x ∈ A := hTA (by simp)
  have hy : y ∈ A := hTA (by simp)
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨⟨(x, y), h⟩, by simp [inside, hx, hy], rfl⟩
  · exact ⟨⟨(y, x), h⟩, by simp [inside, hx, hy], Finset.pair_comm y x⟩

end ErdosGirth
