/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The Hoffman ratio bound

Let `G` be a `d`-regular graph on `n` vertices with adjacency matrix `A`, and let `τ ≥ 0` be such
that `A + τ I` is positive semidefinite (for instance `τ = -λ_min(A)`).

`HoffmanBound.hoffman`: **every independent set `S` satisfies `|S| (d + τ) ≤ n τ`**, i.e.
`α(G) ≤ n τ / (d + τ)` — with `τ = -λ_min` this is Hoffman's ratio bound
`α(G) ≤ n (-λ_min) / (d - λ_min)`.

**Proof.** Test positive semidefiniteness on the centred indicator `x = 1_S - (|S|/n) 1`. As `S`
is independent `1_Sᵀ A 1_S = 0`, and regularity gives `A 1 = d 1`; so
`xᵀ A x = -|S|² d / n` and `xᵀ x = |S| - |S|² / n`, and `0 ≤ xᵀ (A + τ I) x` rearranges to the
bound.

`HoffmanBound.hoffman_coloring`: consequently every proper colouring uses at least
`(d + τ) / τ = 1 + d / τ` colours (Hoffman's chromatic bound `χ ≥ 1 - d / λ_min`).

`HoffmanBound.top_psd`, `HoffmanBound.hoffman_top`: for the complete graph `A + I = J ⪰ 0`, and
the bound recovers `α(K_n) ≤ 1`.

## References

* A. J. Hoffman, *On eigenvalues and colorings of graphs*, in Graph Theory and its
  Applications (1970).
* W. H. Haemers, *Hoffman's ratio bound*, Linear Algebra Appl. 617 (2021).
-/

open Finset Matrix

namespace HoffmanBound

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `A + τ I` is positive semidefinite. -/
def PSDShift (τ : ℝ) : Prop := ∀ x : V → ℝ, 0 ≤ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) + τ * (x ⬝ᵥ x)

variable {G}

lemma nonneg_of_psdShift {τ : ℝ} (h : PSDShift G τ) (v : V) : 0 ≤ τ := by
  classical
  have := h (Pi.single v 1)
  simpa [SimpleGraph.dotProduct_mulVec_adjMatrix, Pi.single_apply] using this

omit [Fintype V] [DecidableRel G.Adj] in
lemma quad_indep [Fintype V] [DecidableRel G.Adj] [DecidableEq V] {s : Finset V}
    (hs : G.IsIndepSet (s : Set V)) :
    (fun v => if v ∈ s then (1 : ℝ) else 0) ⬝ᵥ
      (G.adjMatrix ℝ *ᵥ fun v => if v ∈ s then (1 : ℝ) else 0) = 0 := by
  rw [SimpleGraph.dotProduct_mulVec_adjMatrix]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hij : G.Adj i j
  · by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · exact absurd hij (hs (mem_coe.mpr hi) (mem_coe.mpr hj) hij.ne)
      · simp [hij, hj]
    · simp [hij, hi]
  · simp [hij]

/-- **Hoffman's ratio bound.** If `G` is `d`-regular and `A + τ I ⪰ 0`, every independent set
`S` satisfies `|S| (d + τ) ≤ n τ`. -/
theorem hoffman {d : ℕ} (hd : G.IsRegularOfDegree d) {τ : ℝ} (hτ : PSDShift G τ)
    {s : Finset V} (hs : G.IsIndepSet (s : Set V)) :
    (#s : ℝ) * (d + τ) ≤ Fintype.card V * τ := by
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  set k : ℝ := (#s : ℝ)
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · have : s = ∅ := eq_empty_of_isEmpty s
    simp [k, n, this]
  have : Nonempty V := ⟨v₀⟩
  have hτ0 := nonneg_of_psdShift hτ v₀
  have hn : 0 < n := by simp only [n]; exact_mod_cast Fintype.card_pos
  set a : V → ℝ := fun v => if v ∈ s then 1 else 0
  set o : V → ℝ := Function.const V 1
  set A := G.adjMatrix ℝ
  have hAo : A *ᵥ o = (d : ℝ) • o := by
    funext v
    simp [A, o, hd v]
  have hoA : o ᵥ* A = (d : ℝ) • o := by
    rw [← hAo, ← vecMul_transpose, SimpleGraph.transpose_adjMatrix]
  have hao : a ⬝ᵥ o = k := by simp [a, o, dotProduct, k]
  have haa : a ⬝ᵥ a = k := by simp [a, dotProduct, k]
  have hoo : o ⬝ᵥ o = n := by simp [o, dotProduct, n]
  have hoa : o ⬝ᵥ a = k := by rw [dotProduct_comm]; exact hao
  have haAa : a ⬝ᵥ (A *ᵥ a) = 0 := quad_indep hs
  set c := k / n
  have h := hτ (a - c • o)
  have expand : (a - c • o) ⬝ᵥ (A *ᵥ (a - c • o)) + τ * ((a - c • o) ⬝ᵥ (a - c • o)) =
      -(k ^ 2 * d / n) + τ * (k - k ^ 2 / n) := by
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, haAa, hAo, hao, haa, hoo, hoa]
    rw [dotProduct_mulVec, hoA]
    simp only [smul_dotProduct, smul_eq_mul, hoa]
    simp only [c]
    field_simp
    ring
  rw [expand] at h
  have key : 0 ≤ k * (τ * n - k * d - τ * k) := by
    have := mul_nonneg hn.le h
    have e : n * (-(k ^ 2 * d / n) + τ * (k - k ^ 2 / n)) = k * (τ * n - k * d - τ * k) := by
      field_simp
      ring
    linarith
  rcases (show (0 : ℝ) ≤ k from Nat.cast_nonneg _).eq_or_lt with hk | hk
  · rw [← hk]; nlinarith
  · have := (mul_nonneg_iff_of_pos_left hk).mp key
    nlinarith

/-- **Hoffman's chromatic bound.** If `G` is `d`-regular, `A + τ I ⪰ 0` and `V` is nonempty,
every proper colouring with colour set `α` satisfies `d + τ ≤ |α| τ`. -/
theorem hoffman_coloring [Nonempty V] {d : ℕ} (hd : G.IsRegularOfDegree d) {τ : ℝ}
    (hτ : PSDShift G τ) {α : Type*} [Fintype α] (C : G.Coloring α) :
    (d : ℝ) + τ ≤ Fintype.card α * τ := by
  classical
  have hcls : ∀ c : α, (#(univ.filter fun v => C v = c) : ℝ) * (d + τ) ≤
      Fintype.card V * τ := fun c => hoffman hd hτ fun u hu v hv _ huv => by
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
    exact C.valid huv (hu.trans hv.symm)
  have hsum : ∑ c : α, (#(univ.filter fun v => C v = c) : ℝ) = Fintype.card V := by
    have := card_eq_sum_card_fiberwise (f := C) (s := univ) (t := univ) (fun _ _ => mem_univ _)
    exact_mod_cast (by simpa using this.symm)
  have := sum_le_sum fun c (_ : c ∈ univ) => hcls c
  rw [← sum_mul, hsum, sum_const, card_univ, nsmul_eq_mul] at this
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  nlinarith

/-- For the complete graph, `A + I = J` is positive semidefinite. -/
theorem top_psd [DecidableEq V] : PSDShift (⊤ : SimpleGraph V) 1 := by
  intro x
  have : x ⬝ᵥ ((⊤ : SimpleGraph V).adjMatrix ℝ *ᵥ x) + 1 * (x ⬝ᵥ x) = (∑ v, x v) ^ 2 := by
    rw [SimpleGraph.dotProduct_mulVec_adjMatrix, sq, sum_mul_sum, one_mul, dotProduct,
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have e : ∀ j, x i * x j =
        (if (⊤ : SimpleGraph V).Adj i j then x i * x j else 0) +
          (if i = j then x i * x j else 0) := by
      intro j
      by_cases h : i = j <;> simp [h]
    rw [sum_congr rfl fun j _ => e j, sum_add_distrib, sum_ite_eq]
    simp
  rw [this]
  exact sq_nonneg _

omit [Fintype V] in
/-- Sanity check: Hoffman's bound gives `α(K_n) ≤ 1`. -/
theorem hoffman_top [Finite V] {s : Finset V} (hs : (⊤ : SimpleGraph V).IsIndepSet s) :
    #s ≤ 1 := by
  classical
  have := Fintype.ofFinite V
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · simp [eq_empty_of_isEmpty s]
  have : Nonempty V := ⟨v⟩
  have := hoffman SimpleGraph.IsRegularOfDegree.top top_psd hs
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
  rw [Nat.cast_sub h1, Nat.cast_one, sub_add_cancel, mul_one] at this
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have : (#s : ℝ) ≤ 1 := le_of_mul_le_mul_right (by linarith) hn
  exact_mod_cast this

end HoffmanBound
