/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.LovaszLocalLemma
import Mathlib.Logic.Equiv.Fintype

/-!
# The variable version of the Local Lemma, hypergraph colouring and `k`-SAT

Take independent uniformly random bits `ω : V → Bool`.

* **Independence** (`LLL.card_inter_mul`). If `A` depends only on the bits in `X` and `E` only on
  the bits outside `X`, then `|A ∩ E| · 2^|V| = |A| · |E|`. Split `ω` into its restrictions to
  `X` and to its complement.
* **Variable version** (`LLL.exists_avoid_var`). If each bad event `A_i` depends only on the bits
  in `X_i`, has probability at most `p`, and `X_i` meets at most `d` other `X_j`, then
  `e p (d + 1) ≤ 1` implies that some `ω` avoids every `A_i`.
* **Property B** (`LLL.exists_two_coloring`, Erdős–Lovász). A hypergraph whose edges have `k ≥ 1`
  vertices and each meet at most `d` other edges, with `e (d + 1) ≤ 2^{k - 1}`, has a
  `2`-colouring with no monochromatic edge.
* **`k`-SAT** (`LLL.exists_satisfying`). A CNF formula whose clauses each have `k` distinct
  variables and share variables with at most `d` other clauses, with `e (d + 1) ≤ 2^k`, is
  satisfiable.

## References

* P. Erdős and L. Lovász, *Problems and results on 3-chromatic hypergraphs and some related
  questions*, in Infinite and Finite Sets (1975).
* N. Alon and J. H. Spencer, *The Probabilistic Method*, 4th ed., Wiley (2016), Ch. 5.
-/

open Finset

namespace LLL

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Splitting an assignment into its restrictions to `X` and to the complement. -/
def split (X : Finset V) : (V → Bool) ≃ ({v // v ∈ X} → Bool) × ({v // v ∉ X} → Bool) :=
  Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool

/-- `A` depends only on the bits in `X`. -/
def DependsOn (X : Finset V) (A : Finset (V → Bool)) : Prop :=
  ∀ ω ω', (∀ v ∈ X, ω v = ω' v) → (ω ∈ A ↔ ω' ∈ A)

/-- `E` depends only on the bits outside `X`. -/
def DependsOff (X : Finset V) (E : Finset (V → Bool)) : Prop :=
  ∀ ω ω', (∀ v ∉ X, ω v = ω' v) → (ω ∈ E ↔ ω' ∈ E)

theorem card_filter_split (X : Finset V)
    (q : ({v // v ∈ X} → Bool) × ({v // v ∉ X} → Bool) → Prop) [DecidablePred q] :
    #(univ.filter fun ω => q (split X ω)) = #(univ.filter q) := by
  refine card_nbij' (split X) (split X).symm (fun ω hω => ?_) (fun p hp => ?_)
    (fun ω _ => (split X).symm_apply_apply ω) (fun p _ => (split X).apply_symm_apply p)
  · simpa using hω
  · simpa using hp

/-- **Independence of events on disjoint sets of bits:** `|A ∩ E| · 2^|V| = |A| · |E|`. -/
theorem card_inter_mul {X : Finset V} {A E : Finset (V → Bool)} (hA : DependsOn X A)
    (hE : DependsOff X E) : #(A ∩ E) * Fintype.card (V → Bool) = #A * #E := by
  set A' := univ.filter fun a => (split X).symm (a, fun _ => false) ∈ A
  set E' := univ.filter fun b => (split X).symm (fun _ => false, b) ∈ E
  have hmemA : ∀ ω, ω ∈ A ↔ (split X ω).1 ∈ A' := by
    intro ω
    simp only [A', mem_filter, mem_univ, true_and]
    refine hA _ _ fun v hv => ?_
    simp [split, Equiv.piEquivPiSubtypeProd, hv]
  have hmemE : ∀ ω, ω ∈ E ↔ (split X ω).2 ∈ E' := by
    intro ω
    simp only [E', mem_filter, mem_univ, true_and]
    refine hE _ _ fun v hv => ?_
    simp [split, Equiv.piEquivPiSubtypeProd, hv]
  have h1 : #(A ∩ E) = #A' * #E' := by
    have : A ∩ E = univ.filter fun ω => (split X ω).1 ∈ A' ∧ (split X ω).2 ∈ E' := by
      ext ω
      simp [hmemA, hmemE]
    rw [this, card_filter_split X (fun p => p.1 ∈ A' ∧ p.2 ∈ E'), ← card_product]
    congr 1
    ext p
    simp
  have h2 : #A = #A' * Fintype.card ({v // v ∉ X} → Bool) := by
    have : A = univ.filter fun ω => (split X ω).1 ∈ A' := by
      ext ω
      simp [hmemA]
    rw [this, card_filter_split X (fun p => p.1 ∈ A'), ← card_univ, ← card_product]
    congr 1
    ext p
    simp
  have h3 : #E = Fintype.card ({v // v ∈ X} → Bool) * #E' := by
    have : E = univ.filter fun ω => (split X ω).2 ∈ E' := by
      ext ω
      simp [hmemE]
    rw [this, card_filter_split X (fun p => p.2 ∈ E'), ← card_univ, ← card_product]
    congr 1
    ext p
    simp
  have h4 : Fintype.card (V → Bool) =
      Fintype.card ({v // v ∈ X} → Bool) * Fintype.card ({v // v ∉ X} → Bool) := by
    rw [Fintype.card_congr (split X), Fintype.card_prod]
  rw [h1, h2, h3, h4]
  ring

/-- **The variable version of the Local Lemma.** -/
theorem exists_avoid_var {ι : Type*} [Fintype ι] [DecidableEq ι] (X : ι → Finset V)
    (A : ι → Finset (V → Bool)) (hA : ∀ i, DependsOn (X i) (A i)) {p : ℝ} {d : ℕ}
    (hp : ∀ i, (#(A i) : ℝ) ≤ p * Fintype.card (V → Bool))
    (hd : ∀ i, #(univ.filter fun j => j ≠ i ∧ ¬ Disjoint (X i) (X j)) ≤ d)
    (he : Real.exp 1 * p * (d + 1) ≤ 1) : ∃ ω, ∀ i, ω ∉ A i := by
  set Γ : ι → Finset ι := fun i => univ.filter fun j => j ≠ i ∧ ¬ Disjoint (X i) (X j)
  have hN : (0 : ℝ) < Fintype.card (V → Bool) := by exact_mod_cast Fintype.card_pos
  have hw : ∀ E : Finset (V → Bool), w (fun _ => (1 : ℝ)) E = #E := fun E => by
    simp [w]
  refine exists_avoid_symm (m := fun _ => (1 : ℝ)) (Γ := Γ) (fun _ => zero_le_one)
    (by rw [hw, card_univ]; exact hN) hd (fun i S hS hi => ?_) he
  -- the event `avoid S` depends only on bits outside `X i`
  have hoff : DependsOff (X i) (avoid A S) := by
    intro ω ω' h
    simp only [avoid, mem_filter, mem_univ, true_and]
    refine forall₂_congr fun j hj => not_congr (hA j ω ω' fun v hv => h v fun hvi => ?_)
    have hjΓ : j ∉ Γ i := disjoint_left.1 hS hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp only [Γ, mem_filter, mem_univ, true_and, not_and, not_not] at hjΓ
    exact disjoint_left.1 (hjΓ hji) hvi hv
  have hind := card_inter_mul (hA i) hoff
  rw [hw, hw]
  have hcast : (#(A i ∩ avoid A S) : ℝ) * Fintype.card (V → Bool) =
      #(A i) * #(avoid A S) := by exact_mod_cast hind
  have hle : (#(A i) : ℝ) * #(avoid A S) ≤ p * Fintype.card (V → Bool) * #(avoid A S) :=
    mul_le_mul_of_nonneg_right (hp i) (Nat.cast_nonneg _)
  have : (#(A i ∩ avoid A S) : ℝ) * Fintype.card (V → Bool) ≤
      (p * #(avoid A S)) * Fintype.card (V → Bool) := by
    rw [hcast]
    linarith
  exact le_of_mul_le_mul_right this hN

/-- The assignments agreeing with a pattern `σ` on `X`. -/
theorem card_filter_eq_on (X : Finset V) (σ : V → Bool) :
    #(univ.filter fun ω : V → Bool => ∀ v ∈ X, ω v = σ v) * 2 ^ #X =
      Fintype.card (V → Bool) := by
  have h := card_filter_split X (fun p => ∀ v : {v // v ∈ X}, p.1 v = σ v)
  have hl : (univ.filter fun ω : V → Bool => ∀ v ∈ X, ω v = σ v) =
      univ.filter fun ω => ∀ v : {v // v ∈ X}, (split X ω).1 v = σ v := by
    ext ω
    simp [split, Equiv.piEquivPiSubtypeProd]
  have hr : (univ.filter fun p : ({v // v ∈ X} → Bool) × ({v // v ∉ X} → Bool) =>
      ∀ v : {v // v ∈ X}, p.1 v = σ v) =
      ({fun v : {v // v ∈ X} => σ v.val} : Finset ({v // v ∈ X} → Bool)) ×ˢ
        (univ : Finset ({v // v ∉ X} → Bool)) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]
    exact ⟨fun h => funext h, fun h v => by rw [h]⟩
  rw [hl, h, hr, card_product, card_singleton, one_mul, card_univ,
    Fintype.card_congr (split X), Fintype.card_prod]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  ring

omit [Fintype V] in
/-- **Property B (Erdős–Lovász).** If every edge has `k ≥ 1` vertices and meets at most `d`
other edges, and `e (d + 1) ≤ 2^{k - 1}`, some `2`-colouring has no monochromatic edge. -/
theorem exists_two_coloring [Finite V] {ι : Type*} [Fintype ι] [DecidableEq ι] (X : ι → Finset V)
    {k d : ℕ} (hk : 1 ≤ k) (hX : ∀ i, #(X i) = k)
    (hd : ∀ i, #(univ.filter fun j => j ≠ i ∧ ¬ Disjoint (X i) (X j)) ≤ d)
    (he : Real.exp 1 * (d + 1) ≤ 2 ^ (k - 1)) :
    ∃ c : V → Bool, ∀ i, (∃ v ∈ X i, c v = true) ∧ ∃ v ∈ X i, c v = false := by
  cases nonempty_fintype V
  set A : ι → Finset (V → Bool) := fun i =>
    univ.filter fun ω => (∀ v ∈ X i, ω v = true) ∨ ∀ v ∈ X i, ω v = false
  have hA : ∀ i, DependsOn (X i) (A i) := by
    intro i ω ω' h
    simp only [A, mem_filter, mem_univ, true_and]
    constructor <;> rintro (h' | h') <;> [left; right; left; right] <;>
      intro v hv <;> [rw [← h v hv]; rw [← h v hv]; rw [h v hv]; rw [h v hv]] <;> exact h' v hv
  have hcard : ∀ i, #(A i) * 2 ^ k ≤ 2 * Fintype.card (V → Bool) := by
    intro i
    have h1 := card_filter_eq_on (X i) (fun _ => true)
    have h2 := card_filter_eq_on (X i) (fun _ => false)
    rw [hX] at h1 h2
    set T := univ.filter fun ω : V → Bool => ∀ v ∈ X i, ω v = true
    set F := univ.filter fun ω : V → Bool => ∀ v ∈ X i, ω v = false
    have : A i = T ∪ F := by
      ext ω
      simp [A, T, F]
    rw [this]
    calc #(T ∪ F) * 2 ^ k ≤ (#T + #F) * 2 ^ k := Nat.mul_le_mul_right _ (card_union_le T F)
      _ = 2 * Fintype.card (V → Bool) := by rw [add_mul, h1, h2]; ring
  have hpow : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  obtain ⟨c, hc⟩ := exists_avoid_var X A hA (p := 1 / 2 ^ (k - 1)) (d := d) (fun i => by
      have h := hcard i
      have hcast : (#(A i) : ℝ) * 2 ^ k ≤ 2 * Fintype.card (V → Bool) := by exact_mod_cast h
      rw [hpow] at hcast
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      linarith) hd (by
      rw [mul_one_div, div_mul_eq_mul_div, div_le_one (by positivity)]
      exact he)
  refine ⟨c, fun i => ?_⟩
  have := hc i
  simp only [A, mem_filter, mem_univ, true_and, not_or, not_forall] at this
  obtain ⟨⟨v, hv, hv'⟩, ⟨u, hu, hu'⟩⟩ := this
  refine ⟨⟨u, hu, ?_⟩, ⟨v, hv, ?_⟩⟩
  · simpa using hu'
  · simpa using hv'

omit [Fintype V] in
/-- **`k`-SAT via the Local Lemma.** Clause `i` has the `k` variables `X i` and is violated
exactly by the assignments agreeing with `σ i` on `X i`. If each clause shares variables with at
most `d` others and `e (d + 1) ≤ 2^k`, some assignment satisfies every clause. -/
theorem exists_satisfying [Finite V] {ι : Type*} [Fintype ι] [DecidableEq ι] (X : ι → Finset V)
    (σ : ι → V → Bool) {k d : ℕ} (hX : ∀ i, #(X i) = k)
    (hd : ∀ i, #(univ.filter fun j => j ≠ i ∧ ¬ Disjoint (X i) (X j)) ≤ d)
    (he : Real.exp 1 * (d + 1) ≤ 2 ^ k) :
    ∃ ω : V → Bool, ∀ i, ∃ v ∈ X i, ω v ≠ σ i v := by
  cases nonempty_fintype V
  set A : ι → Finset (V → Bool) := fun i => univ.filter fun ω => ∀ v ∈ X i, ω v = σ i v
  have hA : ∀ i, DependsOn (X i) (A i) := by
    intro i ω ω' h
    simp only [A, mem_filter, mem_univ, true_and]
    exact forall₂_congr fun v hv => by rw [h v hv]
  obtain ⟨ω, hω⟩ := exists_avoid_var X A hA (p := 1 / 2 ^ k) (d := d) (fun i => by
      have h := card_filter_eq_on (X i) (σ i)
      rw [hX] at h
      have hcast : (#(A i) : ℝ) * 2 ^ k = Fintype.card (V → Bool) := by exact_mod_cast h
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), hcast]) hd (by
      rw [mul_one_div, div_mul_eq_mul_div, div_le_one (by positivity)]
      exact he)
  refine ⟨ω, fun i => ?_⟩
  have := hω i
  simp only [A, mem_filter, mem_univ, true_and, not_forall] at this
  obtain ⟨v, hv, h⟩ := this
  exact ⟨v, hv, h⟩

end LLL
