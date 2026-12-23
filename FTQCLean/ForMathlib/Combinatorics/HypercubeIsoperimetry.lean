/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.InformationTheory.Hamming
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators

/-!
# The edge-isoperimetric inequality on the hypercube

For `S ⊆ {0,1}^n`, the hypercube has at most `½ |S| log₂ |S|` edges inside `S`, and hence at least
`|S| (n - log₂ |S|)` edges leaving `S`; subcubes show both bounds are sharp.

**Theorem** (`HypercubeIso.card_edges_le`; Harper 1964, Lindsey 1964, Bernstein 1967, Hart 1976).
The number of ordered pairs of points of `S` at Hamming distance `1` is at most
`|S| log₂ |S|`.

**Corollary** (`HypercubeIso.card_boundary_ge`). The number of pairs `(x, y)` with `x ∈ S`,
`y ∉ S` at distance `1` is at least `|S| (n - log₂ |S|)`.

**Proof.** Induction on `n`. Split `S` by the first coordinate into slices `S₀`, `S₁`. Pairs inside
one slice are counted inductively, and pairs across the slices are `(x, x)`-pairs, at most
`2 min(|S₀|, |S₁|)` of them (`HypercubeIso.E_le`). It remains to check
`a log a + b log b + 2 min(a, b) log 2 ≤ (a + b) log (a + b)` (`HypercubeIso.key`): dividing by
`a + b` this says `H(p) ≥ 2 p log 2` for `p = min(a, b)/(a + b) ≤ 1/2`, which holds because the
binary entropy `H` is concave with `H(0) = 0` and `H(1/2) = log 2`
(`HypercubeIso.two_mul_log_two_le`).

## References

* L. H. Harper, *Optimal assignments of numbers to vertices*, J. SIAM 12 (1964).
* S. Hart, *A note on the edges of the n-cube*, Discrete Math. 14 (1976).
-/

open Finset Real

namespace HypercubeIso

theorem hammingDist_cons {n : ℕ} (a b : Bool) (x y : Fin n → Bool) :
    hammingDist (Fin.cons a x : Fin (n + 1) → Bool) (Fin.cons b y) =
      (if a = b then 0 else 1) + hammingDist x y := by
  simp only [hammingDist, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp only [ne_eq, ite_not]

theorem sum_cons {n : ℕ} (f : (Fin (n + 1) → Bool) → ℕ) :
    ∑ x, f x = ∑ x : Fin n → Bool, (f (Fin.cons false x) + f (Fin.cons true x)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← sum_add_distrib]
  simp only [Fin.consEquiv_apply]
  exact sum_congr rfl fun _ _ => add_comm _ _

/-- `H(p) ≥ 2 p log 2` for `0 ≤ p ≤ 1/2`, by concavity. -/
theorem two_mul_log_two_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 2⁻¹) :
    2 * p * log 2 ≤ binEntropy p := by
  have hc := strictConcave_binEntropy.concaveOn
  have := hc.2 (show (2⁻¹ : ℝ) ∈ Set.Icc 0 1 by norm_num) (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show 0 ≤ 2 * p by linarith) (show 0 ≤ 1 - 2 * p by linarith) (by ring)
  simp only [smul_eq_mul, binEntropy_two_inv, binEntropy_zero, mul_zero, add_zero] at this
  convert this using 2
  ring

theorem key {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * log a + b * log b + 2 * min a b * log 2 ≤ (a + b) * log (a + b) := by
  wlog hab : b ≤ a generalizing a b
  · have := this hb ha (le_of_not_ge hab)
    rw [min_comm, add_comm b a] at this
    linarith
  rw [min_eq_right hab]
  rcases hb.eq_or_lt with rfl | hb'
  · simp
  have ha' : 0 < a := hb'.trans_le hab
  have hs : 0 < a + b := by linarith
  have hp := two_mul_log_two_le (p := b / (a + b)) (div_nonneg hb hs.le)
    (by rw [div_le_iff₀ hs]; linarith)
  have hH : (a + b) * binEntropy (b / (a + b)) = (a + b) * log (a + b) - a * log a - b * log b := by
    have h1 : 1 - b / (a + b) = a / (a + b) := by field_simp; ring
    rw [binEntropy, h1, inv_div, inv_div, log_div hs.ne' hb'.ne', log_div hs.ne' ha'.ne']
    field_simp
    ring
  have := mul_le_mul_of_nonneg_left hp hs.le
  rw [hH] at this
  have h2 : (a + b) * (2 * (b / (a + b)) * log 2) = 2 * b * log 2 := by field_simp
  linarith

/-- Ordered pairs of points of `S` at Hamming distance `1`: twice the number of edges of the
hypercube inside `S`. -/
def E {n : ℕ} (S : Finset (Fin n → Bool)) : ℕ :=
  ∑ x, ∑ y, if x ∈ S ∧ y ∈ S ∧ hammingDist x y = 1 then 1 else 0

/-- The slice of `S` with first coordinate `b`. -/
def slice {n : ℕ} (S : Finset (Fin (n + 1) → Bool)) (b : Bool) : Finset (Fin n → Bool) :=
  univ.filter fun x => Fin.cons b x ∈ S

theorem card_eq_slice {n : ℕ} (S : Finset (Fin (n + 1) → Bool)) :
    #S = #(slice S false) + #(slice S true) := by
  have : #S = ∑ x, if x ∈ S then 1 else 0 := by
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
  rw [this, sum_cons, sum_add_distrib, slice, slice, card_filter, card_filter]

theorem E_le {n : ℕ} (S : Finset (Fin (n + 1) → Bool)) :
    E S ≤ E (slice S false) + E (slice S true) +
      2 * min #(slice S false) #(slice S true) := by
  set S₀ := slice S false
  set S₁ := slice S true
  have hpt : ∀ x' y' : Fin n → Bool,
      ((if Fin.cons false x' ∈ S ∧ Fin.cons false y' ∈ S ∧
          hammingDist (Fin.cons false x' : Fin (n + 1) → Bool) (Fin.cons false y') = 1
            then 1 else 0) +
        (if Fin.cons false x' ∈ S ∧ Fin.cons true y' ∈ S ∧
          hammingDist (Fin.cons false x' : Fin (n + 1) → Bool) (Fin.cons true y') = 1
            then 1 else 0)) +
      ((if Fin.cons true x' ∈ S ∧ Fin.cons false y' ∈ S ∧
          hammingDist (Fin.cons true x' : Fin (n + 1) → Bool) (Fin.cons false y') = 1
            then 1 else 0) +
        (if Fin.cons true x' ∈ S ∧ Fin.cons true y' ∈ S ∧
          hammingDist (Fin.cons true x' : Fin (n + 1) → Bool) (Fin.cons true y') = 1
            then 1 else 0)) =
      ((if x' ∈ S₀ ∧ y' ∈ S₀ ∧ hammingDist x' y' = 1 then 1 else 0) +
        (if x' ∈ S₁ ∧ y' ∈ S₁ ∧ hammingDist x' y' = 1 then 1 else 0)) +
      ((if x' ∈ S₀ ∧ y' ∈ S₁ ∧ x' = y' then 1 else 0) +
        (if x' ∈ S₁ ∧ y' ∈ S₀ ∧ x' = y' then 1 else 0)) := by
    intro x' y'
    simp only [hammingDist_cons, S₀, S₁, slice, mem_filter, mem_univ, true_and]
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_add, add_eq_left,
      hammingDist_eq_zero]
    ring
  have hE : E S = (E S₀ + E S₁) + ∑ x', ∑ y',
      ((if x' ∈ S₀ ∧ y' ∈ S₁ ∧ x' = y' then 1 else 0) +
        (if x' ∈ S₁ ∧ y' ∈ S₀ ∧ x' = y' then 1 else 0)) := by
    unfold E
    rw [sum_cons]
    simp only [sum_cons, ← sum_add_distrib, hpt]
  have hcross : ∀ (A B : Finset (Fin n → Bool)), ∑ x', ∑ y',
      (if x' ∈ A ∧ y' ∈ B ∧ x' = y' then 1 else 0) = #(A ∩ B) := by
    intro A B
    have : ∀ x' : Fin n → Bool, ∑ y', (if x' ∈ A ∧ y' ∈ B ∧ x' = y' then 1 else 0) =
        if x' ∈ A ∩ B then 1 else 0 := by
      intro x'
      rw [sum_eq_single x']
      · simp [mem_inter]
      · intro y _ hy
        simp [Ne.symm hy]
      · simp
    rw [sum_congr rfl fun x' _ => this x', ← card_filter, filter_mem_eq_inter, univ_inter]
  rw [hE, sum_congr rfl fun x' _ => sum_add_distrib, sum_add_distrib, hcross, hcross,
    inter_comm S₁ S₀]
  have h1 := card_le_card (inter_subset_left (s₁ := S₀) (s₂ := S₁))
  have h2 := card_le_card (inter_subset_right (s₁ := S₀) (s₂ := S₁))
  omega

theorem E_zero (S : Finset (Fin 0 → Bool)) : E S = 0 := by
  unfold E
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  have : x = y := funext fun i => i.elim0
  simp [this]

theorem nat_mul_log_nonneg (m : ℕ) : 0 ≤ (m : ℝ) * log m := by
  rcases m with _ | m
  · simp
  · exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast Nat.succ_pos m))

/-- **Edge-isoperimetric inequality, ordered-pair form.** -/
theorem E_mul_log_two_le : ∀ {n : ℕ} (S : Finset (Fin n → Bool)),
    (E S : ℝ) * log 2 ≤ #S * log #S
  | 0, S => by rw [E_zero]; simpa using nat_mul_log_nonneg #S
  | n + 1, S => by
    have h0 := E_mul_log_two_le (slice S false)
    have h1 := E_mul_log_two_le (slice S true)
    have hk := key (Nat.cast_nonneg (α := ℝ) #(slice S false))
      (Nat.cast_nonneg (α := ℝ) #(slice S true))
    have hE : (E S : ℝ) ≤ E (slice S false) + E (slice S true) +
        2 * min (#(slice S false) : ℝ) #(slice S true) := by
      rw [← Nat.cast_min]
      exact_mod_cast E_le S
    rw [card_eq_slice S]
    push_cast
    have hl : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
    nlinarith


theorem E_eq {n : ℕ} (S : Finset (Fin n → Bool)) :
    E S = #((S ×ˢ S).filter fun p => hammingDist p.1 p.2 = 1) := by
  have h : ∀ (T : Finset (Fin n → Bool)) (g : (Fin n → Bool) → ℕ),
      ∑ x, (if x ∈ T then g x else 0) = ∑ x ∈ T, g x := by
    intro T g
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [E, card_filter, sum_product,
    ← h S fun x => ∑ y ∈ S, if hammingDist (x, y).1 (x, y).2 = 1 then 1 else 0]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ S
  · simp only [hx, true_and, ↓reduceIte]
    rw [← h S]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ S <;> simp [hy]
  · simp [hx]

/-- The cube `{0,1}^n` is `n`-regular. -/
theorem card_neighbors {n : ℕ} (x : Fin n → Bool) : #{y | hammingDist x y = 1} = n := by
  have : ({y | hammingDist x y = 1} : Finset (Fin n → Bool)) =
      univ.image fun i => Function.update x i (!(x i)) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := card_eq_one.1 h
      refine ⟨i, funext fun j => ?_⟩
      have hj := congrArg (j ∈ ·) hi
      simp only [mem_filter, mem_univ, true_and, mem_singleton, eq_iff_iff] at hj
      by_cases hji : j = i
      · subst hji
        have := hj.2 rfl
        simp only [Function.update_self]
        revert this; cases x j <;> cases y j <;> simp
      · rw [Function.update_of_ne hji]
        by_contra hne
        exact hji (hj.1 hne)
    · rintro ⟨i, rfl⟩
      rw [hammingDist, card_eq_one]
      refine ⟨i, ?_⟩
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
  rw [this, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j hij
  by_contra hne
  have := congrFun hij i
  dsimp only at this
  rw [Function.update_self, Function.update_of_ne hne] at this
  cases h : x i <;> simp [h] at this

/-- **Edge-isoperimetric inequality** (natural-log form). -/
theorem card_edges_mul_log_two_le {n : ℕ} (S : Finset (Fin n → Bool)) :
    (#((S ×ˢ S).filter fun p => hammingDist p.1 p.2 = 1) : ℝ) * log 2 ≤ #S * log #S := by
  rw [← E_eq]
  exact E_mul_log_two_le S

/-- **Edge-isoperimetric inequality on the hypercube.** At most `|S| log₂ |S|` ordered pairs of
points of `S` are at Hamming distance `1`. -/
theorem card_edges_le {n : ℕ} (S : Finset (Fin n → Bool)) :
    (#((S ×ˢ S).filter fun p => hammingDist p.1 p.2 = 1) : ℝ) ≤ #S * logb 2 #S := by
  have h := card_edges_mul_log_two_le S
  have hl : 0 < log (2 : ℝ) := log_pos (by norm_num)
  rw [logb, mul_div_assoc', le_div_iff₀ hl]
  exact h

theorem card_filter_product {n : ℕ} (S T : Finset (Fin n → Bool)) :
    #((S ×ˢ T).filter fun p => hammingDist p.1 p.2 = 1) =
      ∑ x ∈ S, #(T.filter fun y => hammingDist x y = 1) := by
  rw [card_filter, sum_product]
  exact sum_congr rfl fun x _ => (card_filter _ _).symm

/-- **Edge boundary of a subset of the hypercube.** At least `|S| (n - log₂ |S|)` pairs `(x, y)`
with `x ∈ S`, `y ∉ S` are at Hamming distance `1`. -/
theorem card_boundary_ge {n : ℕ} (S : Finset (Fin n → Bool)) :
    (#S : ℝ) * (n - logb 2 #S) ≤ #((S ×ˢ Sᶜ).filter fun p => hammingDist p.1 p.2 = 1) := by
  have hsplit : n * #S = #((S ×ˢ S).filter fun p => hammingDist p.1 p.2 = 1) +
      #((S ×ˢ Sᶜ).filter fun p => hammingDist p.1 p.2 = 1) := by
    rw [card_filter_product, card_filter_product, ← sum_add_distrib, mul_comm, ← smul_eq_mul,
      ← sum_const]
    refine sum_congr rfl fun x _ => ?_
    refine (card_neighbors x).symm.trans ?_
    rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union,
      union_compl]
  have h := card_edges_le S
  have : ((n * #S : ℕ) : ℝ) = _ := congrArg (Nat.cast (R := ℝ)) hsplit
  push_cast at this
  nlinarith

end HypercubeIso
