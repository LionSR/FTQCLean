/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Tournaments with many Hamiltonian paths

A *tournament* on `Fin n` orients every pair: it is a function `T` on pairs `i < j`, with
`T (i, j) = true` meaning that `i` beats `j`. A *Hamiltonian path* is an ordering
`σ(0), σ(1), …, σ(n-1)` of the players in which each beats the next.

**Theorem** (`Tournament.exists_many_hamPaths`, Szele 1943). Some tournament on `n` players has
at least `n! / 2^(n-1)` Hamiltonian paths: `2^(n-1) · #paths ≥ n!`.

**Proof** (the first application of the probabilistic method). Count pairs `(T, σ)` with `σ` a
Hamiltonian path of `T`. A permutation `σ` prescribes the orientation of the `n - 1` distinct
pairs `{σ(i), σ(i+1)}`, so it is a path in exactly `2^(N - (n-1))` of the `2^N` tournaments,
`N = C(n, 2)`. Hence the average number of paths is `n! / 2^(n-1)`, and some tournament has at
least the average.

## References

* T. Szele, *Kombinatorikai vizsgálatok az irányított teljes gráffal kapcsolatban*, Mat. Fiz.
  Lapok 50 (1943).
* N. Alon and J. Spencer, *The Probabilistic Method*, §2.1.
-/

open Finset

namespace Tournament

variable {n : ℕ}

/-- The pairs `i < j`. -/
abbrev Pair (n : ℕ) := {x : Fin n × Fin n // x.1 < x.2}

/-- A tournament: `T ⟨(i, j), _⟩ = true` means `i` beats `j` (for `i < j`). -/
abbrev Tour (n : ℕ) := Pair n → Bool

/-- The pair `{a, b}` for `a ≠ b`, ordered. -/
def pair (a b : Fin n) (h : a ≠ b) : Pair n :=
  if hab : a < b then ⟨(a, b), hab⟩ else ⟨(b, a), lt_of_le_of_ne (not_lt.1 hab) h.symm⟩

/-- `a` beats `b` in `T`. -/
def Beats (T : Tour n) (a b : Fin n) (h : a ≠ b) : Prop :=
  T (pair a b h) = decide (a < b)

theorem pair_comm (a b : Fin n) (h : a ≠ b) : pair a b h = pair b a h.symm := by
  unfold pair
  rcases lt_or_gt_of_ne h with hab | hab
  · simp [hab, not_lt.2 hab.le]
  · simp [hab, not_lt.2 hab.le]

theorem pair_eq_iff {a b c d : Fin n} (h : a ≠ b) (h' : c ≠ d) :
    pair a b h = pair c d h' ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro heq
    unfold pair at heq
    split_ifs at heq with h1 h2 h2 <;> simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq <;>
      tauto
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact pair_comm _ _ _

/-- The pairs prescribed by a permutation. -/
def pathPair (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1)) : Pair n :=
  pair (σ ⟨i, by omega⟩) (σ ⟨i + 1, by omega⟩) (σ.injective.ne (by simp [Fin.ext_iff]))

theorem pathPair_injective (σ : Equiv.Perm (Fin n)) : Function.Injective (pathPair σ) := by
  intro i j hij
  simp only [pathPair, pair_eq_iff, σ.injective.eq_iff, Fin.ext_iff] at hij
  ext; omega

/-- The required orientation of the `i`-th pair. -/
def pathVal (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1)) : Bool :=
  decide (σ ⟨i, by omega⟩ < σ ⟨i + 1, by omega⟩)

/-- `σ` is a Hamiltonian path of `T`: `σ i` beats `σ (i + 1)` for every `i < n - 1`. -/
def IsHamPath (T : Tour n) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin (n - 1), T (pathPair σ i) = pathVal σ i

instance (T : Tour n) (σ : Equiv.Perm (Fin n)) : Decidable (IsHamPath T σ) := by
  unfold IsHamPath; infer_instance

theorem isHamPath_iff_beats (T : Tour n) (σ : Equiv.Perm (Fin n)) :
    IsHamPath T σ ↔ ∀ i : Fin (n - 1), Beats T (σ ⟨i, by omega⟩) (σ ⟨i + 1, by omega⟩)
      (σ.injective.ne (by simp [Fin.ext_iff])) := Iff.rfl

theorem isHamPath_iff (T : Tour n) (σ : Equiv.Perm (Fin n)) :
    IsHamPath T σ ↔ ∀ i : Fin (n - 1), T (pathPair σ i) = pathVal σ i := Iff.rfl

/-- **Each permutation is a Hamiltonian path in exactly `2^(N - (n-1))` tournaments.** -/
theorem card_isHamPath (σ : Equiv.Perm (Fin n)) :
    #{T : Tour n | IsHamPath T σ} * 2 ^ (n - 1) = 2 ^ Fintype.card (Pair n) := by
  classical
  set P := (univ : Finset (Fin (n - 1))).image (pathPair σ)
  have hP : #P = n - 1 := by
    rw [card_image_of_injective _ (pathPair_injective σ), card_univ, Fintype.card_fin]
  -- the required value on each prescribed pair
  let val : Pair n → Bool := fun p =>
    if h : ∃ i, pathPair σ i = p then pathVal σ h.choose else false
  have hval : ∀ i, val (pathPair σ i) = pathVal σ i := by
    intro i
    have hex : ∃ j, pathPair σ j = pathPair σ i := ⟨i, rfl⟩
    simp only [val, hex, ↓reduceDIte]
    rw [pathPair_injective σ hex.choose_spec]
  have hset : ({T : Tour n | IsHamPath T σ} : Finset _) =
      Fintype.piFinset fun p => if p ∈ P then {val p} else univ := by
    ext T
    simp only [mem_filter, mem_univ, true_and, isHamPath_iff, Fintype.mem_piFinset]
    constructor
    · intro h p
      split_ifs with hp
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hp
        rw [mem_singleton, h i, hval i]
      · exact mem_univ _
    · intro h i
      have := h (pathPair σ i)
      have hp : pathPair σ i ∈ P := mem_image_of_mem _ (mem_univ i)
      simpa only [hp, ↓reduceIte, mem_singleton, hval] using this
  rw [hset, Fintype.card_piFinset]
  simp only [apply_ite card]
  rw [prod_ite]
  simp only [card_singleton, prod_const_one, card_univ, Fintype.card_bool, prod_const, one_mul]
  have hc : ({x | x ∉ P} : Finset (Pair n)) = Pᶜ := by ext; simp
  rw [hc, card_compl, ← pow_add]
  congr 1
  have : #P ≤ Fintype.card (Pair n) := card_le_univ P
  omega

/-- **Szele's theorem.** Some tournament on `n` players has at least `n! / 2^(n-1)` Hamiltonian
paths. -/
theorem exists_many_hamPaths (n : ℕ) :
    ∃ T : Tour n, n.factorial ≤ 2 ^ (n - 1) * #{σ : Equiv.Perm (Fin n) | IsHamPath T σ} := by
  classical
  by_contra hcon
  push Not at hcon
  -- double counting
  have hdc : ∑ T : Tour n, #{σ : Equiv.Perm (Fin n) | IsHamPath T σ} =
      ∑ σ : Equiv.Perm (Fin n), #{T : Tour n | IsHamPath T σ} := by
    simp only [card_filter]
    exact sum_comm
  have h1 : (∑ T : Tour n, #{σ : Equiv.Perm (Fin n) | IsHamPath T σ}) * 2 ^ (n - 1) =
      n.factorial * 2 ^ Fintype.card (Pair n) := by
    rw [hdc, sum_mul, sum_congr rfl fun σ _ => card_isHamPath σ, sum_const, card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  have h2 : (∑ T : Tour n, #{σ : Equiv.Perm (Fin n) | IsHamPath T σ}) * 2 ^ (n - 1) <
      n.factorial * 2 ^ Fintype.card (Pair n) := by
    rw [sum_mul]
    calc ∑ T : Tour n, #{σ : Equiv.Perm (Fin n) | IsHamPath T σ} * 2 ^ (n - 1)
        < ∑ _T : Tour n, n.factorial := sum_lt_sum_of_nonempty univ_nonempty fun T _ => by
          rw [mul_comm]; exact hcon T
      _ = n.factorial * 2 ^ Fintype.card (Pair n) := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
          Nat.cast_id, mul_comm]
  omega

end Tournament
