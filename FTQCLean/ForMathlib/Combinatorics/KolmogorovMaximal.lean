/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.EfronStein
import Mathlib.Logic.Equiv.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Kolmogorov's maximal inequality

Let `x = (x₀, …, x_{n-1})` have independent coordinates with law `r` on a finite set `α`, and let
`φᵢ : α → ℝ` have mean zero. The partial sums `S_k = ∑_{i < k} φᵢ(xᵢ)` form a martingale.

**Theorem** (`KolmogorovMaximal.maximal`; Kolmogorov 1928). For `λ > 0`,
`λ² · Pr[max_{k ≤ n} |S_k| ≥ λ] ≤ 𝔼 S_n²`.

Chebyshev's inequality bounds only `Pr[|S_n| ≥ λ]` by the same quantity; the maximal inequality
controls the whole path at no extra cost. It is the key step in Kolmogorov's proof of the strong
law of large numbers and the prototype of Doob's martingale inequalities.

**Proof.** Let `A_k` be the event that `k` is the first time with `|S_k| ≥ λ`. The events are
disjoint, `1_{A_k} S_k` depends only on `x₀, …, x_{k-1}`, and `S_n - S_k` is a sum of
mean-zero functions of the later coordinates, so `𝔼[1_{A_k} S_k (S_n - S_k)] = 0`
(`KolmogorovMaximal.E_mul_coord`). Hence
`𝔼 S_n² ≥ ∑_k 𝔼[1_{A_k} (S_k² + 2 S_k (S_n - S_k))] = ∑_k 𝔼[1_{A_k} S_k²] ≥ λ² ∑_k Pr[A_k]`.

## References

* A. N. Kolmogorov, *Über die Summen durch den Zufall bestimmter unabhängiger Größen*, Math.
  Ann. 99 (1928).
* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, §IX.7.
-/

open Finset EfronStein

namespace KolmogorovMaximal

theorem filter_val_lt_succ {n j : ℕ} (hj : j < n) :
    univ.filter (fun i : Fin n => (i : ℕ) < j + 1) =
      insert ⟨j, hj⟩ (univ.filter fun i : Fin n => (i : ℕ) < j) := by
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

variable {α : Type*} [Fintype α] {r : α → ℝ} {n : ℕ}

/-- **Integrating out one coordinate**: if `F` does not depend on coordinate `i`, then
`𝔼[F · φ(xᵢ)] = 𝔼[F] · 𝔼[φ]`. -/
theorem E_mul_coord (hr1 : ∑ c, r c = 1) (i : Fin n) (F : (Fin n → α) → ℝ)
    (hF : ∀ x c, F (Function.update x i c) = F x) (φ : α → ℝ) :
    E r (fun x => F x * φ (x i)) = E r F * ∑ c, r c * φ c := by
  set e := Equiv.funSplitAt i α
  have hsplit : ∀ G : (Fin n → α) → ℝ, ∑ x, G x = ∑ c, ∑ y, G (e.symm (c, y)) := fun G => by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have hi : ∀ c y, e.symm (c, y) i = c := fun c y => by simp [e, Equiv.funSplitAt]
  have hupd : ∀ c c' y, e.symm (c', y) = Function.update (e.symm (c, y)) i c' := by
    intro c c' y
    funext j
    by_cases hj : j = i
    · subst hj; simp [e, Equiv.funSplitAt]
    · simp [e, Equiv.funSplitAt, hj]
  obtain ⟨c₀⟩ : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hr1
  -- the weight factorizes as `r(xᵢ) · W(rest)`, and `F` depends only on the rest
  have hw : ∀ c y, ∏ j, r (e.symm (c, y) j) =
      r c * ∏ j ∈ ({i}ᶜ : Finset (Fin n)), r (e.symm (c₀, y) j) := by
    intro c y
    rw [Fintype.prod_eq_mul_prod_compl i, hi]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    rw [hupd c₀ c y, Function.update_of_ne (by simpa using hj)]
  have hFc : ∀ c y, F (e.symm (c, y)) = F (e.symm (c₀, y)) := fun c y => by
    rw [hupd c₀ c y, hF]
  simp only [E]
  rw [hsplit, hsplit (fun x => (∏ j, r (x j)) * F x)]
  set P : ({j // j ≠ i} → α) → ℝ := fun y => ∏ j ∈ ({i}ᶜ : Finset (Fin n)), r (e.symm (c₀, y) j)
  set K := ∑ y, P y * F (e.symm (c₀, y))
  have h1 : ∀ c, ∑ y, r c * P y * (F (e.symm (c₀, y)) * φ c) = r c * φ c * K := fun c => by
    rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  have h2 : ∀ c, ∑ y, r c * P y * F (e.symm (c₀, y)) = r c * K := fun c => by
    rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  rw [sum_congr rfl fun c _ => (sum_congr rfl fun y _ => by
      rw [hw, hFc, hi]).trans (h1 c),
    sum_congr rfl fun c _ => (sum_congr rfl fun y _ => by rw [hw, hFc]).trans (h2 c)]
  rw [← sum_mul, ← sum_mul, hr1, one_mul, mul_comm]

/-- The partial sums `S_k(x) = ∑_{i < k} φᵢ(xᵢ)`. -/
def S (φ : Fin n → α → ℝ) (k : ℕ) (x : Fin n → α) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k), φ i (x i)

omit [Fintype α] in
theorem S_update (φ : Fin n → α → ℝ) {k : ℕ} {i : Fin n} (hik : k ≤ i) (x : Fin n → α) (c : α) :
    S φ k (Function.update x i c) = S φ k x := by
  refine sum_congr rfl fun j hj => ?_
  have : j ≠ i := by
    intro h; subst h; simp at hj; omega
  rw [Function.update_of_ne this]

omit [Fintype α] in
theorem S_sub (φ : Fin n → α → ℝ) {k : ℕ} (x : Fin n → α) :
    S φ n x - S φ k x = ∑ i ∈ univ.filter (fun i : Fin n => k ≤ (i : ℕ)), φ i (x i) := by
  have hn : S φ n x = ∑ i, φ i (x i) := by
    simp only [S]
    congr 1
    ext i; simp
  rw [hn, ← sum_filter_add_sum_filter_not univ (fun i : Fin n => (i : ℕ) < k)]
  simp only [S, not_lt]
  ring

/-- **Martingale orthogonality**: if `G` depends only on the coordinates `< k`, then
`𝔼[G · (S_n - S_k)] = 0`. -/
theorem E_mul_increment (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) {k : ℕ} (G : (Fin n → α) → ℝ)
    (hG : ∀ i : Fin n, k ≤ i → ∀ x c, G (Function.update x i c) = G x) :
    E r (fun x => G x * (S φ n x - S φ k x)) = 0 := by
  simp only [S_sub φ, mul_sum]
  rw [E_sum]
  refine sum_eq_zero fun i hi => ?_
  rw [mem_filter] at hi
  rw [E_mul_coord hr1 i G (hG i hi.2) (φ i), hφ i, mul_zero]

/-- The events that `k` is the first time at which `P` holds are disjoint, and for `k ≤ n` they
cover the event that `P` holds at some time `k ≤ n`. `Q` is the negation of `P`. -/
theorem sum_firstTime (n : ℕ) (P : ℕ → Prop) {Q : ℕ → Prop}
    {_ : ∀ k, Decidable (P k ∧ ∀ j < k, Q j)} {_ : Decidable (∃ k ≤ n, P k)}
    (hQ : ∀ j, ¬P j ↔ Q j) :
    ∑ k ∈ range (n + 1), (if P k ∧ ∀ j < k, Q j then (1 : ℝ) else 0) =
      if ∃ k ≤ n, P k then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨hle, hP⟩ := Nat.find_spec h
    rw [sum_eq_single (Nat.find h)]
    · exact ite_eq_left ⟨hP, fun j hj => (hQ j).1 fun hp =>
        Nat.find_min h hj ⟨hj.le.trans hle, hp⟩⟩
    · intro k hk hne
      refine ite_eq_right fun ⟨hp, hlt⟩ => ?_
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact Nat.find_min h h' ⟨Nat.lt_succ_iff.1 (mem_range.1 hk), hp⟩
      · exact (hQ _).2 (hlt _ h') hP
    · exact fun hn => absurd (mem_range.2 (Nat.lt_succ_of_le hle)) hn
  · exact sum_eq_zero fun k hk =>
      ite_eq_right fun hp => h ⟨k, Nat.lt_succ_iff.1 (mem_range.1 hk), hp.1⟩

/-- The event that `k` is the first time with `|S_k| ≥ λ`. -/
def first (φ : Fin n → α → ℝ) (lam : ℝ) (k : ℕ) (x : Fin n → α) : Prop :=
  lam ≤ |S φ k x| ∧ ∀ j < k, |S φ j x| < lam

open Classical in
/-- **Kolmogorov's maximal inequality**: `λ² Pr[max_{k ≤ n} |S_k| ≥ λ] ≤ 𝔼 S_n²`. -/
theorem maximal (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) {lam : ℝ} (hlam : 0 < lam) :
    lam ^ 2 * E r (fun x => if ∃ k ≤ n, lam ≤ |S φ k x| then 1 else 0) ≤
      E r (fun x => S φ n x ^ 2) := by
  set A : ℕ → (Fin n → α) → ℝ := fun k x => if first φ lam k x then 1 else 0
  -- the first-time events partition the union
  have hsum : ∀ x, ∑ k ∈ range (n + 1), A k x = if ∃ k ≤ n, lam ≤ |S φ k x| then 1 else 0 :=
    fun x => sum_firstTime n (fun k => lam ≤ |S φ k x|) fun _ => not_le
  -- each piece: `λ² Pr[A_k] ≤ 𝔼[1_{A_k} S_n²]`
  have hpiece : ∀ k ∈ range (n + 1), lam ^ 2 * E r (A k) ≤
      E r (fun x => A k x * S φ n x ^ 2) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    -- `1_{A_k} S_k` depends only on coordinates `< k`
    have hdep : ∀ i : Fin n, k ≤ i → ∀ x c,
        A k (Function.update x i c) * S φ k (Function.update x i c) = A k x * S φ k x := by
      intro i hi x c
      have hSj : ∀ j ≤ k, S φ j (Function.update x i c) = S φ j x := fun j hj =>
        S_update φ (le_trans hj hi) x c
      have : first φ lam k (Function.update x i c) ↔ first φ lam k x := by
        simp only [first, hSj k le_rfl]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => by rw [← hSj j hj.le]; exact h2 j hj⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => by rw [hSj j hj.le]; exact h2 j hj⟩
      simp only [A, this, hSj k le_rfl]
    have horth := E_mul_increment hr1 φ hφ (k := k) (fun x => A k x * S φ k x) hdep
    -- pointwise: `1_A (S_k² + 2 S_k (S_n - S_k)) ≤ 1_A S_n²` and `λ² 1_A ≤ 1_A S_k²`
    have h1 : ∀ x, lam ^ 2 * A k x + 2 * (A k x * S φ k x * (S φ n x - S φ k x)) ≤
        A k x * S φ n x ^ 2 := by
      intro x
      simp only [A]
      split_ifs with h
      · have := h.1
        have hsq : lam ^ 2 ≤ S φ k x ^ 2 := by
          rw [← sq_abs (S φ k x)]; exact pow_le_pow_left₀ hlam.le this 2
        nlinarith [sq_nonneg (S φ n x - S φ k x)]
      · simp
    have := E_mono hr0 h1
    rw [E_add] at this
    simp only [E] at this horth ⊢
    have e : ∑ x, (∏ i, r (x i)) * (2 * (A k x * S φ k x * (S φ n x - S φ k x))) =
        2 * ∑ x, (∏ i, r (x i)) * (A k x * S φ k x * (S φ n x - S φ k x)) := by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    rw [e, horth] at this
    have e2 : ∑ x, (∏ i, r (x i)) * (lam ^ 2 * A k x) = lam ^ 2 * ∑ x, (∏ i, r (x i)) * A k x := by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    linarith
  calc lam ^ 2 * E r (fun x => if ∃ k ≤ n, lam ≤ |S φ k x| then 1 else 0)
      ≤ lam ^ 2 * E r (fun x => ∑ k ∈ range (n + 1), A k x) :=
        mul_le_mul_of_nonneg_left (E_mono hr0 fun x => (hsum x).ge) (sq_nonneg _)
    _ = ∑ k ∈ range (n + 1), lam ^ 2 * E r (A k) := by rw [E_sum, mul_sum]
    _ ≤ ∑ k ∈ range (n + 1), E r (fun x => A k x * S φ n x ^ 2) := sum_le_sum hpiece
    _ = E r (fun x => (∑ k ∈ range (n + 1), A k x) * S φ n x ^ 2) := by
        rw [← E_sum]; simp only [sum_mul]
    _ ≤ E r (fun x => S φ n x ^ 2) := E_mono hr0 fun x => by
        have : ∑ k ∈ range (n + 1), A k x ≤ 1 := by rw [hsum x]; split_ifs <;> norm_num
        have h0 : 0 ≤ ∑ k ∈ range (n + 1), A k x :=
          sum_nonneg fun j _ => by simp only [A]; split_ifs <;> norm_num
        nlinarith [sq_nonneg (S φ n x)]

end KolmogorovMaximal
