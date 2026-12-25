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

**Proof** (`maximal_of_slope`, for any convex `g` in place of the square). Let `A_k` be the event
that `k` is the first time with `|S_k| ≥ λ`. The events are disjoint, and for a slope `m` of `g`,
`g(S_n) ≥ g(S_k) + m(S_k) (S_n - S_k)`. As `1_{A_k} m(S_k)` depends only on `x₀, …, x_{k-1}` and
`S_n - S_k` is a sum of mean-zero functions of the later coordinates,
`𝔼[1_{A_k} m(S_k) (S_n - S_k)] = 0` (`E_mul_increment`). Hence
`𝔼 g(S_n) ≥ ∑_k 𝔼[1_{A_k} g(S_k)] ≥ λ² ∑_k Pr[A_k]` for `g(s) = s²`.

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
/-- For `j ≤ k`, `S_j` depends only on the coordinates `< k`. -/
theorem S_congr (φ : Fin n → α → ℝ) {j k : ℕ} (hjk : j ≤ k) {x y : Fin n → α}
    (hxy : ∀ i : Fin n, (i : ℕ) < k → x i = y i) : S φ j x = S φ j y :=
  sum_congr rfl fun i hi => by rw [hxy i ((mem_filter.1 hi).2.trans_le hjk)]

omit [Fintype α] in
/-- A first-passage event of the partial sums at time `k` depends only on the coordinates `< k`. -/
theorem firstTime_congr (p q : ℕ → ℝ → Prop) (φ : Fin n → α → ℝ) (k : ℕ) {x y : Fin n → α}
    (hxy : ∀ i : Fin n, (i : ℕ) < k → x i = y i) :
    (p k (S φ k x) ∧ ∀ j < k, q j (S φ j x)) ↔ (p k (S φ k y) ∧ ∀ j < k, q j (S φ j y)) := by
  rw [S_congr φ le_rfl hxy]
  exact and_congr_right fun _ => forall₂_congr fun j hj => by rw [S_congr φ hj.le hxy]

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
/-- **The maximal inequality for a convex function of the partial sums**, `m s` being the slope of
a supporting line of `g` at `s`: if `c ≤ g` on the set `P`, then
`c Pr[∃ k ≤ n, S_k ∈ P] ≤ 𝔼[g(S_n) ; ∃ k ≤ n, S_k ∈ P]`. If `k` is the first time in `P`, then
`g(S_n) ≥ c + m(S_k) (S_n - S_k)`, and the increment is orthogonal to the past. -/
theorem maximal_of_slope (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) {g m : ℝ → ℝ} (hg : ∀ s t, g s + m s * (t - s) ≤ g t)
    {P : ℝ → Prop} {c : ℝ} (hP : ∀ s, P s → c ≤ g s) :
    c * E r (fun x => if ∃ k ≤ n, P (S φ k x) then 1 else 0) ≤
      E r (fun x => (if ∃ k ≤ n, P (S φ k x) then 1 else 0) * g (S φ n x)) := by
  set A : ℕ → (Fin n → α) → ℝ := fun k x => if P (S φ k x) ∧ ∀ j < k, ¬P (S φ j x) then 1 else 0
  have hsum : ∀ x, (if ∃ k ≤ n, P (S φ k x) then (1 : ℝ) else 0) = ∑ k ∈ range (n + 1), A k x :=
    fun x => (sum_firstTime n (fun k => P (S φ k x)) fun _ => Iff.rfl).symm
  have horth : ∀ k, E r (fun x => A k x * m (S φ k x) * (S φ n x - S φ k x)) = 0 := fun k =>
    E_mul_increment hr1 φ hφ _ fun i hi x c => by
      have h : ∀ j : Fin n, (j : ℕ) < k → Function.update x i c j = x j := fun j hj =>
        Function.update_of_ne (by rintro rfl; omega) _ _
      have h' := firstTime_congr (fun _ => P) (fun _ s => ¬P s) φ k h
      rw [S_congr φ le_rfl h] at h'
      simp only [A, S_congr φ le_rfl h, h']
  simp only [hsum, sum_mul]
  rw [E_sum, E_sum, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← add_zero (c * _), ← horth k, ← E_smul, ← E_add]
  refine E_mono hr0 fun x => ?_
  simp only [A]
  split_ifs with h
  · linarith [hP _ h.1, hg (S φ k x) (S φ n x)]
  · simp

open Classical in
/-- **Kolmogorov's maximal inequality**: `λ² Pr[max_{k ≤ n} |S_k| ≥ λ] ≤ 𝔼 S_n²`. -/
theorem maximal (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) {lam : ℝ} (hlam : 0 < lam) :
    lam ^ 2 * E r (fun x => if ∃ k ≤ n, lam ≤ |S φ k x| then 1 else 0) ≤
      E r (fun x => S φ n x ^ 2) :=
  (maximal_of_slope hr0 hr1 φ hφ (g := (· ^ 2)) (m := (2 * ·)) (P := (lam ≤ |·|))
    (fun s t => by nlinarith [sq_nonneg (t - s)])
    fun s hs => (pow_le_pow_left₀ hlam.le hs 2).trans_eq (sq_abs s)).trans <|
  E_mono hr0 fun x => by split_ifs <;> simp [sq_nonneg]

end KolmogorovMaximal
