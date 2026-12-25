/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.HoffmannJorgensen
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

/-!
# The Hájek–Rényi inequality

For partial sums `S_k = ∑_{i < k} φᵢ(xᵢ)` of independent centred summands (`𝔼 φᵢ = 0`) under a
product law, with variances `vᵢ = ∑_c r(c) φᵢ(c)²`:

* `E_sq_S`: `𝔼 S_j² = ∑_{i < j} vᵢ` (orthogonality of increments);
* `E_mul_sq_ge`: for `G ≥ 0` depending on the coordinates `< k` and `k ≤ j ≤ n`,
  `𝔼[G S_j²] ≥ 𝔼[G S_k²]` (the submartingale property of `S²`);
* `hajek_renyi`: **the Hájek–Rényi inequality.** If `c₀ ≥ c₁ ≥ ⋯ ≥ 0` and `ε > 0`, then
  `ε² Pr[max_{k ≤ n} c_k |S_k| ≥ ε] ≤ ∑_{i < n} c_{i+1}² vᵢ`.

With `c ≡ 1` this is Kolmogorov's maximal inequality.

**Proof.** Put `Y = ∑_{j ≤ n} w_j S_j²` with `w_j = c_j² - c_{j+1}²` (`j < n`), `w_n = c_n²`, so
`w ≥ 0` and `∑_{j ≥ k} w_j = c_k²`. For the first-passage event `A_k` of `c_k |S_k| ≥ ε`,
`ε² Pr[A_k] ≤ c_k² 𝔼[1_{A_k} S_k²] ≤ ∑_{j ≥ k} w_j 𝔼[1_{A_k} S_j²] ≤ 𝔼[1_{A_k} Y]`; the `A_k`
are disjoint and `𝔼 Y = ∑ᵢ c_{i+1}² vᵢ`.

## References
* J. Hájek and A. Rényi, *Generalization of an inequality of Kolmogorov*,
  Acta Math. Acad. Sci. Hungar. 6 (1955).
-/

open Finset EfronStein KolmogorovMaximal Etemadi Ottaviani HoffmannJorgensen

namespace HajekRenyi

variable {α : Type*} [Fintype α] {r : α → ℝ} {n : ℕ}

/-- The variance of the `i`-th summand. -/
def v (r : α → ℝ) (φ : Fin n → α → ℝ) (i : Fin n) : ℝ := ∑ c, r c * φ i c ^ 2

/-- **Orthogonality of increments**: `𝔼 S_j² = ∑_{i < j} vᵢ`. -/
theorem E_sq_S (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ) (hφ : ∀ i, ∑ c, r c * φ i c = 0)
    (j : ℕ) (hj : j ≤ n) :
    E r (fun x => S φ j x ^ 2) = ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < j), v r φ i := by
  induction j with
  | zero => simp [S_zero, E]
  | succ j ih =>
    have hjn : j < n := by omega
    have hfil : univ.filter (fun i : Fin n => (i : ℕ) < j + 1) =
        insert ⟨j, hjn⟩ (univ.filter fun i : Fin n => (i : ℕ) < j) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    rw [hfil, sum_insert (by simp), ← ih (by omega)]
    have hexp : ∀ x, S φ (j + 1) x ^ 2 = S φ j x ^ 2 +
        (2 * S φ j x * φ ⟨j, hjn⟩ (x ⟨j, hjn⟩) + 1 * φ ⟨j, hjn⟩ (x ⟨j, hjn⟩) ^ 2) := by
      intro x; rw [S_succ φ hjn]; ring
    simp only [hexp]
    rw [E_add, E_add]
    have h1 := E_mul_coord hr1 ⟨j, hjn⟩ (fun x => 2 * S φ j x)
      (fun x c => by
        rw [S_update φ (show j ≤ ((⟨j, hjn⟩ : Fin n) : ℕ) from le_rfl) x c]) (φ ⟨j, hjn⟩)
    have h2 := E_mul_coord hr1 ⟨j, hjn⟩ (fun _ => (1 : ℝ)) (fun _ _ => rfl)
      (fun c => φ ⟨j, hjn⟩ c ^ 2)
    rw [h1, h2, hφ, E_const hr1, mul_zero, one_mul, v]
    ring

/-- **Submartingale property of `S²`.** -/
theorem E_mul_sq_ge (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) {k j : ℕ} (hkj : k ≤ j) (G : (Fin n → α) → ℝ)
    (hG0 : ∀ x, 0 ≤ G x)
    (hG : ∀ i : Fin n, k ≤ i → ∀ x c, G (Function.update x i c) = G x) :
    E r (fun x => G x * S φ k x ^ 2) ≤ E r (fun x => G x * S φ j x ^ 2) := by
  have hdep : ∀ m, k ≤ m → ∀ i : Fin n, m ≤ i → ∀ x c,
      G (Function.update x i c) * S φ k (Function.update x i c) = G x * S φ k x :=
    fun m hm i hi x c => by rw [hG i (by omega), S_update φ (by omega)]
  have o1 := E_mul_increment hr1 φ hφ (k := k) (fun x => G x * S φ k x) (hdep k le_rfl)
  have o2 := E_mul_increment hr1 φ hφ (k := j) (fun x => G x * S φ k x) (hdep j hkj)
  have hpt : ∀ x, G x * S φ k x ^ 2 + 2 * (G x * S φ k x * (S φ n x - S φ k x)) +
      (-2) * (G x * S φ k x * (S φ n x - S φ j x)) ≤ G x * S φ j x ^ 2 := by
    intro x
    nlinarith [mul_nonneg (hG0 x) (sq_nonneg (S φ j x - S φ k x))]
  have := E_mono hr0 hpt
  rw [E_add, E_add] at this
  simp only [E] at this o1 o2 ⊢
  have e1 : ∑ x, (∏ i, r (x i)) * (2 * (G x * S φ k x * (S φ n x - S φ k x))) =
      2 * ∑ x, (∏ i, r (x i)) * (G x * S φ k x * (S φ n x - S φ k x)) := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  have e2 : ∑ x, (∏ i, r (x i)) * ((-2) * (G x * S φ k x * (S φ n x - S φ j x))) =
      (-2) * ∑ x, (∏ i, r (x i)) * (G x * S φ k x * (S φ n x - S φ j x)) := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [e1, e2, o1, o2] at this
  linarith

/-- The weights `w_j = c_j² - c_{j+1}²` (`j < n`), `w_n = c_n²`. -/
def w (n : ℕ) (c : ℕ → ℝ) (j : ℕ) : ℝ := c j ^ 2 - if j < n then c (j + 1) ^ 2 else 0

theorem w_nonneg (c : ℕ → ℝ) (hc0 : ∀ k, 0 ≤ c k) (hc : ∀ k, c (k + 1) ≤ c k) (j : ℕ) :
    0 ≤ w n c j := by
  simp only [w]
  split_ifs
  · nlinarith [hc0 (j + 1), hc j]
  · nlinarith [sq_nonneg (c j)]

/-- Telescoping: `∑_{k ≤ j ≤ n} w_j = c_k²`. -/
theorem sum_w (c : ℕ → ℝ) {k : ℕ} (hk : k ≤ n) : ∑ j ∈ Ico k (n + 1), w n c j = c k ^ 2 := by
  obtain ⟨d, hd⟩ : ∃ d, k + d = n := ⟨n - k, by omega⟩
  induction d generalizing k with
  | zero =>
    subst hd
    simp [w]
  | succ d ih =>
    rw [sum_eq_sum_Ico_succ_bot (by omega), ih (k := k + 1) (by omega) (by omega), w,
      ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    ring

open Classical in
/-- **The Hájek–Rényi inequality.** -/
theorem hajek_renyi (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) (c : ℕ → ℝ) (hc0 : ∀ k, 0 ≤ c k)
    (hc : ∀ k, c (k + 1) ≤ c k) {ε : ℝ} (hε : 0 < ε) :
    ε ^ 2 * E r (fun x => if ∃ k ≤ n, ε ≤ c k * |S φ k x| then 1 else 0) ≤
      ∑ i : Fin n, c (i + 1) ^ 2 * v r φ i := by
  set F : ℕ → (Fin n → α) → Prop := fun k x =>
    ε ≤ c k * |S φ k x| ∧ ∀ j < k, c j * |S φ j x| < ε
  set A : ℕ → (Fin n → α) → ℝ := fun k x => if F k x then 1 else 0
  set Y : (Fin n → α) → ℝ := fun x => ∑ j ∈ range (n + 1), w n c j * S φ j x ^ 2
  have hA0 : ∀ k x, 0 ≤ A k x := fun k x => by simp only [A]; split_ifs <;> norm_num
  have hY0 : ∀ x, 0 ≤ Y x := fun x =>
    sum_nonneg fun j _ => mul_nonneg (w_nonneg c hc0 hc j) (sq_nonneg _)
  -- covering and disjointness
  have hcover : ∀ x, (if ∃ k ≤ n, ε ≤ c k * |S φ k x| then (1 : ℝ) else 0) ≤
      ∑ k ∈ range (n + 1), A k x := by
    intro x
    split_ifs with h
    · have hk : Nat.find h ≤ n ∧ ε ≤ c (Nat.find h) * |S φ (Nat.find h) x| := Nat.find_spec h
      have hf : F (Nat.find h) x := ⟨hk.2, fun j hj => by
        have := Nat.find_min h hj
        push Not at this
        exact this (by omega)⟩
      have := single_le_sum (f := fun j => A j x) (fun j _ => hA0 j x)
        (mem_range.mpr (Nat.lt_succ_of_le hk.1))
      have hAk : A (Nat.find h) x = 1 := by
        simp only [A]; rw [ite_eq_left_of_eq_true _ _ (eq_true hf)]
      calc (1 : ℝ) = A (Nat.find h) x := hAk.symm
        _ ≤ _ := this
    · exact sum_nonneg fun j _ => hA0 j x
  have hdisj : ∀ x, ∑ k ∈ range (n + 1), A k x ≤ 1 := by
    intro x
    by_contra hgt
    push Not at hgt
    have : 1 < #((range (n + 1)).filter fun k => F k x) := by
      simp only [A] at hgt
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_one] at hgt
      exact_mod_cast hgt
    obtain ⟨u, hu, u', hu', huu⟩ := one_lt_card.mp this
    simp only [mem_filter] at hu hu'
    rcases lt_or_gt_of_ne huu with h | h
    · exact absurd hu.2.1 (not_le.mpr (hu'.2.2 u h))
    · exact absurd hu'.2.1 (not_le.mpr (hu.2.2 u' h))
  -- each piece
  have hpiece : ∀ k ∈ range (n + 1), ε ^ 2 * E r (A k) ≤ E r (fun x => A k x * Y x) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hAdep : ∀ i : Fin n, k ≤ i → ∀ x c', A k (Function.update x i c') = A k x := by
      intro i hi x c'
      have hS : ∀ j ≤ k, S φ j (Function.update x i c') = S φ j x := fun j hj =>
        S_update φ (le_trans hj hi) x c'
      have : F k (Function.update x i c') ↔ F k x := by
        simp only [F, hS k le_rfl]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => by rw [← hS j hj.le]; exact h2 j hj⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => by rw [hS j hj.le]; exact h2 j hj⟩
      simp only [A, this]
    have h1 : ε ^ 2 * E r (A k) ≤ c k ^ 2 * E r (fun x => A k x * S φ k x ^ 2) := by
      have hpt : ∀ x, ε ^ 2 * A k x ≤ c k ^ 2 * (A k x * S φ k x ^ 2) := by
        intro x
        simp only [A]
        split_ifs with h
        · have h' : ε ^ 2 ≤ (c k * |S φ k x|) ^ 2 := pow_le_pow_left₀ hε.le h.1 2
          rw [mul_pow, sq_abs] at h'
          linarith
        · simp
      have := E_mono hr0 hpt
      simp only [E] at this ⊢
      rw [mul_sum, mul_sum]
      convert this using 2 with x _ x _ <;> ring
    have h2 : c k ^ 2 * E r (fun x => A k x * S φ k x ^ 2) ≤
        ∑ j ∈ range (n + 1), w n c j * E r (fun x => A k x * S φ j x ^ 2) := by
      rw [← sum_w c hkn, sum_mul]
      calc ∑ j ∈ Ico k (n + 1), w n c j * E r (fun x => A k x * S φ k x ^ 2)
          ≤ ∑ j ∈ Ico k (n + 1), w n c j * E r (fun x => A k x * S φ j x ^ 2) := by
            gcongr with j hj
            · exact w_nonneg c hc0 hc j
            · exact E_mul_sq_ge hr0 hr1 φ hφ (mem_Ico.mp hj).1 (A k) (hA0 k) hAdep
        _ ≤ ∑ j ∈ range (n + 1), w n c j * E r (fun x => A k x * S φ j x ^ 2) := by
            refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ =>
              mul_nonneg (w_nonneg c hc0 hc j)
                (E_nonneg hr0 fun x => mul_nonneg (hA0 k x) (sq_nonneg _))
            simp only [mem_Ico] at hj; simp only [mem_range]; omega
    have h3 : ∑ j ∈ range (n + 1), w n c j * E r (fun x => A k x * S φ j x ^ 2) =
        E r (fun x => A k x * Y x) := by
      simp only [Y, mul_sum]
      rw [E_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [E, mul_sum]
      exact sum_congr rfl fun x _ => by ring
    linarith
  -- `𝔼 Y = ∑ᵢ c_{i+1}² vᵢ`
  have hEY : E r Y = ∑ i : Fin n, c (i + 1) ^ 2 * v r φ i := by
    simp only [Y]
    rw [E_sum]
    have : ∀ j ∈ range (n + 1), E r (fun x => w n c j * S φ j x ^ 2) =
        ∑ i : Fin n, if (i : ℕ) < j then w n c j * v r φ i else 0 := by
      intro j hj
      have : E r (fun x => w n c j * S φ j x ^ 2) = w n c j * E r (fun x => S φ j x ^ 2) := by
        simp only [E, mul_sum]; exact sum_congr rfl fun x _ => by ring
      rw [this, E_sq_S hr1 φ hφ j (Nat.lt_succ_iff.mp (mem_range.mp hj)), mul_sum, sum_filter]
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, ← sum_mul, ← sum_w c (show (i : ℕ) + 1 ≤ n by omega)]
    congr 2
    ext j; simp only [mem_filter, mem_range, mem_Ico]; omega
  calc ε ^ 2 * E r (fun x => if ∃ k ≤ n, ε ≤ c k * |S φ k x| then 1 else 0)
      ≤ ε ^ 2 * E r (fun x => ∑ k ∈ range (n + 1), A k x) := by gcongr; exact E_mono hr0 hcover
    _ = ∑ k ∈ range (n + 1), ε ^ 2 * E r (A k) := by rw [E_sum, mul_sum]
    _ ≤ ∑ k ∈ range (n + 1), E r (fun x => A k x * Y x) := sum_le_sum hpiece
    _ = E r (fun x => (∑ k ∈ range (n + 1), A k x) * Y x) := by
        rw [← E_sum]; simp only [sum_mul]
    _ ≤ E r Y := E_mono hr0 fun x => by
        have := hdisj x
        have h0 : 0 ≤ ∑ k ∈ range (n + 1), A k x := sum_nonneg fun j _ => hA0 j x
        nlinarith [hY0 x]
    _ = _ := hEY

end HajekRenyi
