/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.KolmogorovMaximal

/-!
# Etemadi's maximal inequality

Let `S_k = ∑_{i < k} φᵢ(xᵢ)` be the partial sums of independent (not necessarily centred or
identically distributed) summands under a product law `rⁿ` on a finite set.

**Theorem** (`Etemadi.etemadi`; Etemadi 1985). If `Pr[|S_k| ≥ α] ≤ M` for every `k ≤ n`, then
`Pr[max_{k ≤ n} |S_k| ≥ 3α] ≤ 3M`.

The independence input is `Etemadi.E_mul_of_disjoint`: functions of disjoint sets of
coordinates are uncorrelated, `𝔼[G H] = 𝔼[G] 𝔼[H]`.

**Proof.** Let `A_k` be the event that `k` is the first time with `|S_k| ≥ 3α`. On the event
`max |S_k| ≥ 3α` either `|S_n| ≥ α`, or some `A_k` occurs together with `|S_n| < α`, which
forces `|S_n - S_k| > 2α`. Since `A_k` depends on the coordinates `< k` and `S_n - S_k` on the
coordinates `≥ k`, `Pr[A_k, |S_n - S_k| > 2α] = Pr[A_k] Pr[|S_n - S_k| > 2α] ≤ 2M Pr[A_k]`,
and the `A_k` are disjoint.

## References
* N. Etemadi, *On some classical results in probability theory*, Sankhyā Ser. A 47 (1985).
-/

open Finset EfronStein KolmogorovMaximal

namespace Etemadi

variable {α : Type*} [Fintype α] {r : α → ℝ}

/-- **Independence of disjoint blocks of coordinates**: if `G` depends only on the
coordinates in `T` and `H` only on those outside `T`, then `𝔼[G H] = 𝔼[G] 𝔼[H]`. -/
theorem E_mul_of_disjoint (hr1 : ∑ c, r c = 1) {n : ℕ} (T : Set (Fin n))
    (G H : (Fin n → α) → ℝ) (hG : ∀ x y, (∀ i ∈ T, x i = y i) → G x = G y)
    (hH : ∀ x y, (∀ i ∉ T, x i = y i) → H x = H y) :
    E r (fun x => G x * H x) = E r G * E r H := by
  induction n with
  | zero =>
    simp only [E, Finset.univ_unique, sum_singleton, univ_eq_empty, prod_empty, one_mul]
  | succ n ih =>
    set T' : Set (Fin n) := {i | i.succ ∈ T}
    have hG' : ∀ b, ∀ x y : Fin n → α, (∀ i ∈ T', x i = y i) →
        G (Fin.cons b x) = G (Fin.cons b y) := by
      intro b x y hxy
      refine hG _ _ fun i hi => ?_
      cases i using Fin.cases with
      | zero => rfl
      | succ i => simpa using hxy i hi
    have hH' : ∀ b, ∀ x y : Fin n → α, (∀ i ∉ T', x i = y i) →
        H (Fin.cons b x) = H (Fin.cons b y) := by
      intro b x y hxy
      refine hH _ _ fun i hi => ?_
      cases i using Fin.cases with
      | zero => rfl
      | succ i => simpa using hxy i hi
    have hsplit : ∀ b, E r (fun y => G (Fin.cons b y) * H (Fin.cons b y)) =
        E r (fun y => G (Fin.cons b y)) * E r (fun y => H (Fin.cons b y)) :=
      fun b => ih T' _ _ (hG' b) (hH' b)
    rw [E_cons, E_cons G, E_cons H]
    simp only [hsplit]
    by_cases h0 : (0 : Fin (n + 1)) ∈ T
    · -- `H` does not see coordinate `0`
      have hHc : ∀ b c, E r (fun y => H (Fin.cons b y)) = E r (fun y => H (Fin.cons c y)) := by
        intro b c
        congr 1; funext y
        refine hH _ _ fun i hi => ?_
        cases i using Fin.cases with
        | zero => exact absurd h0 hi
        | succ i => rfl
      obtain ⟨c₀⟩ : Nonempty α := by
        by_contra h; rw [not_nonempty_iff] at h; simp at hr1
      simp only [hHc _ c₀, ← mul_assoc, ← sum_mul, hr1, one_mul]
    · have hGc : ∀ b c, E r (fun y => G (Fin.cons b y)) = E r (fun y => G (Fin.cons c y)) := by
        intro b c
        congr 1; funext y
        refine hG _ _ fun i hi => ?_
        cases i using Fin.cases with
        | zero => exact absurd hi h0
        | succ i => rfl
      obtain ⟨c₀⟩ : Nonempty α := by
        by_contra h; rw [not_nonempty_iff] at h; simp at hr1
      simp only [hGc _ c₀]
      rw [← sum_mul, hr1, one_mul]
      simp only [mul_left_comm _ (E r fun y => G (Fin.cons c₀ y)), ← mul_sum]

variable {n : ℕ}

theorem E_nonneg (hr0 : ∀ c, 0 ≤ r c) {f : (Fin n → α) → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ E r f :=
  sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun _ _ => hr0 _) (h x)

open Classical in
/-- **Etemadi's maximal inequality.** -/
theorem etemadi (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ) (a M : ℝ)
    (hM : ∀ k ≤ n, E r (fun x => if a ≤ |S φ k x| then 1 else 0) ≤ M) :
    E r (fun x => if ∃ k ≤ n, 3 * a ≤ |S φ k x| then 1 else 0) ≤ 3 * M := by
  set A : ℕ → (Fin n → α) → ℝ := fun k x => if first φ (3 * a) k x then 1 else 0
  set B : ℕ → (Fin n → α) → ℝ := fun k x => if 2 * a < |S φ n x - S φ k x| then 1 else 0
  have hA0 : ∀ k x, 0 ≤ A k x := fun k x => by simp only [A]; split_ifs <;> norm_num
  have hB0 : ∀ k x, 0 ≤ B k x := fun k x => by simp only [B]; split_ifs <;> norm_num
  have hM0 : 0 ≤ M := (E_nonneg hr0 fun x => by split_ifs <;> norm_num).trans (hM 0 (by omega))
  -- pointwise covering
  have hcover : ∀ x, (if ∃ k ≤ n, 3 * a ≤ |S φ k x| then (1 : ℝ) else 0) ≤
      (if a ≤ |S φ n x| then 1 else 0) + ∑ k ∈ range (n + 1), A k x * B k x := by
    intro x
    have hsum0 : 0 ≤ ∑ k ∈ range (n + 1), A k x * B k x :=
      sum_nonneg fun k _ => mul_nonneg (hA0 k x) (hB0 k x)
    split_ifs with h hn
    · linarith
    · let k := Nat.find h
      have hk : k ≤ n ∧ 3 * a ≤ |S φ k x| := Nat.find_spec h
      have hmin : ∀ j < k, |S φ j x| < 3 * a := fun j hj => by
        have := Nat.find_min h hj
        push Not at this
        exact this (by omega)
      have hf : first φ (3 * a) k x := ⟨hk.2, hmin⟩
      have hAk : A k x = 1 := by simp only [A, hf, ↓reduceIte]
      have hBk : B k x = 1 := by
        simp only [B]
        rw [ite_eq_left_iff.mpr]
        intro hc; exfalso; apply hc
        push Not at hn
        have := abs_sub_abs_le_abs_sub (S φ k x) (S φ n x)
        rw [abs_sub_comm] at this
        linarith [hk.2]
      have hle := single_le_sum (f := fun j => A j x * B j x)
        (fun j _ => mul_nonneg (hA0 j x) (hB0 j x)) (mem_range.mpr (Nat.lt_succ_of_le hk.1))
      rw [hAk, hBk] at hle
      linarith
    · linarith
    · exact add_nonneg le_rfl hsum0
  -- disjointness of the first-passage events
  have hdisj : ∀ x, ∑ k ∈ range (n + 1), A k x ≤ 1 := by
    intro x
    by_contra hgt
    push Not at hgt
    have : 1 < #((range (n + 1)).filter fun k => first φ (3 * a) k x) := by
      have e : ∑ k ∈ range (n + 1), A k x =
          #((range (n + 1)).filter fun k => first φ (3 * a) k x) := by
        simp only [A]; rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_one]
      rw [e] at hgt; exact_mod_cast hgt
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp this
    simp only [mem_filter] at hu hv
    rcases lt_or_gt_of_ne huv with h | h
    · exact absurd hu.2.1 (not_le.mpr (hv.2.2 u h))
    · exact absurd hv.2.1 (not_le.mpr (hu.2.2 v h))
  -- independence: `A_k` sees coordinates `< k`, `B_k` coordinates `≥ k`
  have hindep : ∀ k ∈ range (n + 1), E r (fun x => A k x * B k x) = E r (A k) * E r (B k) := by
    intro k _
    refine E_mul_of_disjoint hr1 {i | (i : ℕ) < k} _ _ ?_ ?_
    · intro x y hxy
      have hS : ∀ j ≤ k, S φ j x = S φ j y := fun j hj =>
        sum_congr rfl fun i hi => by
          rw [hxy i (by simp only [mem_filter] at hi; simp only [Set.mem_ofPred_eq]; omega)]
      have : first φ (3 * a) k x ↔ first φ (3 * a) k y := by
        simp only [first, hS k le_rfl]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => by rw [← hS j hj.le]; exact h2 j hj⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => by rw [hS j hj.le]; exact h2 j hj⟩
      simp only [A, this]
    · intro x y hxy
      have : S φ n x - S φ k x = S φ n y - S φ k y := by
        rw [S_sub, S_sub]
        refine sum_congr rfl fun i hi => ?_
        rw [hxy i (by simp only [mem_filter] at hi; simp only [Set.mem_ofPred_eq]; omega)]
      simp only [B, this]
  -- `Pr[|S_n - S_k| > 2a] ≤ 2M`
  have hBle : ∀ k ∈ range (n + 1), E r (B k) ≤ 2 * M := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hpt : ∀ x, B k x ≤ (if a ≤ |S φ n x| then 1 else 0) +
        (if a ≤ |S φ k x| then 1 else 0) := by
      intro x
      simp only [B]
      split_ifs with h1 h2 h3 <;> try norm_num
      exfalso
      have := abs_sub (S φ n x) (S φ k x)
      linarith
    have := E_mono hr0 hpt
    rw [E_add] at this
    linarith [hM n le_rfl, hM k hkn]
  have hAsum : ∑ k ∈ range (n + 1), E r (A k) ≤ 1 := by
    rw [← E_sum]
    calc E r (fun x => ∑ k ∈ range (n + 1), A k x) ≤ E r (fun _ => (1 : ℝ)) := E_mono hr0 hdisj
      _ = 1 := E_const hr1 1
  calc E r (fun x => if ∃ k ≤ n, 3 * a ≤ |S φ k x| then 1 else 0)
      ≤ E r (fun x => (if a ≤ |S φ n x| then 1 else 0) +
          ∑ k ∈ range (n + 1), A k x * B k x) := E_mono hr0 hcover
    _ = E r (fun x => if a ≤ |S φ n x| then 1 else 0) +
          ∑ k ∈ range (n + 1), E r (A k) * E r (B k) := by
        rw [E_add, E_sum, sum_congr rfl hindep]
    _ ≤ M + ∑ k ∈ range (n + 1), E r (A k) * (2 * M) := by
        gcongr with k hk
        · exact hM n le_rfl
        · exact E_nonneg hr0 (hA0 k)
        · exact hBle k hk
    _ = M + 2 * M * ∑ k ∈ range (n + 1), E r (A k) := by
        rw [mul_sum]; congr 1; exact sum_congr rfl fun k _ => by ring
    _ ≤ M + 2 * M * 1 := by gcongr
    _ = 3 * M := by ring

end Etemadi
