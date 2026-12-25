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

The common argument of the maximal inequalities of Etemadi, Ottaviani, Hoffmann-Jørgensen and
Lévy is `Etemadi.prob_le_of_firstTime`.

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

theorem E_smul (a : ℝ) (g : (Fin n → α) → ℝ) : E r (fun x => a * g x) = a * E r g := by
  simp only [E, mul_sum]; exact sum_congr rfl fun x _ => by ring

theorem E_nonneg (hr0 : ∀ c, 0 ≤ r c) {f : (Fin n → α) → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ E r f :=
  sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun _ _ => hr0 _) (h x)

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
/-- The increment `S_n - S_k` depends only on the coordinates `≥ k`. -/
theorem sub_congr (φ : Fin n → α → ℝ) (k : ℕ) (x y : Fin n → α)
    (hxy : ∀ i : Fin n, ¬ (i : ℕ) < k → x i = y i) :
    S φ n x - S φ k x = S φ n y - S φ k y := by
  rw [S_sub, S_sub]
  refine sum_congr rfl fun i hi => ?_
  rw [hxy i (by simp only [mem_filter] at hi; omega)]

theorem E_not (hr1 : ∑ c, r c = 1) (p : (Fin n → α) → Prop) [DecidablePred p] :
    E r (fun x => if ¬p x then 1 else 0) = 1 - E r (fun x => if p x then 1 else 0) := by
  rw [eq_sub_iff_add_eq, ← E_add]
  refine (congrArg (E r) (funext fun x => ?_)).trans (E_const hr1 1)
  split_ifs <;> norm_num

/-- **The first-passage bound.** Let `P k` be events that depend on the coordinates `< k`, and
`D k` events that depend on the coordinates `≥ k`, with `Pr[D k] ≤ q`. If at the first time `k`
at which `P k` holds, the event `W` implies `X` or `D k`, and `W` implies that there is such a
time, then `Pr[W] ≤ Pr[X] + q Pr[∃ k ≤ n, P k]`: the first-passage events are disjoint, and that
of time `k` is independent of `D k`. -/
theorem prob_le_of_firstTime (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1)
    {P D : ℕ → (Fin n → α) → Prop} {W X : (Fin n → α) → Prop} [∀ k, DecidablePred (D k)]
    [DecidablePred W] [DecidablePred X] [DecidablePred fun x => ∃ k ≤ n, P k x] {q : ℝ}
    (hP : ∀ k x y, (∀ i : Fin n, (i : ℕ) < k → x i = y i) → (P k x ↔ P k y))
    (hD : ∀ k x y, (∀ i : Fin n, ¬ (i : ℕ) < k → x i = y i) → (D k x ↔ D k y))
    (hq : ∀ k ≤ n, E r (fun x => if D k x then 1 else 0) ≤ q)
    (hW : ∀ x, W x → ∃ k ≤ n, P k x)
    (hcover : ∀ k ≤ n, ∀ x, W x → P k x → (∀ j < k, ¬P j x) → X x ∨ D k x) :
    E r (fun x => if W x then 1 else 0) ≤ E r (fun x => if X x then 1 else 0) +
      q * E r (fun x => if ∃ k ≤ n, P k x then 1 else 0) := by
  classical
  set A : ℕ → (Fin n → α) → ℝ := fun k x => if P k x ∧ ∀ j < k, ¬P j x then 1 else 0
  set B : ℕ → (Fin n → α) → ℝ := fun k x => if D k x then 1 else 0
  have hA0 : ∀ k x, 0 ≤ A k x := fun k x => by simp only [A]; split_ifs <;> norm_num
  have hAB : ∀ k x, 0 ≤ A k x * B k x := fun k x =>
    mul_nonneg (hA0 k x) (by simp only [B]; split_ifs <;> norm_num)
  have hsum : ∀ x, ∑ k ∈ range (n + 1), A k x = if ∃ k ≤ n, P k x then 1 else 0 :=
    fun x => sum_firstTime n (fun k => P k x) fun _ => Iff.rfl
  have hindep : ∀ k, E r (fun x => A k x * B k x) = E r (A k) * E r (B k) := fun k =>
    E_mul_of_disjoint hr1 {i | (i : ℕ) < k} _ _
      (fun x y hxy => by
        have h : ∀ j ≤ k, (P j x ↔ P j y) := fun j hj => hP j x y fun i hi => hxy i (hi.trans_le hj)
        simp only [A, h k le_rfl]
        congr 1
        exact propext (and_congr_right fun _ => forall₂_congr fun j hj => not_congr (h j hj.le)))
      (fun x y hxy => by simp only [B, hD k x y hxy])
  have hpt : ∀ x, (if W x then (1 : ℝ) else 0) ≤
      (if X x then 1 else 0) + ∑ k ∈ range (n + 1), A k x * B k x := by
    intro x
    have h0 := sum_nonneg fun k (_ : k ∈ range (n + 1)) => hAB k x
    split_ifs with hw hx hx
    · linarith
    · obtain ⟨hk, hPk⟩ := Nat.find_spec (hW x hw)
      have hmin : ∀ j < Nat.find (hW x hw), ¬P j x := fun j hj hp =>
        Nat.find_min (hW x hw) hj ⟨hj.le.trans hk, hp⟩
      have hle := single_le_sum (fun k _ => hAB k x) (mem_range.2 (Nat.lt_succ_of_le hk))
      have h1 : A (Nat.find (hW x hw)) x * B (Nat.find (hW x hw)) x = 1 := by
        simp only [A, B]
        rw [ite_eq_left ⟨hPk, hmin⟩, ite_eq_left ((hcover _ hk x hw hPk hmin).resolve_left hx),
          one_mul]
      linarith
    · linarith
    · linarith
  calc _ ≤ _ := E_mono hr0 hpt
    _ = E r (fun x => if X x then 1 else 0) + ∑ k ∈ range (n + 1), E r (A k) * E r (B k) := by
        rw [E_add, E_sum, sum_congr rfl fun k _ => hindep k]
    _ ≤ E r (fun x => if X x then 1 else 0) + ∑ k ∈ range (n + 1), E r (A k) * q := by
        gcongr with k hk
        · exact E_nonneg hr0 (hA0 k)
        · exact hq k (Nat.lt_succ_iff.mp (mem_range.mp hk))
    _ = _ := by rw [← sum_mul, ← E_sum, mul_comm, funext hsum]

open Classical in
/-- **Etemadi's maximal inequality.** -/
theorem etemadi (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ) (a M : ℝ)
    (hM : ∀ k ≤ n, E r (fun x => if a ≤ |S φ k x| then 1 else 0) ≤ M) :
    E r (fun x => if ∃ k ≤ n, 3 * a ≤ |S φ k x| then 1 else 0) ≤ 3 * M := by
  have hM0 : 0 ≤ M := (E_nonneg hr0 fun x => by split_ifs <;> norm_num).trans (hM 0 (by omega))
  have h := prob_le_of_firstTime hr0 hr1 (q := 2 * M) (P := fun k x => 3 * a ≤ |S φ k x|)
    (D := fun k x => 2 * a < |S φ n x - S φ k x|) (X := fun x => a ≤ |S φ n x|)
    (fun k x y hxy => by rw [S_congr φ le_rfl hxy]) (fun k x y hxy => by rw [sub_congr φ k x y hxy])
    (fun k hk => by
      refine (E_mono hr0 (g := fun x => (if a ≤ |S φ n x| then 1 else 0) +
        (if a ≤ |S φ k x| then 1 else 0)) fun x => ?_).trans ?_
      · split_ifs with h1 h2 h3 <;> norm_num
        have := abs_sub (S φ n x) (S φ k x)
        linarith
      · rw [E_add]
        linarith [hM n le_rfl, hM k hk])
    (fun _ h => h) fun k _ x _ hk _ => or_iff_not_imp_left.2 fun hn => by
      have := abs_sub_abs_le_abs_sub (S φ k x) (S φ n x)
      rw [abs_sub_comm] at this
      linarith
  have h1 : E r (fun x => if ∃ k ≤ n, 3 * a ≤ |S φ k x| then 1 else 0) ≤ 1 :=
    (E_mono hr0 fun x => by split_ifs <;> norm_num).trans_eq (E_const (n := n) hr1 1)
  linarith [hM n le_rfl, mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * M)]

end Etemadi
