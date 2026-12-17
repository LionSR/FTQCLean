/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The Benjamini–Hochberg procedure controls the false discovery rate

Given p-values `p₁, …, p_m` and a level `q`, the Benjamini–Hochberg (BH) procedure computes
`R = max {k ≤ m : #{j : p_j ≤ q k / m} ≥ k}` and rejects every hypothesis with `p_i ≤ q R / m`.

## Deterministic part

* `R_anti`: lowering p-values can only increase `R`.
* `key`: let `p⁰` be `p` with `p_i` replaced by `0`.  Then `i` is rejected for `p` iff
  `p_i ≤ q R(p⁰) / m`, and in that case `R(p) = R(p⁰)`.  So whether `i` is rejected, and the
  number of rejections when it is, depend on `p_i` only through one threshold that does not
  involve `p_i`.

## FDR control

We work in a discrete model.  The p-value of hypothesis `j` is `(a_j + 1) / N`, where
`a_j ∈ {0, …, N-1}` are independent with laws `w_j`, and every true null has the uniform law.
`fdr_le` proves `FDR = E[V / max(R, 1)] ≤ q · m₀ / m`, where `V` is the number of rejected
true nulls and `m₀` the number of true nulls.  The proof resamples the coordinate of each null
(`resample`) and uses `key`.
-/

open Finset

namespace BH

variable {m : ℕ} (q : ℝ)

/-- `#{j : p_j ≤ q k / m}`. -/
noncomputable def cnt (p : Fin m → ℝ) (k : ℕ) : ℕ := (univ.filter fun j => p j ≤ q * k / m).card

/-- The BH number of rejections. -/
noncomputable def R (p : Fin m → ℝ) : ℕ := ((range (m + 1)).filter fun k => k ≤ cnt q p k).sup id

variable {q}

theorem le_R {p : Fin m → ℝ} {k : ℕ} (hk : k ≤ m) (h : k ≤ cnt q p k) : k ≤ R q p :=
  le_sup (f := id) (mem_filter.2 ⟨mem_range.2 (by omega), h⟩)

theorem R_spec (p : Fin m → ℝ) : R q p ≤ cnt q p (R q p) ∧ R q p ≤ m := by
  have hne : ((range (m + 1)).filter fun k => k ≤ cnt q p k).Nonempty :=
    ⟨0, mem_filter.2 ⟨mem_range.2 (by omega), Nat.zero_le _⟩⟩
  obtain ⟨k, hk, he⟩ := exists_mem_eq_sup _ hne id
  obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
  have : R q p = k := he
  rw [this]
  exact ⟨hk2, by rw [mem_range] at hk1; omega⟩

theorem cnt_mono (hq : 0 ≤ q) {p p' : Fin m → ℝ} (hpp : ∀ j, p' j ≤ p j) {k k' : ℕ}
    (hk : k ≤ k') : cnt q p k ≤ cnt q p' k' := by
  refine card_le_card fun j hj => ?_
  rw [mem_filter] at hj ⊢
  refine ⟨hj.1, (hpp j).trans (hj.2.trans ?_)⟩
  have : (k : ℝ) ≤ k' := by exact_mod_cast hk
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this hq) (Nat.cast_nonneg _)

/-- Lower p-values give more rejections. -/
theorem R_anti (hq : 0 ≤ q) {p p' : Fin m → ℝ} (hpp : ∀ j, p' j ≤ p j) : R q p ≤ R q p' :=
  le_R (R_spec p).2 ((R_spec p).1.trans (cnt_mono hq hpp le_rfl))

/-- **Leave-one-out lemma.** -/
theorem key (hq : 0 ≤ q) (p : Fin m → ℝ) (i : Fin m) (hpi : 0 ≤ p i) :
    (p i ≤ q * R q p / m ↔ p i ≤ q * R q (Function.update p i 0) / m) ∧
      (p i ≤ q * R q (Function.update p i 0) / m → R q p = R q (Function.update p i 0)) := by
  set p0 := Function.update p i 0
  have hle : R q p ≤ R q p0 := R_anti hq fun j => by
    by_cases hj : j = i
    · subst hj; simp [p0, hpi]
    · simp [p0, hj]
  have h2 : p i ≤ q * R q p0 / m → R q p = R q p0 := by
    intro h
    refine le_antisymm hle (le_R (R_spec p0).2 ((R_spec p0).1.trans_eq ?_))
    unfold cnt
    congr 1
    refine filter_congr fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      simp only [p0, Function.update_self]
      have : 0 ≤ q * R q p0 / m := by positivity
      exact ⟨fun _ => h, fun _ => this⟩
    · simp [p0, hj]
  refine ⟨⟨fun h => h.trans ?_, fun h => by rw [h2 h]; exact h⟩, h2⟩
  have : (R q p : ℝ) ≤ R q p0 := by exact_mod_cast hle
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this hq) (Nat.cast_nonneg _)

section Grid

variable {N : ℕ}

/-- Grid p-values `(a_j + 1) / N`. -/
noncomputable def pv (a : Fin m → Fin N) (j : Fin m) : ℝ := ((a j : ℕ) + 1 : ℝ) / N

/-- The false discovery proportion contributed by hypothesis `i`. -/
noncomputable def fdp (q : ℝ) (a : Fin m → Fin N) (i : Fin m) : ℝ :=
  (if pv a i ≤ q * R q (pv a) / m then 1 else 0) / max (R q (pv a) : ℝ) 1

/-- The product law of the grid indices. -/
def P (w : Fin m → Fin N → ℝ) (a : Fin m → Fin N) : ℝ := ∏ j, w j (a j)

/-- The false discovery rate `E[V / max(R,1)]` for the true nulls `H₀`. -/
noncomputable def FDR (q : ℝ) (w : Fin m → Fin N → ℝ) (H₀ : Finset (Fin m)) : ℝ :=
  ∑ a, P w a * ∑ i ∈ H₀, fdp q a i

/-- **Resampling a coordinate** leaves a product law invariant. -/
theorem resample (w : Fin m → Fin N → ℝ) (i : Fin m) (hw : ∑ t, w i t = 1)
    (G : (Fin m → Fin N) → ℝ) :
    ∑ a, P w a * G a = ∑ a, P w a * ∑ t, w i t * G (Function.update a i t) := by
  have hP : ∀ a t, P w (Function.update a i t) * w i (a i) = P w a * w i t := by
    intro a t
    unfold P
    rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i)]
    rw [Function.update_self]
    have : ∏ j ∈ univ.erase i, w j (Function.update a i t j) = ∏ j ∈ univ.erase i, w j (a j) :=
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    rw [this]
    ring
  let σ : (Fin m → Fin N) × Fin N ≃ (Fin m → Fin N) × Fin N :=
    { toFun := fun p => (Function.update p.1 i p.2, p.1 i)
      invFun := fun p => (Function.update p.1 i p.2, p.1 i)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  calc ∑ a, P w a * G a = ∑ a, ∑ t, P w a * w i t * G a := by
        refine sum_congr rfl fun a _ => ?_
        rw [← sum_mul, ← mul_sum, hw, mul_one]
    _ = ∑ a, ∑ t, P w (Function.update a i t) * w i (a i) * G a := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun t _ => ?_
        rw [hP]
    _ = ∑ p : (Fin m → Fin N) × Fin N, P w (Function.update p.1 i p.2) * w i (p.1 i) * G p.1 := by
        rw [Fintype.sum_prod_type]
    _ = ∑ p : (Fin m → Fin N) × Fin N, P w p.1 * w i p.2 * G (Function.update p.1 i p.2) := by
        refine Fintype.sum_equiv σ _ _ fun p => ?_
        simp [σ]
    _ = ∑ a, P w a * ∑ t, w i t * G (Function.update a i t) := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun t _ => by ring

/-- At most `N x` grid points `(t + 1)/N` lie below `x ≥ 0`. -/
theorem card_grid_le (hN : 0 < N) {x : ℝ} (hx : 0 ≤ x) :
    ((univ.filter fun t : Fin N => ((t : ℕ) + 1 : ℝ) / N ≤ x).card : ℝ) ≤ N * x := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : (univ.filter fun t : Fin N => ((t : ℕ) + 1 : ℝ) / N ≤ x).card ≤ ⌊N * x⌋₊ := by
    refine (card_le_card_of_injOn (fun t : Fin N => (t : ℕ)) (fun t ht => ?_)
      (fun a _ b _ h => Fin.val_injective h)).trans (card_range _).le
    rw [coe_filter, Set.mem_ofPred_eq, div_le_iff₀ hN'] at ht
    rw [coe_range, Set.mem_Iio]
    change (t : ℕ) < _
    have : ((t : ℕ) + 1 : ℝ) ≤ N * x := by linarith [ht]
    have := Nat.le_floor (by exact_mod_cast this : (((t : ℕ) + 1 : ℕ) : ℝ) ≤ N * x)
    omega
  calc ((univ.filter fun t : Fin N => ((t : ℕ) + 1 : ℝ) / N ≤ x).card : ℝ)
      ≤ ⌊N * x⌋₊ := by exact_mod_cast hsub
    _ ≤ N * x := Nat.floor_le (by positivity)

/-- **Benjamini–Hochberg controls the FDR.**  With independent grid p-values and uniform
true nulls, `FDR ≤ q · m₀ / m`. -/
theorem fdr_le (hq : 0 ≤ q) (hN : 0 < N) (w : Fin m → Fin N → ℝ) (hw0 : ∀ j t, 0 ≤ w j t)
    (hw1 : ∀ j, ∑ t, w j t = 1) (H₀ : Finset (Fin m)) (hnull : ∀ i ∈ H₀, ∀ t, w i t = 1 / N) :
    FDR q w H₀ ≤ H₀.card * q / m := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hP0 : ∀ a, 0 ≤ P w a := fun a => prod_nonneg fun j _ => hw0 j (a j)
  have hP1 : ∑ a, P w a = 1 := by
    unfold P
    rw [← Fintype.prod_sum (fun j t => w j t)]
    exact prod_eq_one fun j _ => hw1 j
  -- per-null bound
  have hi : ∀ i ∈ H₀, ∑ a, P w a * fdp q a i ≤ q / m := by
    intro i hiH
    rw [resample w i (hw1 i)]
    calc ∑ a, P w a * ∑ t, w i t * fdp q (Function.update a i t) i
        ≤ ∑ a, P w a * (q / m) := by
          refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hP0 a)
          -- the threshold does not depend on the resampled coordinate
          have hpv : ∀ t, Function.update (pv (Function.update a i t)) i 0 =
              Function.update (pv a) i 0 := by
            intro t
            funext j
            by_cases hj : j = i
            · subst hj; simp
            · simp [pv, hj]
          have hpos : ∀ t, 0 ≤ pv (Function.update a i t) i := fun t => by unfold pv; positivity
          have hf : ∀ t, fdp q (Function.update a i t) i =
              (if ((t : ℕ) + 1 : ℝ) / N ≤ q * R q (Function.update (pv a) i 0) / m then 1 else 0) /
                max (R q (Function.update (pv a) i 0) : ℝ) 1 := by
            intro t
            have hk := key hq (pv (Function.update a i t)) i (hpos t)
            rw [hpv] at hk
            have hpt : pv (Function.update a i t) i = ((t : ℕ) + 1 : ℝ) / N := by
              simp [pv]
            unfold fdp
            rw [hpt] at hk ⊢
            by_cases hc : ((t : ℕ) + 1 : ℝ) / N ≤ q * R q (Function.update (pv a) i 0) / m
            · simp only [hc, ↓reduceIte, hk.2 hc]
            · have h1 : ¬(((t : ℕ) + 1 : ℝ) / N ≤ q * R q (pv (Function.update a i t)) / m) :=
                fun h => hc (hk.1.1 h)
              simp only [h1, hc, ↓reduceIte, zero_div]
          simp only [hf, hnull i hiH, ← mul_div_assoc, mul_ite, mul_one, mul_zero]
          generalize R q (Function.update (pv a) i 0) = r
          rw [← sum_div, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
          have hr1 : (0 : ℝ) < max (r : ℝ) 1 := lt_max_of_lt_right one_pos
          rw [div_le_iff₀ hr1]
          have hc := card_grid_le hN (x := q * r / m) (by positivity)
          have hrm : (r : ℝ) ≤ max (r : ℝ) 1 := le_max_left _ _
          calc ((univ.filter fun t : Fin N => ((t : ℕ) + 1 : ℝ) / N ≤ q * r / m).card : ℝ) *
                (1 / N) ≤ N * (q * r / m) * (1 / N) := by gcongr
            _ = q / m * r := by field_simp
            _ ≤ q / m * max (r : ℝ) 1 := by gcongr
      _ = q / m := by rw [← sum_mul, hP1, one_mul]
  unfold FDR
  simp only [mul_sum]
  rw [sum_comm]
  calc ∑ i ∈ H₀, ∑ a, P w a * fdp q a i ≤ ∑ _i ∈ H₀, q / m := sum_le_sum hi
    _ = H₀.card * q / m := by rw [sum_const, nsmul_eq_mul]; ring

end Grid

end BH
