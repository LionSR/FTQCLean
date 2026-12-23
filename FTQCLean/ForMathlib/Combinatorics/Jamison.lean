/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.AlonFuredi

/-!
# Covering grids by hyperplanes: Jamison and Brouwer–Schrijver

* `card_le_grid` (**Alon–Füredi**, grid version): let `Sᵢ ⊆ K` be finite with `0 ∈ Sᵢ`. Affine
  hyperplanes covering every point of `S₁ × ⋯ × Sₙ` except the origin, but missing the origin,
  number at least `∑ᵢ (|Sᵢ| - 1)`.
* `jamison` (**Jamison**, 1977): over a finite field `F_q`, covering `F_qⁿ \ {0}` by hyperplanes
  avoiding `0` requires at least `n (q - 1)` hyperplanes.
* `brouwer_schrijver` (**Brouwer–Schrijver**, 1978): a set meeting every affine hyperplane of
  `F_qⁿ` has at least `n (q - 1) + 1` points.

The proof applies the Combinatorial Nullstellensatz to
`e ∏_j (a_j · x - b_j) - c ∏ᵢ ∏_{s ∈ Sᵢ \ {0}} (xᵢ - s)`, with constants chosen so that it
vanishes at the origin; it vanishes on the whole grid, while its coefficient of
`∏ᵢ xᵢ^{|Sᵢ| - 1}` is `-c ≠ 0` if there are fewer than `∑ᵢ (|Sᵢ| - 1)` hyperplanes.

## References
* R. E. Jamison, *Covering finite fields with cosets of subspaces*, J. Combin. Theory Ser. A 22
  (1977), 253–266.
* A. E. Brouwer, A. Schrijver, *The blocking number of an affine space*, J. Combin. Theory
  Ser. A 24 (1978), 251–253.
* N. Alon, *Combinatorial Nullstellensatz*, Combin. Probab. Comput. 8 (1999), Theorem 6.3.
-/

open Finset MvPolynomial

namespace Jamison

variable {K : Type*} [Field K] {ι : Type*}

/-- `Q_T(xᵢ) = ∏_{s ∈ T} (xᵢ - s)`. -/
noncomputable def Q (i : ι) (T : Finset K) : MvPolynomial ι K := ∏ s ∈ T, (X i - C s)

theorem totalDegree_Q_le (i : ι) (T : Finset K) : (Q i T).totalDegree ≤ #T := by
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [card_eq_sum_ones]
  refine sum_le_sum fun s _ => (totalDegree_sub _ _).trans ?_
  rw [totalDegree_X (R := K), totalDegree_C]
  simp

theorem coeff_X_mul_single (i : ι) (m : ι →₀ ℕ) (p : MvPolynomial ι K) (d : ℕ) :
    (X i * p).coeff (m + Finsupp.single i (d + 1)) = p.coeff (m + Finsupp.single i d) := by
  rw [show m + Finsupp.single i (d + 1) = Finsupp.single i 1 + (m + Finsupp.single i d) by
    rw [Finsupp.single_add, add_comm (Finsupp.single i d) (Finsupp.single i 1)]; abel]
  exact coeff_X_mul (R := K) _ _ _

/-- Multiplying by `Q_T(xᵢ)` shifts the top coefficient by `|T|` in the `i`-th exponent. -/
theorem coeff_Q_mul (i : ι) (T : Finset K) :
    ∀ (P : MvPolynomial ι K) (m : ι →₀ ℕ), P.totalDegree ≤ m.degree →
      (Q i T * P).coeff (m + Finsupp.single i #T) = P.coeff m := by
  induction T using Finset.cons_induction with
  | empty => intro P m _; simp [Q]
  | cons s T hs ih =>
    intro P m hP
    rw [Q, prod_cons, card_cons, mul_assoc, sub_mul, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply, coeff_X_mul_single,
      ← Q, ih P m hP, C_mul', AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
    have h0 : (Q i T * P).coeff (m + Finsupp.single i (#T + 1)) = 0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      have h1 := totalDegree_mul (Q i T) P
      have h2 := totalDegree_Q_le i T
      rw [← Finsupp.degree_apply, map_add, Finsupp.degree_single]
      omega
    rw [h0, smul_zero, sub_zero]

/-- The multi-index `∑_{i ∈ I} dᵢ eᵢ`. -/
noncomputable def idx (I : Finset ι) (d : ι → ℕ) : ι →₀ ℕ := ∑ i ∈ I, Finsupp.single i (d i)

theorem degree_idx (I : Finset ι) (d : ι → ℕ) : (idx I d).degree = ∑ i ∈ I, d i := by
  simp [idx, map_sum]

theorem totalDegree_prod_Q_le (I : Finset ι) (T : ι → Finset K) :
    (∏ i ∈ I, Q i (T i)).totalDegree ≤ ∑ i ∈ I, #(T i) :=
  (totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ => totalDegree_Q_le i (T i))

theorem coeff_prod_Q (I : Finset ι) (T : ι → Finset K) :
    (∏ i ∈ I, Q i (T i)).coeff (idx I fun i => #(T i)) = 1 := by
  induction I using Finset.cons_induction with
  | empty => simp [idx]
  | cons a I ha ih =>
    rw [prod_cons, idx, sum_cons, add_comm, ← idx, coeff_Q_mul a (T a), ih]
    rw [degree_idx]
    exact totalDegree_prod_Q_le I T

open AlonFuredi in
/-- **Alon–Füredi, grid version**: hyperplanes covering `∏ Sᵢ \ {0}` but not `0` number at
least `∑ᵢ (|Sᵢ| - 1)`. -/
theorem card_le_grid [Fintype ι] (S : ι → Finset K) (hS : ∀ i, (0 : K) ∈ S i)
    {m : ℕ} (a : Fin m → ι → K) (b : Fin m → K) (hb : ∀ j, b j ≠ 0)
    (hcov : ∀ x : ι → K, (∀ i, x i ∈ S i) → x ≠ 0 → ∃ j, ∑ i, a j i * x i = b j) :
    ∑ i, (#(S i) - 1) ≤ m := by
  classical
  by_contra! hm
  set T : ι → Finset K := fun i => (S i).erase 0
  have hT : ∀ i, #(T i) = #(S i) - 1 := fun i => card_erase_of_mem (hS i)
  set c : K := ∏ j, (-b j) with hc
  have hc0 : c ≠ 0 := prod_ne_zero_iff.mpr fun j _ => neg_ne_zero.mpr (hb j)
  set e : K := ∏ i, ∏ s ∈ T i, (-s) with he
  have he0 : e ≠ 0 := prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun s hs =>
    neg_ne_zero.mpr (ne_of_mem_erase hs)
  set t : ι →₀ ℕ := idx univ fun i => #(T i)
  have hdeg : t.degree = ∑ i, #(T i) := degree_idx _ _
  have hsum : ∑ i, #(T i) = ∑ i, (#(S i) - 1) := sum_congr rfl fun i _ => hT i
  set f : MvPolynomial ι K := C e * ∏ j, L (a j) (b j) - C c * ∏ i, Q i (T i) with hf
  have hL : (∏ j, L (a j) (b j) : MvPolynomial ι K).totalDegree ≤ m := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ j, (L (a j) (b j)).totalDegree ≤ ∑ _j : Fin m, 1 :=
          sum_le_sum fun j _ => totalDegree_L_le _ _
      _ = m := by simp
  have hcoeff : f.coeff t = -c := by
    rw [hf, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_C_mul, coeff_C_mul, coeff_prod_Q,
      coeff_eq_zero_of_totalDegree_lt]
    · ring
    · rw [← Finsupp.degree_apply, hdeg, hsum]; omega
  have hcoeff0 : f.coeff t ≠ 0 := by rw [hcoeff]; exact neg_ne_zero.mpr hc0
  have htot : f.totalDegree = t.degree := by
    refine le_antisymm ?_ ?_
    · rw [hdeg, hf]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add, hsum]
        exact hL.trans hm.le
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact totalDegree_prod_Q_le _ _
    · have := le_totalDegree (mem_support_iff.mpr hcoeff0)
      rw [Finsupp.degree_apply]
      convert this using 1
      rw [Finsupp.sum]
  have ht : ∀ i, t i < #(S i) := by
    intro i
    have : t i = #(T i) := by simp [t, idx, Finsupp.single_apply]
    rw [this, hT i]
    have := card_pos.mpr ⟨0, hS i⟩
    omega
  obtain ⟨x, hx, hne⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero f t hcoeff0 htot S ht
  apply hne
  by_cases h0 : x = 0
  · subst h0
    simp only [hf, map_sub, map_mul, eval_C, map_prod, eval_L, Q, Pi.zero_apply, mul_zero,
      sum_const_zero, zero_sub, eval_X]
    rw [← hc, ← he]
    ring
  · obtain ⟨j, hj⟩ := hcov x hx h0
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h; exact h0 (funext h)
    have hiT : x i ∈ T i := mem_erase.mpr ⟨hi, hx i⟩
    simp only [hf, map_sub, map_mul, eval_C, map_prod]
    rw [prod_eq_zero (mem_univ j) (by rw [eval_L, hj, sub_self]),
      prod_eq_zero (mem_univ i) (by
        rw [Q, map_prod]
        exact prod_eq_zero hiT (by simp))]
    ring

/-- **Jamison's theorem**: covering `F_qⁿ \ {0}` by affine hyperplanes avoiding `0` needs at
least `n (q - 1)` hyperplanes. -/
theorem jamison [Fintype ι] [Fintype K] {m : ℕ}
    (a : Fin m → ι → K) (b : Fin m → K) (hb : ∀ j, b j ≠ 0)
    (hcov : ∀ x : ι → K, x ≠ 0 → ∃ j, ∑ i, a j i * x i = b j) :
    Fintype.card ι * (Fintype.card K - 1) ≤ m := by
  have := card_le_grid (fun _ => univ) (fun _ => mem_univ _) a b hb
    (fun x _ hx => hcov x hx)
  simpa [card_univ] using this

/-- **Brouwer–Schrijver**: a set of points of `F_qⁿ` meeting every affine hyperplane
`{x | y · x = c}` (`y ≠ 0`) has at least `n (q - 1) + 1` points. -/
theorem brouwer_schrijver [Fintype ι] [Nonempty ι] [Fintype K]
    (B : Finset (ι → K)) (hB : ∀ y : ι → K, y ≠ 0 → ∀ c : K, ∃ x ∈ B, ∑ i, y i * x i = c) :
    Fintype.card ι * (Fintype.card K - 1) + 1 ≤ #B := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, p ∈ B := by
    obtain ⟨x, hx, -⟩ := hB (fun _ => 1) (fun h => one_ne_zero (congrFun h (Classical.arbitrary ι)))
      0
    exact ⟨x, hx⟩
  set B' := B.erase p
  set φ := B'.equivFin.symm
  have key := jamison (m := #B') (fun j i => (φ j : ι → K) i - p i) (fun _ => 1)
    (fun _ => one_ne_zero) (fun y hy => by
      obtain ⟨x, hx, hxy⟩ := hB y hy (1 + ∑ i, y i * p i)
      have hxp : x ≠ p := by
        rintro rfl
        simp at hxy
      have hx' : x ∈ B' := mem_erase.mpr ⟨hxp, hx⟩
      refine ⟨φ.symm ⟨x, hx'⟩, ?_⟩
      simp only [Equiv.apply_symm_apply]
      simp only [sub_mul, sum_sub_distrib]
      rw [show ∑ i, x i * y i = ∑ i, y i * x i from sum_congr rfl fun i _ => mul_comm _ _,
        show ∑ i, p i * y i = ∑ i, y i * p i from sum_congr rfl fun i _ => mul_comm _ _, hxy]
      ring)
  have : #B' + 1 = #B := card_erase_add_one hp
  omega

end Jamison
